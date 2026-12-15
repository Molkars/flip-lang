"""FLIP interpreter (Flibbity). Extracted from the assignment file; runs under CPython or Pyodide."""
import abc
import contextlib
import html
import math
import os
import string
import traceback
from collections.abc import Callable, Generator, Sequence
from io import UnsupportedOperation
from pathlib import Path
from types import SimpleNamespace
from typing import IO, Any, Final, Self, TextIO
import sys


COMMENT = "NOTE:"
ASSIGN = "do-be"
ASSIGN_STMT = "hi"
BECOMES = "becomes"
FUNC = "does"
CALL = "do"
STRUCT = "has"
BLOCK = "let's"
BLOCKEND = "let's-be-done"
DEBUG = "waduhek"
THROW = "fahhh!"
ABORT = "ABORT"
RETURN = "return"  # flip
BREAK = "break"
CONTINUE = "continue"
END = "end"
FINAL = "const"
EXCEPT = "except-on"
AND = "then"  # german / undann
IF = "if"  # japanese / moshi
LOOP = "loop"
FOR = "for"
OVER = "over"
WHILE = "while"
ELSE = "else"  # french / autre
RESULT = "result"
STRING = "String"
STRINGCAT = "Strcat"  # meow
EITHER = "either"
OR = "or"
STARTSWITH = "starts-with"
EQUALS = "is"
NOT_EQUALS = "isnt"
NOT_EQUALS2 = "is-not"
ISEMPTY = "is-empty"
ISNOTEMPTY = "isnt-empty"
ISNOTEMPTY2 = "is-not-empty"
ISNEGATIVE = "is-negative"
ISNOTZERO = "is-not-zero"
ISZERO = "is-zero"
PRINT = "show-me"
OPEN = "OpenFile"
LIST = "List"  # thing
MAP = "Map"  # thing
QUEUE = "Queue"  # thing
UNDER = "under"  # honoring
IDENT = "IDENT"
ACCESS = "ACCESS"
DIV = "divided-by"
MUL = "times"
MUL2 = "multiplied-by"
REM = "remainder"
SUB = "minus"
ADD = "plus"
GE = "greater-equal-than"
LE = "less-equal-than"
GE2 = "greater-than-equal"
LE2 = "less-than-equal"
GE3 = "greater-equal"
LE3 = "less-equal"
GT = "greater-than"
LT = "less-than"
EMPTY_STRING = "ε"
LITERAL = "LITERAL"

_indent = -1


@contextlib.contextmanager
def indent():
    global _indent
    _indent += 1
    try:
        yield
    finally:
        _indent -= 1


def _debug(label: str) -> Callable[..., None]:
    def f(*args):
        if os.environ.get("FLIP_COLOR") == "1":
            sys.stderr.write("\033[1;31m")
        if _indent > 0:
            print("  " * _indent, label, *args, file=sys.stderr)
        else:
            print(label, *args, file=sys.stderr)
        if os.environ.get("FLIP_COLOR") == "1":
            sys.stderr.write("\033[39m")

    def nop(*_):
        pass

    if os.environ.get("FLIP_DEBUG") == "1":
        return f
    return nop


class Token:
    def __init__(
        self,
        flibbity: "Flibbity",
        index: int,
        line: int,
        content: str,
    ) -> None:
        self.flibbity = flibbity
        self.index = index
        self.line = line
        self.content = content

    @property
    def end_index(self) -> int:
        return self.index + len(self.content)

    def match(self, *tts: str):
        return any(self.content == tt for tt in tts)

    def startswith(self, *s: str) -> bool:
        return self.content.startswith(s)

    def endswith(self, *s: str) -> bool:
        return self.content.endswith(s)

    def __len__(self) -> int:
        return len(self.content)

    def __str__(self) -> str:
        return f"T:{self.index}/{self.line}:{self.content!r}"

    def __repr__(self) -> str:
        return str(self)


class Flip(Exception):
    def __init__(
        self,
        token: Token,
        msg: str,
        *_,
        errors: list[tuple["Flip", str]] | None = None,
        decl: "Decl | None" = None,
        stmt: "Stmt | None" = None,
    ) -> None:
        super().__init__(token, msg)
        self.errors = errors or []
        self.decl = decl
        self.stmt = stmt


class REFlip(Exception):
    def __init__(self, tag: str, token: Token | None, *args: object) -> None:
        super().__init__(tag, token, *args)
        self.tag = tag
        self.token = token


class _ReturnSignal(Exception):
    def __init__(self, value) -> None:
        super().__init__(value)
        self.value = value


class _ContinueSignal(Exception):
    pass


class _BreakSignal(Exception):
    pass


class Expr:
    def __init__(self, kind: str, *args) -> None:
        self.kind: Final[str] = kind
        self.args: Final[list] = [*args]

    @property
    def lhs(self) -> "Expr":
        return self.args[0]

    @property
    def rhs(self) -> "Expr":
        return self.args[1]

    @property
    def lit(self) -> Any:
        return self.args[0]

    @property
    def ident(self) -> Token:
        return self.args[0]

    @property
    def prop(self) -> Token:
        return self.args[1]

    def eval(self, *args) -> Any:
        _debug(f"Expr.eval {self.kind}")(*self.args)
        with indent():
            try:
                res = self._eval(*args)
                _debug(f"---> {res!r}")()
                return res
            except ValueError as e:
                raise REFlip("value-error", self._gettoken(), e)
            except TypeError as e:
                raise REFlip("value-error", self._gettoken(), e)

    def _gettoken(self) -> Token | None:
        for arg in self.args:
            if isinstance(arg, Token):
                return arg
        for arg in self.args:
            if isinstance(arg, Expr):
                return arg._gettoken()
        return None

    def _eval(self, rt: "Runtime") -> Any:
        _dbg = _debug(f"{self.kind}")

        if self.kind == LITERAL:
            return self.args[0]
        elif self.kind == IDENT:
            val = rt.read(self.ident.content)
            if val == UNDEFINED:
                id2 = self.ident.content
                if id2.endswith("'s"):
                    id2 = id2[:-2]
                elif id2.endswith("s'"):
                    id2 = id2[:-1]
                raise REFlip("undefined", self.ident, f"no such symbol {id2!r}!")
            return val
        elif self.kind == ACCESS:
            val = self.lhs.eval(rt)
            return rt.access_get(val, self.prop)
        elif self.kind == CALL:
            functor = self.args[0].eval(rt)
            if not hasattr(functor, "finvoke"):
                raise REFlip(
                    "nocall",
                    self.args[1],
                    f"unable to invoke {type(functor)} : {functor!r}",
                )
            argv = []
            kwargv = {}
            for name, expr in self.args[2]:
                val = expr.eval(rt)
                kwargv[name.content] = val
            for expr in self.args[3]:
                val = expr.eval(rt)
                argv.append(val)

            scope = rt._scopes
            rt._scopes = [rt._scopes[0]]
            with indent():
                try:
                    res = functor.finvoke(rt, self.args[1], argv, kwargv)
                except _ReturnSignal as r:
                    return r.value
                finally:
                    rt._scopes = scope
            return res
        elif self.kind == DIV:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l / r
        elif self.kind in (MUL, MUL2):
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l * r
        elif self.kind == REM:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l % r
        elif self.kind == ADD:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l + r
        elif self.kind == SUB:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l - r
        elif self.kind in (GE, GE2, GE3):
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l >= r
        elif self.kind in (LE, LE2, LE3):
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l <= r
        elif self.kind == GT:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l > r
        elif self.kind == LT:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l < r
        elif self.kind == STRINGCAT:
            vals = [e.eval(rt) for e in self.args[0]]
            return "".join(map(str, vals))
        elif self.kind == ISEMPTY:
            l = self.lhs.eval(rt)
            return len(l) == 0
        elif self.kind in (ISNOTEMPTY, ISNOTEMPTY2):
            l = self.lhs.eval(rt)
            return len(l) != 0
        elif self.kind == ISNEGATIVE:
            l = self.lhs.eval(rt)
            return l < 0
        elif self.kind == ISNOTZERO:
            l = self.lhs.eval(rt)
            return l != 0
        elif self.kind == ISZERO:
            l = self.lhs.eval(rt)
            return l == 0
        elif self.kind == STARTSWITH:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l.startswith(r)
        elif self.kind == EQUALS:
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l == r
        elif self.kind in (NOT_EQUALS, NOT_EQUALS2):
            l = self.lhs.eval(rt)
            r = self.rhs.eval(rt)
            return l != r
        elif self.kind == IF:
            cond = self.args[0].eval(rt)
            if cond:
                return self.args[1].eval(rt)
            else:
                return self.args[2].eval(rt)
        elif self.kind == EITHER:
            conds = self.args[0]
            for cond in conds:
                if bool(cond.eval(rt)):
                    return True
            return False
        else:
            raise NotImplementedError(f"expr kind={self.kind}")

    def __str__(self) -> str:
        return f"({self.kind}, {self.args})"

    def __repr__(self) -> str:
        return f"({self})"


class Stmt:
    def __init__(self, kind: str, *args) -> None:
        self.kind = kind
        self.args = args

    def exec(self, rt: "Runtime"):
        _dbg = _debug(f"Stmt.exec {self.kind}")
        _dbg()
        with indent():
            if self.kind == CALL:
                functor = self.args[0].eval(rt)
                _dbg("functor =", functor)
                if not hasattr(functor, "finvoke"):
                    raise REFlip(
                        "nocall",
                        self.args[1],
                        f"unable to invoke {type(functor)} : {functor!r}",
                    )
                argv = []
                kwargv = {}
                for name, expr in self.args[2]:
                    val = expr.eval(rt)
                    kwargv[name.content] = val
                for expr in self.args[3]:
                    val = expr.eval(rt)
                    argv.append(val)

                scope = rt._scopes
                rt._scopes = [rt._scopes[0]]
                try:
                    functor.finvoke(rt, self.args[1], argv, kwargv)
                except _ReturnSignal:
                    pass
                finally:
                    rt._scopes = scope
            elif self.kind == DEBUG:
                rt.print_debug_info()
            elif self.kind == ABORT:
                code = 1
                if self.args[1] != UNDEFINED:
                    code = self.args[1].eval(rt)
                raise REFlip("abort", self.args[0], code)
            elif self.kind == RETURN:
                if self.args:
                    val = self.args[0].eval(rt)
                else:
                    val = None
                raise _ReturnSignal(val)
            elif self.kind == AND:
                self.args[0].exec(rt)
                self.args[1].exec(rt)
            elif self.kind == ASSIGN:
                val = self.var_value.eval(rt)
                names = self.var_names
                n = len(names)
                if n == 1 and (not isinstance(val, Sequence) or len(val) != 1):
                    rt.write(names[0], lambda: val)
                elif isinstance(val, Sequence):
                    if len(val) != n:
                        raise REFlip("mismatch", names[0])
                    for n, v in zip(names, val):
                        rt.write(n, lambda x=v: x)
            elif self.kind == EXCEPT:
                try:
                    self.args[0].exec(rt)
                except REFlip as e:
                    _dbg("error", e)
                    for tags, block in self.except_clauses:
                        if not any(e.tag == t.content.rstrip(",") for t in tags):
                            continue
                        block.exec(rt)
                        break
                    else:
                        raise
            elif self.kind == UNDER:
                val = self.args[0].var_value.eval(rt)
                names = self.args[0].var_names
                n = len(names)

                with contextlib.ExitStack() as s, rt.scope():
                    if n == 1:
                        v = s.enter_context(_ContextManaged(val, names[0]))
                        rt.write(names[0], lambda: v)
                    elif isinstance(val, Sequence):
                        if len(val) != n:
                            raise REFlip("mismatch", names[0])
                        for n, v in zip(names, val):
                            v2 = s.enter_context(_ContextManaged(v, n))
                            rt.write(n, lambda: v2)

                    self.args[1].exec(rt)
            elif self.kind == IF:
                branches = self.args[0]
                else_branch = self.args[1]
                for _tok, cond, block in branches:
                    c = cond.eval(rt)
                    if c:
                        with rt.scope():
                            block.exec(rt)
                            return
                if else_branch:
                    else_branch.exec(rt)
                return
            elif self.kind == LOOP:
                loop_token: Token = self.args[0]
                if loop_token.match(FOR):
                    val = self.args[1].eval(rt)
                    with rt.scope() as s:
                        entry = _Dict({})
                        s["loop"] = Var("loop", entry, const=True)
                        for i in range(val):
                            entry.v["index"] = i

                            try:
                                self.args[2].exec(rt)
                            except _ContinueSignal:
                                continue
                            except _BreakSignal:
                                break
                    return

                if loop_token.match(OVER):
                    val = self.args[1].eval(rt)
                    with rt.scope() as s:
                        entry = _Dict({})
                        s["loop"] = Var("loop", entry, const=True)
                        for i, v in enumerate(val):
                            entry.v["index"] = i
                            entry.v["item"] = v

                            try:
                                self.args[2].exec(rt)
                            except _ContinueSignal:
                                continue
                            except _BreakSignal:
                                break
                    return

                if loop_token.match(WHILE):
                    while True:
                        with rt.scope():
                            cond = self.args[1].eval(rt)
                            if not cond:
                                break

                            try:
                                with rt.scope():
                                    self.args[2].exec(rt)
                            except _ContinueSignal:
                                continue
                            except _BreakSignal:
                                break
                    return

                if loop_token.match(LOOP):
                    while True:
                        try:
                            with rt.scope():
                                self.args[1].exec(rt)
                        except _ContinueSignal:
                            continue
                        except _BreakSignal:
                            break
                    return

                raise REFlip("invalid loop", loop_token)
            elif self.kind == BREAK:
                raise _BreakSignal()
            elif self.kind == CONTINUE:
                raise _ContinueSignal()
            elif self.kind == BLOCK:
                stmts = self.args[1]
                with rt.scope():
                    for s in stmts:
                        s.exec(rt)
            elif self.kind == ASSIGN_STMT:
                l: Expr = self.args[0]
                token: Token = self.args[1]
                v: Expr = self.args[2]

                if l.kind == ACCESS:
                    owner = l.lhs.eval(rt)
                    with rt.scope() as s:
                        s["it"] = Var("it", _Lazy(lambda: l.eval(rt)), const=True)
                        rt.access_set(owner, l.prop, lambda: v.eval(rt))
                elif l.kind == IDENT:
                    with rt.scope() as s:
                        s["it"] = Var("it", _Lazy(lambda: l.eval(rt)), const=True)
                        rt.write(l.ident, lambda: v.eval(rt))
                else:
                    raise REFlip(
                        "noassign", token, f"unable to assign to an {l.kind!r} expr"
                    )
            elif self.kind == THROW:
                token: Token = self.args[0]
                tag: Token = self.args[1]
                ckwargv = {}
                cargv = []
                for name, value in self.args[2]:
                    ckwargv[name] = value.eval(rt)
                for value in self.args[3]:
                    cargv.append(value.eval(rt))
                raise REFlip(
                    tag.content,
                    token,
                    cargv,
                    ckwargv,
                )
            else:
                raise NotImplementedError(f"stmt kind={self.kind}")

    @property
    def except_clauses(self) -> list[tuple[list[Token], "Stmt"]]:
        assert self.kind == EXCEPT
        return self.args[1]

    @property
    def var_names(self) -> list[Token]:
        assert self.kind == ASSIGN
        return self.args[0]

    @property
    def var_value(self) -> Expr:
        assert self.kind == ASSIGN
        return self.args[1]

    @property
    def func_functor(self) -> Expr:
        assert self.kind == CALL
        return self.args[0]

    @property
    def func_kwargs(self) -> list[tuple[str, Expr]]:
        assert self.kind == CALL
        return self.args[1]

    @property
    def func_args(self) -> list[Expr]:
        assert self.kind == CALL
        return self.args[2]

    def __str__(self) -> str:
        return f"(STMT {self.kind} {self.args})"

    def __repr__(self) -> str:
        return f"(STMT {self.kind!r} {self.args!r})"


class Decl:
    def __init__(self, kind: str, *args) -> None:
        self.kind = kind
        self.args = args

    def __str__(self) -> str:
        if self.kind in (ASSIGN, FUNC):
            return f"(DECL {self.kind!r} {self.args[0]})"
        return f"(DECL {self.kind!r} {self.args})"

    def __repr__(self) -> str:
        if self.kind in (ASSIGN, FUNC):
            return f"(DECL {self.kind!r} {self.args[0]!r})"
        return f"(DECL {self.kind!r} {self.args!r})"

    @property
    def var_name(self) -> Token:
        assert self.kind == ASSIGN
        return self.args[0]

    @property
    def var_attr(self) -> SimpleNamespace:
        assert self.kind == ASSIGN
        return self.args[1]

    @property
    def var_value(self) -> Expr:
        assert self.kind == ASSIGN
        return self.args[2]

    @property
    def struct_name(self) -> Token:
        assert self.kind == STRUCT
        return self.args[0]

    @property
    def struct_fields(self) -> list[Token]:
        assert self.kind == STRUCT
        return self.args[1]

    @property
    def func_name(self) -> Token:
        assert self.kind == FUNC
        return self.args[0]

    @property
    def func_body(self) -> list[Stmt]:
        assert self.kind == FUNC
        return self.args[1]

    def preexec(self, rt: "Runtime"):
        if self.kind == ASSIGN:
            rt.write(self.var_name, lambda: None)
        elif self.kind == FUNC:
            rt.write(self.func_name, lambda: self)
        elif self.kind == STRUCT:
            rt.write(self.struct_name, lambda: self)
        else:
            raise NotImplementedError(f"decl kind={self.kind}")

    def exec(self, rt: "Runtime"):
        with indent():
            if self.kind == ASSIGN:
                val = self.var_value.eval(rt)
                v = Var(self.var_name.content, val, const=self.var_attr.const)
                rt.define(v)
            elif self.kind == FUNC:
                v = Var(self.func_name.content, self, const=True)
                rt.define(v)
            elif self.kind == STRUCT:
                v = _Struct(self.struct_name, self.struct_fields)
                rt.define(Var(self.struct_name.content, v, const=True))
            else:
                raise NotImplementedError(f"decl kind={self.kind}")

    def finvoke(
        self, rt: "Runtime", _callsite: Token, args: list[Any], kwargs: dict[str, Any]
    ):
        assert self.kind == FUNC
        _debug("Decl.invoke")(self.func_name.content, "with", args, kwargs)

        stmts = self.func_body
        with rt.scope() as s, indent():
            s["me"] = Var("me", _Dict({"args": _ListImpl(values=args)}), const=True)
            for s in stmts:
                s.exec(rt)


UNDEFINED = object()


class _Struct:
    def __init__(self, name_token: Token, field_names: list[Token]) -> None:
        self.name = name_token
        self.field_names = field_names
        self.fields = {f.content for f in self.field_names}

    def finvoke(self, rt: "Runtime", callsite: Token, args: list, kwargs: dict):
        if args:
            raise REFlip(
                "mismatch",
                callsite,
                f"datatype {self.name.content!r} does not accept positional arguments",
            )

        values: dict[str, Any] = {}
        for k, v in kwargs.items():
            if isinstance(k, str) and k in self.fields:
                values[k] = v
        return _StructInstance(self, values)

    def __str__(self) -> str:
        return f"Datatype {self.name.content!r}"

    def __repr__(self) -> str:
        return f"Datatype(name={self.name.content!r})"


class _StructInstance:
    def __init__(self, ty: _Struct, values: dict[str, Any]) -> None:
        self.ftype = ty
        self.values = values

    def fget(self, name: str):
        if name not in self.ftype.fields:
            return UNDEFINED
        return self.values.get(name)

    def fset(self, name: str, value):
        if name not in self.ftype.fields:
            return UNDEFINED
        self.values[name] = value

    def __repr__(self) -> str:
        values = ", ".join(f"{n!r}: {v!r}" for n, v in self.values.items())
        return f"{self.ftype.name.content}{{{values}}}"


class _Program:
    def __init__(self) -> None:
        self.args: list[str] = []
        self.executable = ""
        self.input = sys.stdin

    def fget(self, name: str) -> Any:
        if name == "args":
            return self.args
        if name == "executable":
            return self.executable
        if name == "input":
            return _File("stdin", self.input)
        return UNDEFINED


class Var:
    name: str
    const: bool
    value: Any

    def __init__(self, name: str, value: Any, *_, const: bool = False) -> None:
        self.name = name
        self.value = value
        self.const = const

    def __str__(self) -> str:
        return f"{{{self.name}{'!' if self.const else ''}: {self.value!r}}}"


class _StringScan:
    def _parse_pattern(self, s: str, t: Token):
        pat = []
        cur = s
        i = 0
        part = ""
        while cur:
            c = cur[0]
            if c != "<":
                part += c
                i += 1
                continue

            if part:
                pat.append(part)
                part = ""

            end = cur.find(">")
            if end == -1:
                raise REFlip("strscan-pat", t, f"unterminated '<' at index {i}")
            part = cur[:end]
            if part == "int":
                ty = int
            elif part == "str":
                ty = str
            elif part == "float":
                ty = float
            elif part == "bool":
                ty = bool
            else:
                raise REFlip("strscan-pat", t, f"unknown type {part!r}")

            pat.append((ty,))
            i = end + 1
            cur = cur[i:]

        if part:
            pat.append(part)
            part = ""

        return pat

    def _read(self, pat, s: str, t: Token):
        str_i = 0
        pat_i = 0
        cur = s
        values = []
        while cur:
            p = pat[pat_i]
            if isinstance(p, str):
                if not cur.startswith(p):
                    raise REFlip("strscan-scan", t, f"expected {p!r} at index {str_i}")
                str_i += len(p)
                pat_i += 1
                cur = cur[len(p) :]
            elif p[0] == int:
                j = 0
                while cur[j] in string.digits:
                    j += 1
                n = cur[:j]
                try:
                    val = int(n)
                    values.append(val)
                except ValueError:
                    raise AssertionError("unreachable, parsing int in strscan")
                str_i += j
                pat_i += 1
                cur = cur[j:]
            else:
                raise REFlip(
                    "strscan-scan", t, f"unimplemented {p!r} (at index {str_i} {pat_i})"
                )
        return values

    def finvoke(
        self, _rt: "Runtime", callsite: Token, args: list, kwargs: dict[str, Any]
    ):
        if len(args) != 2:
            raise REFlip("argerror", callsite, "strscan: (fmt, str) -> [...values]")
        pat = self._parse_pattern(args[0], callsite)
        return self._read(pat, args[1], callsite)


class FObject(abc.ABC):
    @abc.abstractmethod
    def finvoke(
        self, rt: "Runtime", callsite: Token, args: list, kwargs: dict[str, Any]
    ) -> Any:
        pass

    @abc.abstractmethod
    def fget(self, name: str) -> Any:
        return UNDEFINED

    @abc.abstractmethod
    def fset(self, name: str, value: Any):
        return UNDEFINED


class _ParseInt:
    def finvoke(
        self, rt: "Runtime", callsite: Token, args: list, kwargs: dict[str, Any]
    ):
        try:
            return list(map(int, args))
        except ValueError:
            raise REFlip(
                "parserror",
                callsite,
                f"parseint: function(any) -> int. {args[0]!r} is not a number.",
            )


class _List:
    def finvoke(
        self, _rt: "Runtime", callsite: Token, args: list, kwargs: dict[str, Any]
    ):
        size = kwargs.get("size")
        size = int(size) if isinstance(size, (int, float)) else None
        return _ListImpl(size=size)


class _Map:
    def finvoke(
        self, _rt: "Runtime", callsite: Token, args: list, kwargs: dict[str, Any]
    ):
        return _MapImpl()


class _Lazy:
    def __init__(self, func: Callable[[], Any]) -> None:
        self.func = func

    def lazy_get(self) -> Any:
        if not hasattr(self, "_value"):
            self._value = self.func()
        return self._value


class _Print:
    def finvoke(
        self,
        rt: "Runtime",
        callsite: Token,
        args: list,
        kwargs: dict[str, Any],
    ):
        end = kwargs.get("end")
        if not isinstance(end, str):
            end = None

        if os.environ.get("FLIP_COLOR") == "1":
            sys.stdout.write("\033[0;32m")
        print(*args, end=end, flush=True)
        if os.environ.get("FLIP_COLOR") == "1":
            sys.stdout.write("\033[39m")


class _Dict:
    def __init__(self, v: dict) -> None:
        self.v = v

    def fget(self, name: str):
        if name in self.v:
            return self.v[name]
        return UNDEFINED

    def fset(self, name: str, val):
        if name in self.v:
            self.v[name] = val
            return
        return UNDEFINED

    def __repr__(self):
        return repr(self.v)

    def __str__(self) -> str:
        return str(self.v)


class _ListImpl(list):
    def __init__(
        self,
        *_,
        size: None | int = None,
        values: list | None = None,
    ):
        super().__init__(self)
        if size is not None:
            self.extend([0] * size)
        elif values is not None:
            self.extend(values)

    def fget(self, name: str):
        if name in ("length", "size"):
            return len(self)
        if name == "set":
            return _BoundMethod(
                self.__class__,
                "set",
                self.__setitem__,
                "List.set(index, item) : puts <item> into the list at index <index>, errors if out-of-bounds",
            )
        if name == "add":
            return _BoundMethod(
                self.__class__,
                "add",
                self.append,
                "List.append(item) : adds <item> onto the end of this list",
            )
        if name == "pop-front":
            return _BoundMethod(
                self.__class__,
                "pop-front",
                self.pop_front,
                "List.pop-front() : removes the first item in this list and returns it",
            )
        if name == "remove-at":
            return _BoundMethod(
                self.__class__,
                "remove-at",
                self.remove_at,
                "List.remove-at(index) : removes the element at <index> and returns it",
            )

        return UNDEFINED

    def remove_at(self, index: int):
        if index < 0 or index >= len(self):
            raise REFlip("noelem", None)
        item = self[index]
        self.pop(index)
        return item

    def pop_front(self):
        if not self:
            raise REFlip("noelem", None)
        it = self[0]
        self.pop(0)
        return it


class _MapImpl(dict):
    def __init__(
        self,
        *_,
        values: dict | None = None,
    ):
        super().__init__(self, *(values or {}))

    def fget(self, name: str):
        if name in ("length", "size"):
            return len(self)
        if name == "get":
            return _BoundMethod(
                self.__class__,
                "get",
                self.__getitem__,
                "Map.get(key) : returns the associated value for <key>",
            )
        if name == "set":
            return _BoundMethod(
                self.__class__,
                "set",
                self.__setitem__,
                "Map.set(key, value) : associates <key> with <value> in the map",
            )
        if name == "remove":
            return _BoundMethod(
                self.__class__,
                "remove",
                self.pop,
                "Map.remove(key) : removes the <key>/value pair in the map",
            )
        return UNDEFINED


class _ContextManaged:
    def __init__(self, it, tok: Token) -> None:
        if not hasattr(it, "fenter"):
            raise REFlip(
                "noman", tok, f"object {type(it)} : {it!r} does not have 'fenter'"
            )
        if not hasattr(it, "fexit"):
            raise REFlip(
                "noman", tok, f"object {type(it)} : {it!r} does not have 'fenter'"
            )
        self.it = it

    def __enter__(self):
        return self.it.fenter()

    def __exit__(self, *_):
        return self.it.fexit()


class _File:
    def __init__(self, filename: str, file: IO[Any]) -> None:
        self.filename = filename
        self.f = file

    @classmethod
    def open(cls, file: str, mode: str, tok: Token) -> Self:
        try:
            f = open(file, mode)  # noqa: SIM115
        except OSError as e:
            raise REFlip("ioerror", tok, str(e))
        return cls(file, f)

    def readline(self):
        return self.f.readline()

    def fget(self, name: str):
        if name == "readline":
            return _BoundMethod(
                self.__class__, "readline", self.readline, f"readline: () -> {STRING}"
            )
        return UNDEFINED

    def fenter(self):
        return self

    def fexit(self):
        self.f.close()


class _Open:
    def finvoke(
        self,
        rt: "Runtime",
        callsite: Token,
        args: list,
        kwargs: dict[str, Any],
    ):
        if len(args) != 2:
            raise REFlip(
                "argerror",
                callsite,
                f"{OPEN}(file, mode) -> File",
            )
        return _File.open(args[0], args[1], callsite)


class _BoundMethod:
    def __init__(
        self,
        owner: type | None,
        method_name: str,
        f: Callable,
        usage: str,
    ) -> None:
        self.owner = owner
        self.method_name = method_name
        self.f = f
        self.usage = usage

    def fget(self, name: str):
        if name == "help":
            return self.usage
        if name == "owner":
            if self.owner:
                return self.owner.__name__
            return "<global>"
        if name == "name":
            return self.method_name
        return UNDEFINED

    def finvoke(self, rt: "Runtime", callsite: Token, args, kwargs):
        try:
            return self.f(*args, **kwargs)
        except Exception as e:  # noqa: BLE001
            raise REFlip("interop", callsite, f"caught unknown error: {type(e)}", e)


class Runtime:
    def __init__(self, f: "Flibbity"):
        self.f = f
        self._scopes = [
            {
                "program": Var("program", _Program(), const=True),
                "parseint": Var("parseint", _ParseInt(), const=True),
                "strscan": Var("strscan", _StringScan(), const=True),
                OPEN: Var(OPEN, _Open(), const=True),
                LIST: Var(LIST, _List(), const=True),
                MAP: Var(MAP, _Map(), const=True),
                PRINT: Var(PRINT, _Print(), const=True),
            },
        ]
        self.stdout: TextIO = sys.stdout

    def scope(self) -> contextlib.AbstractContextManager[dict[str, Var]]:
        @contextlib.contextmanager
        def _scopeguard() -> Generator[dict[str, Var]]:
            scope = {}
            self._scopes.append(scope)
            try:
                yield scope
            finally:
                s = self._scopes.pop()
                assert scope == s, "scope corruption found"

        return _scopeguard()

    def read(self, name: str) -> Any:
        if name.endswith("'s"):
            name = name[:-2]
        elif name.endswith("s'"):
            name = name[:-1]
        elif name == "my":
            name = "me"
        if name == "_":
            return UNDEFINED

        res = UNDEFINED
        for scope in reversed(self._scopes):
            if name in scope:
                res = scope[name].value
                if isinstance(res, _Lazy):
                    res = res.lazy_get()
                break
        _debug("READ")(f"{name!r} :- {res!r}")
        return res

    def define(self, var: Var):
        _debug("DEFINE")(f"{var.name!r} := {var.value!r}")
        self._scopes[-1][var.name] = var

    def write(self, tok: Token, provider: Callable[[], Any]):
        name = tok.content
        if name.endswith("'s"):
            name = name[:-2]
        elif name.endswith("s'"):
            name = name[:-1]
        elif name == "my":
            name = "me"
        if name == "_":
            _debug("WRITE")(f"{name!r} ignored")
            return

        for scope in reversed(self._scopes):
            if name in scope:
                v = scope[name]
                if v.const:
                    raise REFlip(
                        "womp",
                        tok,
                        f"tried to assign to immutable {v.name!r} : {provider!r}",
                    )
                v.value = provider()
                _debug("WRITE")(f"{name!r} = {v.value!r}")
                return

        val = provider()
        self._scopes[-1][name] = Var(name, val)
        _debug("WRITE")(f"{name!r} = {val!r}")

    def print_debug_info(self):
        print("=" * 20)
        print("RUNTIME")
        for i, scope in enumerate(self._scopes):
            print(f"[{i: >2}] SCOPE")
            for n, v in scope.items():
                name = f"{n}/{v.name}"
                if v.const:
                    name = name + "!"
                print(f"  {name}:")
                print(f"    type {type(v.value)}")
                print(f"    value {v.value!r}")

        print("=" * 20)

    def access_set(
        self, owner: Any, prop_token: Token, provider: Callable[[], Any]
    ) -> Any:
        prop = prop_token.content
        if prop.endswith("'s"):
            prop = prop[:-2]
        elif prop.endswith("s'"):
            prop = prop[:-1]
        if hasattr(owner, "fset"):
            val = provider()
            res = owner.fset(prop, val)
            if res == UNDEFINED:
                raise REFlip(
                    "noassign", prop_token, f"unable to assign {prop} on {type(owner)}"
                )

    def access_get(self, owner: Any, prop_token: Token) -> Any:
        prop = prop_token.content
        if prop.endswith("'s"):
            prop = prop[:-2]
        elif prop.endswith("s'"):
            prop = prop[:-1]
        res = UNDEFINED
        if hasattr(owner, "fget"):
            res = owner.fget(prop)
        elif isinstance(owner, str):
            if prop == "trim":
                res = owner.strip()
            elif prop == "lowercase":
                res = owner.lower()
            elif prop == "split":
                return _BoundMethod(
                    str,
                    "split",
                    owner.split,
                    "usage: str.split([delim]) -> list of strings",
                )
        elif isinstance(owner, float):
            if prop == "ceil":
                res = math.ceil(owner)
            elif prop == "floor":
                res = math.floor(owner)

        if isinstance(res, _Lazy):
            res = res.lazy_get()

        if res == UNDEFINED:
            if prop == "repr":
                res = repr(owner)
            else:
                raise REFlip(
                    "undefined",
                    prop_token,
                    f"no such property {prop!r} on {owner!r} ({type(owner)})",
                )
        return res


class Flibbity:
    def __init__(self, file: str, pgm: str):
        self.file = file
        self.program = pgm
        self.ast = None
        self._split(pgm)

    def _split(self, pgm: str):
        idx = 0
        line = 1
        lex = ""
        self.tokens: list[Token] = []
        for c in pgm:
            idx += 1

            if c not in string.whitespace:
                lex += c
            else:
                if lex:
                    self.tokens.append(Token(self, idx - len(lex) - 1, line, lex))
                    lex = ""
                if c == "\n":
                    line += 1
        if lex:
            self.tokens.append(Token(self, idx - len(lex) - 1, line, lex))

        self.sof_token = Token(self, 0, 0, "")
        self.eof_token = Token(self, len(self.program), line, "")

        _dbg = _debug("TOKENS")
        _dbg("TOKENS")
        _dbg("======")
        for token in self.tokens:
            _dbg(token)
        _dbg()
        _dbg()

    def _take(self, *tt: str) -> Token:
        if not tt and self._at_end:
            # this only fires if tt was passed
            raise Flip(
                self.eof_token, f"unexpected end of input trying to take {tt!r}!"
            )
        token = self._token
        if not tt or token.match(*tt):
            self._index += 1
            return token
        return None  # pyright: ignore # this is okay, I want to be able to do not _take()

    def _match(self, *tt: str) -> bool:
        return not self._at_end and self._token.match(*tt)

    def _seek(self, tt: str, take: str | None = None) -> Token:
        start_token = self._token
        while not self._at_end and not self._match(tt):
            self._take()
        s = self.program[start_token.index : self._lasttoken.end_index]
        if take:
            self._checkeof(f"unable to seek {tt!r} for {take}, found EOF")
            self._take()
        return Token(self, start_token.index, start_token.line, s)

    def _takeline(self) -> Token:
        assert self._lasttoken.line + 1 == self._token.line
        start_token = self._token
        while not self._at_end and self._token.line == start_token.line:
            self._index += 1
        s = self.program[start_token.index : self._lasttoken.end_index]
        return Token(self, start_token.index, start_token.line, s)

    @property
    def _token(self) -> Token:
        if self._at_end:
            return self.eof_token
        return self.tokens[self._index]

    @property
    def _lasttoken(self) -> Token:
        return self.tokens[self._index - 1]

    @property
    def _at_end(self) -> bool:
        return self._index >= len(self.tokens)

    def _checkeof(self, msg: str):
        if self._at_end:
            raise Flip(self.eof_token, f"unexpected end of input, {msg}")

    def _parse_decl(self) -> Decl:
        _dbg = _debug("_PARSE_DECL")

        if self._match(COMMENT):
            while self._take(COMMENT):
                t = self._lasttoken
                while not self._at_end and self._token.line == t.line:
                    self._take()
            _dbg("parsed comments...")
            return self._parse_decl()

        name = self._take()
        _dbg(name.content, self._token)

        if self._take(ASSIGN):
            attr = SimpleNamespace()
            setattr(attr, FINAL, bool(self._take(FINAL)))
            expr = self._parse_expr(require=f"expected value for '{name.content}'")
            d = Decl(ASSIGN, name, attr, expr)
            _dbg(d)
            return d
        elif self._take(FUNC):
            end_token = f"{END}-{name.content}"
            stmts = []
            d = Decl(FUNC, name, stmts)
            while not self._at_end and not self._match(end_token):
                try:
                    stmt = self._parse_stmt()
                    stmts.append(stmt)
                except Flip as e:
                    if e.stmt:
                        stmts.append(e.stmt)
                        e.stmt = None
                    e.decl = d
                    raise

            if not self._take(end_token):
                raise Flip(self._token, f"expected {end_token}", decl=d)
            _dbg(d)
            return d
        elif self._take(STRUCT):
            end_token = f"{END}-{name.content}"
            fields = []
            field_names = set()
            d = Decl(STRUCT, name, fields)
            while not self._at_end and not self._match(end_token):
                field_name = self._take()
                if not self._is_ident(field_name.content):
                    e = Flip(
                        field_name,
                        f"field {field_name.content!r} is not a valid identifier",
                    )
                    e.decl = d
                    raise e
                if field_name.content in field_names:
                    e = Flip(
                        field_name,
                        f"duplicate field {field_name.content!r} in structure",
                    )
                    e.decl = d
                    raise e

                fields.append(field_name)
                field_names.add(field_name.content)
            if not self._take(end_token):
                raise Flip(self._token, f"expected {end_token}", decl=d)
            _dbg(d)
            return d
        else:
            raise Flip(self._token, "expected a global variable or function")

    def _get_num(self, s: str) -> int | float | None:
        if s.endswith("'s"):
            s = s[:-2]
        elif s.endswith("s'"):
            s = s[:-1]

        try:
            n = int(s)
            return n
        except ValueError:
            pass

        try:
            f = float(s)
            return f
        except ValueError:
            pass

        return None

    def _is_ident(self, s: str) -> bool:
        if s.endswith("'s"):
            s = s[:-2]
        elif s.endswith("s'"):
            s = s[:-1]
        return all(
            c in string.ascii_letters or c in string.digits or c == "-" or c == "_"
            for c in s
        )

    def __parse_expr(self) -> Expr | None:
        _dbg = _debug("_PARSE_EXPR")

        def _primary() -> Expr | None:
            if self._take(EMPTY_STRING):
                e = Expr(LITERAL, "", self._lasttoken)
                _dbg(e)
                return e

            if self._take(STRING):
                self._checkeof("unterminated string!")
                if self._token.line == 1 + self._lasttoken.line:
                    tok = self._takeline()
                    s = tok.content.strip()
                else:
                    delim = self._take()
                    self._checkeof("unterminated string!")
                    tok = self._seek(delim.content, take="unterminated string")
                    s = self.program[delim.end_index + 1 : self._lasttoken.index - 1]
                e = Expr(LITERAL, s, tok)
                _dbg(e)
                return e

            if self._token.startswith(":"):
                e = Expr(LITERAL, self._token.content[1:], self._take())
                _dbg(e)
                return e

            if self._take(STRINGCAT):
                self._checkeof("unterminated string-cat")
                vals = []
                if self._token.line == 1 + self._lasttoken.line:
                    startline = self._token.line
                    while startline == self._token.line:
                        val = self._parse_expr()
                        vals.append(val)
                else:
                    delim = self._take().content
                    while not self._at_end and not self._match(delim):
                        val = self._parse_expr(
                            require=f"expected str-cat expression: {'\n'.join(map(str, vals))}"
                        )
                        vals.append(val)

                    self._checkeof("unterminated string-cat")
                    self._take()
                e = Expr(STRINGCAT, vals)
                _dbg(e)
                return e

            n = self._get_num(self._token.content)
            if n is not None:
                e = Expr(LITERAL, n, self._take())
                _dbg(e)
                return e

            if self._take(IF):
                cond = self._parse_expr(require="if-expression condition")
                then_block = self._parse_expr(require="if-expression then-block")
                if not self._take(ELSE):
                    raise Flip(self._token, "expected 'else' after if-expression body")
                else_block = self._parse_expr(require="if-expression else-block")
                return Expr(IF, cond, then_block, else_block)

            if self._is_ident(self._token.content):
                e = Expr(IDENT, self._take())
                _dbg(e)
                return e

            _dbg("no primary", self._token)
            return None

        def _use() -> Expr | None:
            expr = _primary()
            if not expr:
                return None

            while (
                (
                    expr.kind == IDENT
                    and (expr.ident.endswith("'s", "s'") or expr.ident.content == "my")
                )
                or (expr.kind == ACCESS and expr.prop.endswith("'s", "s'"))
                or (expr.kind == CALL and expr.prop.endswith("'s", "s'"))
            ):
                prop = self._take()
                if (
                    prop.match(RESULT)
                    or prop.match(f"{RESULT}'s")
                    or prop.match(f"{RESULT}s'")
                ):
                    _dbg(CALL, prop)
                    ckwargs, cargs = self._parse_args(hint=f"for result of {expr}")
                    _dbg(CALL, prop, ckwargs, cargs)
                    expr = Expr(CALL, expr, prop, ckwargs, cargs)
                else:
                    _dbg(ACCESS, prop)
                    expr = Expr(ACCESS, expr, prop)

            return expr

        def _factor() -> Expr | None:
            expr = _use()

            while True:
                if self._take(DIV, MUL, MUL2, REM):
                    op = self._lasttoken
                else:
                    break

                rhs = _use()
                if not rhs:
                    raise Flip(self._token, f"expected expression after {op!r}")
                _dbg(op, rhs)
                expr = Expr(op.content, expr, rhs)

            return expr

        def _additive() -> Expr | None:
            expr = _factor()

            while True:
                if self._take(ADD, SUB):
                    op = self._lasttoken
                else:
                    break

                rhs = _factor()
                if not rhs:
                    raise Flip(self._token, f"expected expression after {op!r}")
                _dbg(op, rhs)
                expr = Expr(op.content, expr, rhs)

            return expr

        def _ordinal() -> Expr | None:
            expr = _additive()

            while True:
                if self._take(GE, LE, GE2, LE2, GE3, LE3, GT, LT):
                    op = self._lasttoken
                else:
                    break

                rhs = _additive()
                if not rhs:
                    raise Flip(self._token, f"expected expression after {op!r}")
                _dbg(op, rhs)
                expr = Expr(op.content, expr, rhs)

            return expr

        def _props() -> Expr | None:
            expr = _ordinal()

            while True:
                if self._take(STARTSWITH, EQUALS, NOT_EQUALS, NOT_EQUALS2):
                    op = self._lasttoken.content
                    rhs = _ordinal()
                    if not rhs:
                        raise Flip(self._token, f"expected subexpression after {op!r}")
                    expr = Expr(op, expr, rhs)
                elif self._take(
                    ISEMPTY, ISNOTEMPTY, ISNOTEMPTY2, ISNEGATIVE, ISNOTZERO, ISZERO
                ):
                    op = self._lasttoken.content
                    expr = Expr(op, expr)
                else:
                    break

            return expr

        def _boolean_or() -> Expr | None:
            if not self._take(EITHER):
                return _props()

            conds = []
            token = self._lasttoken
            l = _props()
            if l is None:
                raise Flip(token, f"expected first condition after {token.content!r}")
            conds.append(l)

            while True:
                if not self._take(OR):
                    raise Flip(
                        token,
                        f"expected {OR!r} after first condition in {token.content!r} expression",
                    )
                or_token = self._lasttoken

                r = _props()
                if r is None:
                    raise Flip(
                        or_token,
                        f"expected after {OR!r} in {token.content!r} expression",
                    )
                conds.append(r)

                if not self._match(OR):
                    break

            return Expr(EITHER, conds)

        def _rbind() -> Expr | None:
            e = _boolean_or()
            if not e:
                return None

            while self._take("$'s"):
                prop = self._take()
                if not self._is_ident(prop.content):
                    raise Flip(prop, "expected a property after $'s")
                e = Expr(ACCESS, e, prop)
            return e

        return _rbind()

    def _parse_expr(self, require: str | None = None):
        with indent():
            e = self.__parse_expr()
            if require and not e:
                raise Flip(self._token, f"expected expression: {require}")
            return e

    def _parse_args(self, *_, hint: str) -> tuple[list[tuple[Token, Expr]], list[Expr]]:
        _dbg = _debug("PARSE_ARGS")

        kwarg_names: set[str] = set()
        kwargs: list[tuple[Token, Expr]] = []
        args: list[Expr] = []

        while True:
            if not kwargs and self._take("with"):
                _dbg("kwargs...")
                while True:
                    name = self._take()
                    if not self._is_ident(name.content):
                        raise Flip(
                            name, f"expected ident for call kwarg: {name.content}"
                        )
                    arg = self._parse_expr(require=f"expected call kwarg {hint}")
                    assert arg
                    kwargs.append((name, arg))

                    if name.content in kwarg_names:
                        raise Flip(name, f"duplicate kwarg name {name.content!r}")
                    kwarg_names.add(name.content)

                    if not self._take("&"):
                        break
                continue

            if not args and self._take("of"):
                _dbg("args...")
                while True:
                    arg = self._parse_expr(require=f"expected call arg {hint}")
                    assert arg
                    args.append(arg)
                    if not self._take("&"):
                        break
                continue

            break

        _dbg(kwargs, args)
        return kwargs, args

    def _parse_basic_stmt(self) -> Stmt:
        _dbg = _debug("_PARSE_BASIC_STMT")
        with indent():
            while self._take(COMMENT):
                t = self._lasttoken
                while not self._at_end and self._token.line == t.line:
                    self._take()

            if self._take(DEBUG):
                stmt = Stmt(DEBUG, self._lasttoken)
                return stmt

            if self._take(THROW):
                token = self._lasttoken
                tag = self._take()
                kwargv, argv = self._parse_args(hint="error arguments")
                return Stmt(THROW, token, tag, kwargv, argv)

            if self._take(ABORT):
                value = UNDEFINED
                if self._take("with"):
                    value = self._parse_expr(require="expected abort code")

                stmt = Stmt(ABORT, self._lasttoken, value)
                return stmt

            if self._take(BLOCK):
                stmts = []
                stmt = Stmt(BLOCK, self._lasttoken, stmts)
                while not self._at_end and not self._match(BLOCKEND):
                    try:
                        sub_stmt = self._parse_stmt()
                        stmts.append(sub_stmt)
                    except Flip as e:
                        if e.stmt:
                            stmts.append(e.stmt)
                        e.stmt = stmt
                        raise
                self._checkeof(f"unterminated {BLOCK}")
                assert self._take(BLOCKEND)
                return stmt

            if self._take(RETURN):
                if self._take("with"):
                    val = self._parse_expr(require="expected return value")
                    return Stmt(RETURN, val)
                else:
                    return Stmt(RETURN)

            if self._take(BREAK):
                return Stmt(BREAK)

            if self._take(CONTINUE):
                return Stmt(CONTINUE)

            if self._take(CALL):
                token = self._lasttoken
                func = self._parse_expr(require="expected functor after 'do'")
                ckwargs, cargs = self._parse_args(hint="function arg")
                stmt = Stmt(CALL, func, token, ckwargs, cargs)
                _dbg(stmt)
                return stmt

            if self._take(IF):
                branches = []
                else_branch = None
                while True:
                    token = self._lasttoken
                    condition = None
                    try:
                        condition = self._parse_expr()
                        sub_stmt = self._parse_stmt()
                    except Flip as e:
                        branches.append((condition, e.stmt))
                        e.stmt = Stmt(IF, branches, else_branch)
                        raise
                    _dbg(IF, condition, sub_stmt)
                    branches.append((token, condition, sub_stmt))
                    if not self._take(ELSE):
                        break
                    if not self._take(IF):
                        try:
                            else_branch = self._parse_stmt()
                            break
                        except Flip as e:
                            e.stmt = Stmt(IF, branches, e.stmt)
                            raise
                stmt = Stmt(IF, branches, else_branch)
                _dbg(stmt)
                return stmt

            if self._take(LOOP):
                if self._take(FOR):
                    loop_token = self._lasttoken
                    iterable = None
                    try:
                        iterable = self._parse_expr(require="a loop bound (number)")
                        sub_stmt = self._parse_stmt()
                    except Flip as e:
                        e.stmt = Stmt(LOOP, loop_token, iterable, e.stmt)
                        raise
                    stmt = Stmt(LOOP, loop_token, iterable, sub_stmt)
                    _dbg(stmt)
                    return stmt

                if self._take(OVER):
                    loop_token = self._lasttoken
                    iterable = None
                    try:
                        iterable = self._parse_expr(require="a loop iterator")
                        sub_stmt = self._parse_stmt()
                    except Flip as e:
                        e.stmt = Stmt(LOOP, loop_token, iterable, e.stmt)
                        raise
                    stmt = Stmt(LOOP, loop_token, iterable, sub_stmt)
                    _dbg(stmt)
                    return stmt

                if self._take(WHILE):
                    loop_token = self._lasttoken
                    cond = None
                    try:
                        cond = self._parse_expr(require="a loop condition")
                        sub_stmt = self._parse_stmt()
                    except Flip as e:
                        e.stmt = Stmt(LOOP, loop_token, cond, e.stmt)
                        raise
                    stmt = Stmt(LOOP, loop_token, cond, sub_stmt)
                    _dbg(stmt)
                    return stmt

                loop_token = self._lasttoken
                try:
                    sub_stmt = self._parse_stmt()
                except Flip as e:
                    e.stmt = Stmt(LOOP, loop_token, e.stmt)
                    raise
                stmt = Stmt(LOOP, loop_token, sub_stmt)
                _dbg(stmt)
                return stmt

            if self._take(ASSIGN_STMT):
                target = self._parse_expr(require="expected assignable expression")
                if not self._take(BECOMES):
                    raise Flip(
                        self._token, "expected 'becomes' after assignment statement"
                    )
                becomes_token = self._lasttoken
                value = self._parse_expr(require="expected value")
                stmt = Stmt(ASSIGN_STMT, target, becomes_token, value)
                _dbg(stmt)
                return stmt

            under_block = self._take(UNDER)

            names = []
            while not self._at_end and not self._match(ASSIGN):
                tok = self._take()
                if not self._is_ident(tok.content):
                    stmt = Stmt(ASSIGN, names, None)
                    if under_block:
                        stmt = Stmt(UNDER, stmt, None)
                    names_str = " ".join(t.content for t in names)
                    raise Flip(
                        tok,
                        f"invalid variable name, after {names_str!r}",
                        stmt=stmt,
                    )
                names.append(tok)
            names_str = " ".join(t.content for t in names)

            _dbg("names =", names_str)
            if not self._take(ASSIGN):
                stmt = Stmt(ASSIGN, names, None)
                if under_block:
                    stmt = Stmt(UNDER, stmt, None)
                raise Flip(
                    self._token, f"expected {ASSIGN!r} after {names_str!r}", stmt=stmt
                )
            value = self._parse_expr(require=f"expected value for {names_str}")
            stmt = Stmt(ASSIGN, names, value)

            if under_block:
                _dbg(UNDER, stmt)
                try:
                    next_stmt = self._parse_basic_stmt()
                except Flip as e:
                    e.stmt = Stmt(UNDER, stmt, e.stmt)
                    raise

                stmt = Stmt(UNDER, stmt, next_stmt)

            _dbg(stmt)
            return stmt

    def _parse_and_stmt(self) -> Stmt:
        s = self._parse_basic_stmt()
        while self._take(AND):
            s2 = self._parse_basic_stmt()
            s = Stmt(AND, s, s2)
        return s

    def _parse_stmt(self) -> Stmt:
        _dbg = _debug("_PARSE_STMT")

        with indent():
            _dbg("peek", self._token.content)

            s = self._parse_basic_stmt()

            while True:
                if self._match(EXCEPT):
                    clauses = []
                    while self._take(EXCEPT):
                        self._checkeof(f"expected error-tag after {EXCEPT!r}")
                        tags = []
                        while True:
                            tag = self._take()
                            tags.append(tag)
                            if not tag.content.endswith(","):
                                break

                        _dbg(EXCEPT, tags)
                        block = self._parse_and_stmt()
                        _dbg(EXCEPT, tags, block)
                        clauses.append((tags, block))
                    s = Stmt(EXCEPT, s, clauses)
                    continue

                if self._take(AND):
                    s2 = self._parse_basic_stmt()
                    s = Stmt(AND, s, s2)
                    continue

                break

            _dbg(s)
            return s

    def parse_program(self):
        self._index: int = 0
        self.decls: list[Decl] = []
        self.errors: list[tuple[Flip, str]] = []
        with indent():
            while not self._at_end:
                try:
                    decl = self._parse_decl()
                    self.decls.append(decl)
                except Flip as e:
                    if e.decl:
                        self.decls.append(e.decl)
                    self.errors.append((e, traceback.format_exc()))
                    self._recover()
                except:
                    raise
        self.dump_ast("ast.html")
        if self.errors:
            raise Flip(
                self._token,
                "errors in program",
                errors=self.errors,
            )

    def dump_ast(self, f: str):
        p = Path(f)
        if p.suffix == ".html":
            s = f"""
<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="UTF-8">
  <meta name="viewport" content="width=device-width, initial-scale=1.0">
  <title>{self.file}</title>
  <style>
    * {{
        font-family: monospace, system;
    }}

    body {{
        width: 100vw;
    }}

    p, pre {{
        text-wrap: wrap;
    }}

    details {{
        border-top: 2px solid #444;
        border-left: 2px solid #444;
        border-right: 2px solid #CCC;
        border-bottom: 2px solid #CCC;
        padding-top: 0.25rem;
        padding-bottom: 0.25rem;
        padding-left: 1rem;
        margin-bottom: 1rem;
    }}

    details > summary {{
        padding: 0.25rem;
        font-weight: bold;
    }}

    details:not([open]) {{
        background-color: #444;
        color: #EEEFEE;
    }}

    li {{
        list-style: none;
    }}

    ul {{
        list-style-type: none;
        padding: 0;
        margin: 0;
    }}

    pre {{
        padding: 0.25rem;
        background-color: #DDDFDD;
        border-radius: 1px;
        border-top: 1px solid #444;
        border-left: 1px solid #444;
        border-right: 1px solid #CCC;
        border-bottom: 1px solid #CCC;
    }}

    main {{
        display: flex;
        flex-direction: row;
    }}

    #ast {{
        flex: 3;
        height: 100%;
    }}

    #ast .content {{
        position: static;
        overflow-y: scroll;
    }}

    #code {{
        flex: 2;
        height: 100%;
    }}

    #code-block {{
        position: static;
        overflow-y: scroll;
    }}

    span.line-number {{
        display: inline-block;
        user-select: none;
        width: 2rem;
        color: #505050;
    }}

    span.line-number::after {{
        width: 1rem;
    }}
  </style>
</head>
<body>
"""

            def _render(it, seen=None):
                nonlocal s

                if (
                    isinstance(it, (int, float, str, bool))
                    or it == UNDEFINED
                    or it is None
                ):
                    s += f"<pre>{html.escape(type(it).__name__)} : {html.escape(repr(it), False)}</pre>"
                    return

                seen = seen or set()
                it_id = id(it)
                if it_id in seen or isinstance(it, Flibbity):
                    s += f"<div>DUPLICATED ID {html.escape(hex(it_id), False)} : {html.escape(type(it).__name__, False)}</div>"
                    return

                if isinstance(it, (Decl, Stmt, Expr)):
                    # TODO: render expressions inline
                    s += f"<details open><summary>{html.escape(it.__class__.__name__, False)} kind={html.escape(it.kind, False)} id={it_id:X}</summary>"
                    _render(it.args, seen)
                    s += "</details>"
                    seen.add(it_id)
                elif isinstance(it, Token):
                    s += f"<pre>Token(id={it_id:X}, index={it.index}, line={it.line}, lex={html.escape(it.content, False)})</pre>"
                elif isinstance(it, Sequence):
                    s += "<ul>"
                    for item in it:
                        s += "<li>"
                        _render(item, seen)
                        s += "</li>"
                    s += "</ul>"
                else:
                    s += f"<pre>{html.escape(type(it).__name__, False)} : {html.escape(repr(it), False)}</pre>"

            s += "<main>"
            s += "<section id=ast><div class=content>"

            for decl in self.decls:
                _render(decl)

            s += "</div></section><section id=code>"
            s += f"<h2>{html.escape(self.file, False)}</h2>"
            s += "<pre id=code-block>"
            for i, line in enumerate(self.program.splitlines()):
                s += f"<span style='display: block;'><span class=line-number>{i + 1}</span><span>{html.escape(line, True)}</span></span>"
            s += "</pre>"

            s += "</section></main></body>\n</html>"
            p.write_text(s)
        elif p.suffix == ".json":
            pass
        else:
            raise UnsupportedOperation

    def _recover(self):
        while not self._at_end and not self._token.startswith("end-"):
            self._index += 1
        if not self._at_end:
            self._take()  # consume 'end-..' token

    def eval(self, argv: list[str], entrypoint="main"):
        if not self.decls:
            self.parse_program()

        _dbg = _debug("eval")

        runtime = Runtime(self)
        p: _Program = runtime.read("program")
        p.executable = self.file
        p.args = argv

        _dbg("PRE-EXEC")
        for decl in self.decls:
            decl.preexec(runtime)
        _dbg("END PRE-EXEC")
        print(file=sys.stderr)

        _dbg("EXEC")
        for decl in self.decls:
            decl.exec(runtime)

        entry_fn: Decl = runtime.read(entrypoint)
        try:
            entry_fn.finvoke(runtime, self.sof_token, [], {})
        except _ReturnSignal as r:
            return r.value


def get_token_col(s: str, t: Token):
    col = 1
    for c in s[: t.index]:
        if c in "\r\n":
            col = 1
        else:
            col += 1
    return col


def print_token_error(p: str, t: Token):
    if t.index >= len(p):
        print("at EOF")
    else:
        line = p.splitlines()[t.line - 1]
        col = get_token_col(p, t)
        print(line)
        print(" " * (col - 1), end="")
        print("^" * len(t))




def run(name: str, source: str, argv: list[str] | None = None) -> int:
    """Parse and run a FLIP program. Returns a process-style exit code."""
    try:
        p = Flibbity(name, source)
        p.parse_program()
        p.eval(argv or [])
        return 0
    except SystemExit as e:
        return e.code if isinstance(e.code, int) else 0
    except Flip as f:
        print()
        for e, st in f.errors:
            print_token_error(source, e.args[0])
            for arg in e.args:
                print(arg)
            print()
        return 1
    except REFlip as f:
        if f.tag == "abort":
            if isinstance(f.args[2], int):
                return f.args[2]
            print(f.args[2])
            return 1
        if f.token:
            print_token_error(source, f.token)
        print(f"  ERROR {f.tag!r}")
        for arg in f.args:
            print(arg)
        return 1
