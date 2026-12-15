const EXAMPLES = ["hello", "fizzbuzz", "records", "echo", "oops"];
const $ = (id) => document.getElementById(id);
let py = null;

for (const name of EXAMPLES) {
  const o = document.createElement("option");
  o.value = o.textContent = name + ".flip";
  $("ex").append(o);
}

async function loadExample() {
  const r = await fetch("examples/" + $("ex").value);
  $("src").value = await r.text();
  $("stdin").value = $("ex").value === "echo.flip" ? "4\n5\nabc\n\n" : "";
}
$("ex").addEventListener("change", loadExample);

async function boot() {
  await loadExample();
  py = await loadPyodide({ indexURL: "pyodide/" });
  const code = await (await fetch("flip.py")).text();
  py.FS.writeFile("/flip.py", code);
  py.runPython("import sys; sys.path.insert(0, '/'); import flip");
  $("status").textContent = "Ready.";
  $("run").disabled = false;
}

function run() {
  const out = $("output");
  out.textContent = "";
  const lines = $("stdin").value.split("\n");
  let i = 0;
  py.setStdin({ stdin: () => (i < lines.length ? lines[i++] : null) });
  py.setStdout({ batched: (s) => (out.textContent += s + "\n") });
  py.setStderr({ batched: () => {} });
  py.globals.set("src", $("src").value);
  let rc;
  try {
    rc = py.runPython("flip.run('demo.flip', src, [])");
  } catch (e) {
    out.textContent += "internal error: " + e.message + "\n";
    rc = -1;
  }
  $("status").textContent = "Exited with code " + rc + ".";
  try {
    $("astview").srcdoc = py.FS.readFile("ast.html", { encoding: "utf8" });
  } catch (e) {
    $("astview").srcdoc = "";
  }
}
$("run").addEventListener("click", run);
boot().catch((e) => ($("status").textContent = "Failed to load: " + e.message));
