import Examples.Hello

def main : IO Unit := do
  IO.println (RustAst.renderRustModule Examples.Hello.helloModule)
