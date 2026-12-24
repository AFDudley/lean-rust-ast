import Examples.Hello

def main : IO Unit := do
  IO.print (RustAst.renderRustModule Examples.Hello.helloModule).val
