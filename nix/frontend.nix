{ pkgs, refinedc }:

let
  ocaml = pkgs.ocaml-ng.ocamlPackages_4_14;
  cerberus = pkgs.fetchFromGitHub {
    owner = "rems-project";
    repo = "cerberus";
    rev = "f11e6b335a687c1b77539f7e5695607d09dfc3ea";
    hash = "sha256-dv3ZB2KUSNV0XAN285vHZ80M5IaZF2k/ZUfLWGc+rZA=";
  };
in pkgs.runCommand "refinedc-frontend" {
  nativeBuildInputs = [
    pkgs.stdenv.cc pkgs.makeWrapper ocaml.ocaml ocaml.findlib ocaml.dune_3
    ocaml.earley ocaml.lem ocaml.menhir
  ];
  buildInputs = with ocaml; [
    lem earley sexplib janeStreet.ppx_sexp_conv cmdliner sha yojson pprint
    toml ubase menhirLib ppx_deriving zarith result
  ];
} ''
  cp -r ${refinedc}/{frontend,dune-project,refinedc.opam} .
  cp -r ${cerberus} cerberus
  chmod -R u+w .
  substituteInPlace frontend/cerb_wrapper.ml --replace-fail '"cc -E -C' '"cc -std=c11 -E -C'
  make -C cerberus prelude-src >lem.log 2>&1 || { tail -30 lem.log; exit 1; }
  dune build -j "$NIX_BUILD_CORES" --profile release frontend/main.exe
  mkdir -p "$out/bin" "$out/lib/cerberus-lib"
  ln -s ${cerberus}/runtime "$out/runtime"
  ln -s ${cerberus}/runtime "$out/lib/cerberus-lib/runtime"
  cp _build/default/frontend/main.exe "$out/bin/refinedc"
  wrapProgram "$out/bin/refinedc" --set CERB_INSTALL_PREFIX "$out"
''
