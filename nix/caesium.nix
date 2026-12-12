{ pkgs, rocq, proofLibraries, refinedc }:

pkgs.runCommand "caesium-proofmode-rocq-${rocq.version}" {
  nativeBuildInputs = [ rocq ];
  buildInputs = proofLibraries;
} ''
  cp -r ${refinedc}/theories/{lithium,caesium} .
  mkdir -p refinedc/typing
  cp ${refinedc}/theories/typing/{base,annotations}.v refinedc/typing/
  chmod -R u+w .
  cp caesium/config/{default_config,selected_config}.v
  rocq makefile -o Makefile -Q lithium lithium -Q caesium caesium -Q refinedc refinedc \
    $(find . -name '*.v')
  make -j"$NIX_BUILD_CORES" refinedc/typing/annotations.vo
  dest="$out/lib/coq/${rocq.rocq-version}/user-contrib"
  mkdir -p "$dest"
  find . -name '*.vo' -exec cp --parents {} "$dest" \;
''
