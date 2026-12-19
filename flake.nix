{
  description = "Development shell for the SnakeEyes runtime semantics";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";

  outputs = { nixpkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
      rocq = pkgs.rocq-core_9_1;
      proofLibraries = with pkgs.rocqPackages_9_1; [ stdlib iris stdpp coq-record-update ];
      refinedc = pkgs.fetchgit {
        url = "https://gitlab.mpi-sws.org/iris/refinedc.git";
        rev = "4204a18f1422df6c26351bc1396773024196d855";
        hash = "sha256-/4RdPmlOVZkd+G/tAlVH8WUfINX5CMkLo4GVpmFl9so=";
      };
      frontend = import ./nix/frontend.nix { inherit pkgs refinedc; };
      caesium = import ./nix/caesium.nix { inherit pkgs rocq proofLibraries refinedc; };
      translationEnv = {
        nativeBuildInputs = [ frontend pkgs.stdenv.cc pkgs.python313 ];
        CERB_RUNTIME = "${frontend}/runtime";
      };
      generateCode = source: pkgs.runCommand "Code.v" translationEnv ''
        bash ${./scripts/generate-length} ${source} "$out" ${./scripts/project-varargs.py}
      '';
      generateRuntime = name:
        if name == "ArgumentPayloadCode.v" then pkgs.runCommand name translationEnv ''
          bash ${./scripts/generate-cpython-payload} ${./implementations/cpython/argument_payload.c} \
            "$out" ${./scripts/generate-length}
        '' else
        let script = if name == "IdentityCode.v"
              then ./scripts/generate-cpython else ./scripts/generate-cpython-runtime;
        in pkgs.runCommand name (translationEnv // {
          nativeBuildInputs = translationEnv.nativeBuildInputs ++ [ pkgs.xz ];
        }) ''
          bash ${script} ${pkgs.python313.src} "$out" ${./scripts/generate-length} ${name}
        '';
      proofFiles = builtins.filter (pkgs.lib.hasSuffix ".v")
        (pkgs.lib.splitString "\n" (builtins.readFile ./_CoqProject));
      exampleDirs = map builtins.dirOf (builtins.filter (pkgs.lib.hasSuffix "/Code.v") proofFiles);
      stableABI = pkgs.runCommand "stable_abi.toml" { nativeBuildInputs = [ pkgs.xz ]; } ''
        tar -xOf ${pkgs.python313.src} Python-${pkgs.python313.version}/Misc/stable_abi.toml > "$out"
      '';
      checkExample = dir:
        let name = builtins.baseNameOf dir;
            source = ./. + "/${dir}/${name}.c";
            adapter = ./. + "/${dir}/inspect.c";
            embed = ./. + "/${dir}/embed.c";
            testDir = ./. + "/${dir}";
        in ''
          cc -std=c11 -Werror=implicit-function-declaration -shared -fPIC $(python3-config --includes) \
            ${source} ${pkgs.lib.optionalString (builtins.pathExists adapter) "${adapter}"} -o ${name}.so
          python3 ${testDir}/check_${name}.py ./${name}.so
          ${pkgs.lib.optionalString (builtins.pathExists embed) ''
            cc -std=c11 -Werror=implicit-function-declaration $(python3-config --includes) \
              ${source} ${embed} $(python3-config --embed --ldflags) -o ${name}-embed
            python3 ${./scripts/check-stable-abi.py} ${stableABI} ./${name}-embed
            ./${name}-embed
          ''}
        '';
      # Full-header observers are never linked into the ABI-checked clients.
      checkProbe = dir:
        let name = builtins.baseNameOf dir;
            source = ./. + "/${dir}/${name}.c";
            probe = ./. + "/${dir}/probe.c";
        in pkgs.lib.optionalString (builtins.pathExists probe) ''
          cc -std=c11 -Werror=implicit-function-declaration $(python3-config --includes) \
            ${source} ${probe} $(python3-config --embed --ldflags) -o ${name}-probe
          ./${name}-probe
        '';
      installProof = path:
        let dir = builtins.dirOf path;
            file = builtins.baseNameOf path;
            src = if dir == "implementations/cpython" && pkgs.lib.hasSuffix "Code.v" file
              then generateRuntime file
              else if file == "Code.v"
              then generateCode (./. + "/${dir}/${builtins.baseNameOf dir}.c")
              else ./. + "/${path}";
        in "install -Dm644 ${src} ${pkgs.lib.escapeShellArg path}";
      editorSite = pkgs.writeTextDir "share/nvim/site/plugin/snakeeyes.lua" ''
        -- Use the proof engine linked to this shell's Rocq 9.1 installation.
        if vim.lsp.enable then vim.lsp.enable("vscoqtop", false) end
        vim.opt.runtimepath:prepend("${pkgs.vimPlugins.Coqtail}")
        vim.g.python3_host_prog = "${pkgs.python313.withPackages (ps: [ ps.pynvim ])}/bin/python3"
        vim.g.loaded_python3_provider = nil
        vim.g.loaded_coqtail = nil
        vim.cmd("runtime plugin/coqtail.vim")
      '';
    in {
      packages.${system}.refinedc = frontend;
      checks.${system} = {
        length = pkgs.runCommand "snakeeyes-length" {
          nativeBuildInputs = [ rocq pkgs.python313 ];
          buildInputs = [ caesium ] ++ proofLibraries;
        } ''
          cp ${./_CoqProject} _CoqProject
          ${pkgs.lib.concatMapStringsSep "\n" installProof proofFiles}
          rocq makefile -f _CoqProject -o Makefile
          make -j"$NIX_BUILD_CORES"
          python3 ${./scripts/check-assumptions.py}
          mkdir -p "$out"
          find theories examples implementations -name '*.vo' -exec cp --parents {} "$out" \;
        '';
        audit = pkgs.runCommand "snakeeyes-audit-tests" {
          nativeBuildInputs = [ rocq pkgs.python313 ];
        } ''
          python3 ${./scripts/test-assumptions.py} ${./scripts/check-assumptions.py}
          touch "$out"
        '';
        payload = pkgs.runCommand "snakeeyes-cpython-payload" {
          nativeBuildInputs = [ pkgs.stdenv.cc pkgs.python313 ];
        } ''
          test -s ${generateRuntime "ArgumentPayloadCode.v"}
          bash ${./scripts/check-cpython-payload} ${./implementations/cpython/argument_payload.c} \
            ${./implementations/cpython/argument_payload_check.inc} ${./examples/argument_swap/argument_swap.c}
          touch "$out"
        '';
        probes = pkgs.runCommand "snakeeyes-cpython-probes" {
          nativeBuildInputs = [ pkgs.stdenv.cc pkgs.python313 ];
        } ''
          ${pkgs.lib.concatMapStringsSep "\n" checkProbe exampleDirs}
          touch "$out"
        '';
        variadic = pkgs.runCommand "snakeeyes-variadic-checks" {
          nativeBuildInputs = [ pkgs.stdenv.cc pkgs.python313 ];
        } ''
          python3 ${./scripts/check-varargs.py} ${./scripts/project-varargs.py}
          touch "$out"
        '';
        cpython = pkgs.runCommand "snakeeyes-cpython" {
          nativeBuildInputs = [ pkgs.stdenv.cc pkgs.binutils pkgs.python313 ];
        } ''
          ${pkgs.lib.concatMapStringsSep "\n" checkExample exampleDirs}
          python3 ${./examples/list_pop}/check_list_pop.py ./list_pop.so ./length.so
          python3 ${./examples/c_functions}/check_c_functions.py ./c_functions.so ./state.so ./fields.so ./lookup.so ./constants.so
          python3 ${./scripts/check-stable-abi.py} ${stableABI} ./*.so
          cd ${./.}
          python3 ${./scripts/coverage.py} --manifest ${stableABI} --require-complete
          touch "$out"
        '';
      };
      devShells.${system}.default = pkgs.mkShell {
        buildInputs = [ caesium ] ++ proofLibraries;
        CERB_RUNTIME = "${frontend}/runtime";
        SNAKEEYES_ABI_MANIFEST = stableABI;
        SNAKEEYES_CPYTHON_SOURCE = pkgs.python313.src;
        packages = [
          editorSite
          pkgs.xz
          pkgs.rocqPackages_9_1.coq # Coqtail uses the matching coqidetop XML server.
          frontend
          rocq
          pkgs.python313
        ];
      };
    };
}
