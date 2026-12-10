{
  description = "Development shell for the Snakiris runtime semantics";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-unstable";
  inputs.coqPkgs.url = "github:NixOS/nixpkgs/nixos-23.05";

  outputs = { nixpkgs, coqPkgs, ... }:
    let
      system = "x86_64-linux";
      pkgs = nixpkgs.legacyPackages.${system};
    in {
      devShells.${system}.default = pkgs.mkShell {
        packages = [
          coqPkgs.legacyPackages.${system}.coq_8_16
          pkgs.python313
        ];
      };
    };
}
