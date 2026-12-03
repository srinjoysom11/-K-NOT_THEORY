let pkgs = import (fetchTarball "https://releases.nixos.org/nixos/unstable/nixos-26.11pre1046609.643809054d65/nixexprs.tar.xz") {};
    o = pkgs.ocamlPackages;
in pkgs.mkShell {
  packages = [ o.ocaml o.dune_3 o.findlib o.menhir o.menhirLib o.calendar o.ppx_deriving o.ppx_deriving_yojson o.ppxlib
               o.yojson o.zarith o.ocamlgraph o.progress o.domainslib o.core o.logs o.unionFind o.visitors pkgs.gmp ];
}
