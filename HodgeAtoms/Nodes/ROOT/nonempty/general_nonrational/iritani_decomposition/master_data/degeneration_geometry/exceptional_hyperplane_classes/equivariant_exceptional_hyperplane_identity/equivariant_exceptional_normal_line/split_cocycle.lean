module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_law

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules

namespace HodgeAtoms

local notation "pback" => Scheme.Modules.pullback

/-- The cocycle law for a componentwise split sum of pullback morphisms: for
arbitrary schemes and maps, the sum built from the projections, two morphisms
`φN` and `φO` between the pullbacks along `a` and `q`, and the inclusions
satisfies the cocycle law for `m`, `b` and `r` whenever both summand morphisms
do. This is `cocycle_law_of_split_decomposed` at the pullback-composition and
pullback-congruence bridges, stated over variables only. -/
theorem splitSumCocycle {P X V : Scheme} {a q : P ⟶ X} {m b r : V ⟶ P}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    {E N O : X.Modules} {jN : N ⟶ E} {jO : O ⟶ E} {pN : E ⟶ N} {pO : E ⟶ O}
    (h1 : jN ≫ pN = 𝟙 N) (h2 : jN ≫ pO = 0)
    (h3 : jO ≫ pO = 𝟙 O) (h4 : jO ≫ pN = 0)
    (htot : pN ≫ jN + pO ≫ jO = 𝟙 E)
    (φN : (pback a).obj N ⟶ (pback q).obj N) (φO : (pback a).obj O ⟶ (pback q).obj O)
    (lawN : (pullbackComp m a).inv.app N ≫ (pback m).map φN ≫
        (pullbackComp m q).hom.app N ≫ (pullbackCongr hmq).hom.app N =
      (pullbackCongr hma).hom.app N ≫ (pullbackComp b a).inv.app N ≫
        (pback b).map φN ≫ (pullbackComp b q).hom.app N ≫
        (pullbackCongr hbq).hom.app N ≫ (pullbackComp r a).inv.app N ≫
        (pback r).map φN ≫ (pullbackComp r q).hom.app N)
    (lawO : (pullbackComp m a).inv.app O ≫ (pback m).map φO ≫
        (pullbackComp m q).hom.app O ≫ (pullbackCongr hmq).hom.app O =
      (pullbackCongr hma).hom.app O ≫ (pullbackComp b a).inv.app O ≫
        (pback b).map φO ≫ (pullbackComp b q).hom.app O ≫
        (pullbackCongr hbq).hom.app O ≫ (pullbackComp r a).inv.app O ≫
        (pback r).map φO ≫ (pullbackComp r q).hom.app O) :
    (pullbackComp m a).inv.app E ≫
        (pback m).map ((pback a).map pN ≫ φN ≫ (pback q).map jN +
          (pback a).map pO ≫ φO ≫ (pback q).map jO) ≫
        (pullbackComp m q).hom.app E ≫ (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫ (pullbackComp b a).inv.app E ≫
        (pback b).map ((pback a).map pN ≫ φN ≫ (pback q).map jN +
          (pback a).map pO ≫ φO ≫ (pback q).map jO) ≫
        (pullbackComp b q).hom.app E ≫ (pullbackCongr hbq).hom.app E ≫
        (pullbackComp r a).inv.app E ≫
        (pback r).map ((pback a).map pN ≫ φN ≫ (pback q).map jN +
          (pback a).map pO ≫ φO ≫ (pback q).map jO) ≫
        (pullbackComp r q).hom.app E :=
  cocycle_law_of_split_decomposed (pullbackComp m a).inv (pullbackComp m q).hom
    (pullbackCongr hmq).hom (pullbackCongr hma).hom (pullbackComp b a).inv
    (pullbackComp b q).hom (pullbackCongr hbq).hom (pullbackComp r a).inv
    (pullbackComp r q).hom htot
    (map_inl_comp_split_sum _ _ h1 h2 φN φO) (map_inr_comp_split_sum _ _ h3 h4 φN φO)
    lawN lawO

end HodgeAtoms
