module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.group_scheme_action_product_change_group
import HodgeAtoms.Nodes.Concepts.classical_fixed_cotangent_obstruction_map.product_base_cell

import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.vcomp_assoc

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "baseS" S:max => (⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩ : StackOver S)

/-- The coordinate condition supplies the base square between product structure maps. -/
theorem actionProduct_changeGroup_baseCell {S : Scheme.{u}} {G H : Over S}
    {U V : StackInGroupoids.{u}} (ρ : H ⟶ G)
    (h : StackInGroupoids.Hom U V)
    (m : StackInGroupoids.Hom V (groupSchemeActionProduct G (baseS S)).X)
    (n : StackInGroupoids.Hom U (groupSchemeActionProduct H (baseS S)).X)
    (x : StackInGroupoids.Hom V (schemeStack G.left))
    (y : StackInGroupoids.Hom U (schemeStack H.left))
    (hm : m.vcomp (actFst (G := G) (baseS S).toBase) = x)
    (hn : n.vcomp (actFst (G := H) (baseS S).toBase) = y)
    (hc : h.vcomp x = y.vcomp (schemeStackMap ρ.left)) :
    Nonempty ((h ≫ m : U.toSchPseudofunctor ⟶
      (groupSchemeActionProduct G (baseS S)).X.toSchPseudofunctor) ≅
        n ≫ groupSchemeActionProductChangeGroup ρ (baseS S)) := by
  let c := groupSchemeActionProductChangeGroup ρ (baseS S)
  let t := actFst (G := G) (baseS S).toBase
  let t' := actFst (G := H) (baseS S).toBase
  let k := schemeStackMap ρ.left
  refine actionProductBase_iso_of_fst (G := G) (Z := U)
    (h.vcomp m) (n.vcomp c) (eqToIso ?_)
  change (h.vcomp m).vcomp t = (n.vcomp c).vcomp t
  calc
    _ = h.vcomp (m.vcomp t) := (vcomp_assoc_schemeStack h m t).symm
    _ = h.vcomp x := congrArg (fun z : StackInGroupoids.Hom V (schemeStack G.left) => h.vcomp z) hm
    _ = y.vcomp k := hc
    _ = (n.vcomp t').vcomp k := congrArg (fun z : StackInGroupoids.Hom U (schemeStack H.left) => z.vcomp k) hn.symm
    _ = n.vcomp (t'.vcomp k) := (vcomp_assoc_schemeStack n t' k).symm
    _ = n.vcomp (c.vcomp t) :=
      congrArg (fun z : StackInGroupoids.Hom (groupSchemeActionProduct H (baseS S)).X
        (schemeStack G.left) => n.vcomp z) (groupSchemeActionProductChangeGroup_fst ρ (baseS S)).symm
    _ = _ := vcomp_assoc_schemeStack n c t

end HodgeAtoms
