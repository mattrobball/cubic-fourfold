module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- At the unit the two marked-map comparisons differ by equality
transport. The change from the strictly invariant forgetful map to
the actual forgetful map preserves this unit equation. -/
theorem bigJFixed_domain_unit_cell {M B Z : SchPseudofunctor.{0}}
    {p p' : M ⟶ B} (ψ : p ≅ p') {pr act : Z ⟶ M} (hi : act ≫ p' = pr ≫ p')
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (z : Z.obj V) {t : M.obj V}
    (f : F(pr,V).obj z ⟶ t) (g : F(act,V).obj z ⟶ t)
    (c : F(pr,V).obj z = F(act,V).obj z) (hf : f = eqToHom c ≫ g) :
    let u := whiskerLeftIso pr ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso act ψ.symm
    F(p,V).map f = cellAt u.hom V z ≫ F(p,V).map g := by
  intro u
  have hx {s s' : Z ⟶ B} (h : s = s') :
      cellAt (eqToIso h).hom V z = eqToHom (congrArg (fun k => F(k,V).obj z) h) := by
    subst s'
    rfl
  have he : cellAt (eqToIso hi.symm).hom V z = F(p',V).map (eqToHom c) := by
    rw [hx,CategoryTheory.eqToHom_map]
    rfl
  have hn : F(p,V).map (eqToHom c) ≫ cellAt ψ.hom V (F(act,V).obj z) =
      cellAt ψ.hom V (F(pr,V).obj z) ≫ F(p',V).map (eqToHom c) :=
    (ψ.hom.as.app V).toNatTrans.naturality _
  have hm : cellAt ψ.hom V (F(act,V).obj z) ≫ cellAt ψ.inv V (F(act,V).obj z) = 𝟙 _ :=
    congrArg (fun k => cellAt k V (F(act,V).obj z)) ψ.hom_inv_id
  change F(p,V).map f = (cellAt ψ.hom V (F(pr,V).obj z) ≫
    cellAt (eqToIso hi.symm).hom V z ≫ cellAt ψ.inv V (F(act,V).obj z)) ≫ F(p,V).map g
  erw [he,← Category.assoc _ _ (cellAt ψ.inv V (F(act,V).obj z)),← hn,
    Category.assoc _ _ (cellAt ψ.inv V (F(act,V).obj z)),hm,Category.comp_id,hf,
    CategoryTheory.Functor.map_comp]

end HodgeAtoms.Stack
