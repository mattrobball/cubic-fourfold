module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.strict.pasted_cells

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- The unit condition on the fixing cell survives restriction along the
change of group, including the equality transports on both projections. -/
theorem bigJFixed_change_unit {A W L B M : SchPseudofunctor.{0}}
    (p : A ⟶ W) (j : W ⟶ L) {g : W ⟶ B} {i : B ⟶ M}
    {pr act a : L ⟶ M} (hp : g ≫ i = j ≫ pr)
    (fix : g ≫ i ≅ j ≫ a) (θ : a ≅ act) {r s : A ⟶ M}
    (e : r = (p ≫ g) ≫ i) (e₀ : r = s) (e₁ : s = (p ≫ g) ≫ i)
    (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : A.obj V)
    (h : ∃ c, cellAt (fix ≪≫ whiskerLeftIso j θ).hom V (F(p,V).obj x) = eqToHom c) :
    let b := eqToIso e ≪≫ restrictCell p j (eqToIso hp)
    let z := eqToIso e₀ ≪≫ eqToIso e₁ ≪≫ restrictCellThen p j fix θ
    ∃ c, cellAt b.inv V x = eqToHom c ≫ cellAt z.inv V x := by
  intro b z
  subst s
  subst r
  let y := F(p,V).obj x
  obtain ⟨c,hc⟩ := h
  have ht {f f' : W ⟶ M} (h : f = f') :
      cellAt (eqToIso h).hom V y = eqToHom (congrArg (fun k => F(k,V).obj y) h) := by
    subst f'
    rfl
  have hb : cellAt b.hom V x = eqToHom (congrArg (fun k => F(k,V).obj y) hp) := by
    change 𝟙 _ ≫ 𝟙 _ ≫ cellAt (eqToIso hp).hom V y ≫ 𝟙 _ = _
    erw [Category.id_comp,Category.id_comp,Category.comp_id]
    exact ht hp
  have hz : cellAt z.hom V x = eqToHom c := by
    change 𝟙 _ ≫ 𝟙 _ ≫ (𝟙 _ ≫ cellAt fix.hom V y ≫ 𝟙 _) ≫ cellAt θ.hom V (F(j,V).obj y) = _
    erw [Category.id_comp,Category.id_comp,Category.id_comp,Category.comp_id]
    exact hc
  have hi {t t' : A ⟶ M} (v : t ≅ t') {l} (hv : cellAt v.hom V x = eqToHom l) :
      cellAt v.inv V x = eqToHom l.symm := by
    have hinv : cellAt v.hom V x ≫ cellAt v.inv V x = 𝟙 _ :=
      congrArg (fun k => cellAt k V x) v.hom_inv_id
    rw [hv] at hinv
    apply (cancel_epi (eqToHom l)).mp
    rw [hinv,eqToHom_trans]
    rfl
  refine ⟨(congrArg (fun k => F(k,V).obj y) hp).symm.trans c,?_⟩
  erw [hi b hb,hi z hz,eqToHom_trans]

end HodgeAtoms.Stack
