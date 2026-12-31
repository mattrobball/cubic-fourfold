module

public import Mathlib.CategoryTheory.Adjunction.Basic

public section

namespace HodgeAtoms.Stack

open CategoryTheory

/-- An isomorphic unit and left-hand map give an adjunction mate isomorphism,
with the comparison preserved under equalities of the endpoints. -/
theorem adjunctionIsoWithEndpointTransport
    {C D : Type*} [Category* C] [Category* D]
    {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {Z : C} {Q K₂ : D}
    (m : F.obj Z ⟶ Q) (κ : Q ⟶ K₂)
    (hunit : IsIso (adj.unit.app Z)) (hm : IsIso m)
    {W U : C} (a : W = Z) (b : U = G.obj Q)
    (p : U ⟶ G.obj K₂) (t : W ⟶ G.obj K₂)
    (hp : eqToHom b.symm ≫ p = G.map κ)
    (ht : eqToHom a.symm ≫ t = (adj.homEquiv Z K₂) (m ≫ κ)) :
    ∃ i : W ≅ U, i.hom ≫ p = t := by
  letI : IsIso (adj.unit.app Z) := hunit
  letI : IsIso m := hm
  subst W
  subst U
  simp only [eqToHom_refl, Category.id_comp] at hp ht
  refine ⟨asIso (adj.unit.app Z ≫ G.map m), ?_⟩
  rw [hp, ht]
  change (adj.unit.app Z ≫ G.map m) ≫ G.map κ =
    (adj.homEquiv Z K₂) (m ≫ κ)
  exact ((congrArg (· ≫ G.map κ) (adj.homEquiv_unit Z Q m)).symm.trans
    (adj.homEquiv_naturality_right m κ).symm)

/-- Transporting an isomorphism along endpoint equalities preserves a map
equality when the transported source map is the descended one. -/
theorem eqToIso_trans_map_eq_of_hom_inv
    {C : Type*} [Category* C]
    {X M U Y T : C} {snd : Y ⟶ T} {g : U ⟶ T} {f : X ⟶ T}
    {descended : M ⟶ T} {i : M ≅ U}
    (hTarget : X = M) (hObj : Y = U)
    (hModel : eqToHom hObj.symm ≫ snd = g)
    (hi : i.hom ≫ g = descended) (ht2 : eqToHom hTarget.symm ≫ f = descended) :
    ∃ e : X ≅ Y, e.hom ≫ snd = f := by
  refine ⟨(eqToIso hTarget).trans (i.trans (eqToIso hObj.symm)), ?_⟩
  calc ((eqToIso hTarget).trans (i.trans (eqToIso hObj.symm))).hom ≫ snd
      = eqToHom hTarget ≫ (i.hom ≫ (eqToHom hObj.symm ≫ snd)) := by
        rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
        rfl
    _ = eqToHom hTarget ≫ (i.hom ≫ g) := by rw [hModel]
    _ = eqToHom hTarget ≫ descended := by rw [hi]
    _ = f := by
        rw [← ht2, ← Category.assoc]
        exact (congrArg (· ≫ f) (Iso.hom_inv_id (eqToIso hTarget))).trans
          (Category.id_comp _)

end HodgeAtoms.Stack
