module

public import Mathlib.CategoryTheory.Adjunction.Basic

public section
open CategoryTheory

namespace HodgeAtoms.Stack.CotangentLocal

/-- A transition on inverse images compatible with the represented tests
transports the transpose of a section by its mate on direct images. -/
theorem chartSliceMate_change
    {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
    {U : C ⥤ D} {V : E ⥤ F} {R : D ⥤ C} {S : F ⥤ E}
    {P : C ⥤ E} {Q : D ⥤ F} (i : U ⊣ R) (j : V ⊣ S)
    (ν : P ⋙ V ⟶ U ⋙ Q)
    {G : C} {H : D} {G' : E} {H' : F}
    (ρ : U.obj G ≅ H) (ρ' : V.obj G' ≅ H')
    (k : G' ⟶ P.obj G) (l : H' ⟶ Q.obj H)
    (h : V.map k ≫ ν.app G ≫ Q.map ρ.hom = ρ'.hom ≫ l)
    {M : D} (x : G ⟶ R.obj M) :
    let b := j.homEquiv _ _ (ν.app (R.obj M) ≫ Q.map (i.counit.app M))
    ρ'.inv ≫ (j.homEquiv _ _).symm (k ≫ P.map x ≫ b) =
      l ≫ Q.map (ρ.inv ≫ (i.homEquiv _ _).symm x) := by
  intro b
  have hn : V.map (P.map x) ≫ ν.app (R.obj M) = ν.app G ≫ Q.map (U.map x) :=
    ν.naturality x
  unfold b
  apply (cancel_epi ρ'.hom).mp
  rw [ρ'.hom_inv_id_assoc, ← Category.assoc k, j.homEquiv_naturality_left_symm,
    Equiv.symm_apply_apply, V.map_comp, Category.assoc, reassoc_of% hn,
    Adjunction.homEquiv_counit, ← Category.assoc ρ'.hom, ← h]
  simp only [Category.assoc, Functor.map_comp]
  rw [← Q.map_comp_assoc, ρ.hom_inv_id, Q.map_id, Category.id_comp]

end HodgeAtoms.Stack.CotangentLocal
