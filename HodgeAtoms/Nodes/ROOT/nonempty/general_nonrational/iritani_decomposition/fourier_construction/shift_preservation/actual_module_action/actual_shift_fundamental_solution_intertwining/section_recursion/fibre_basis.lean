module
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts

public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Rank
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open scoped Classical
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "U" => _root_.SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf

/-- Matrix entries of a chosen frame as inclusion and projection maps. -/
theorem seidelFibreBasisMaps {C : Type*} [Category C] [Preadditive C]
    {J : Type} [Fintype J] {A B : C} [HasBiproduct (fun _ : J => A)]
    (e : B ≅ ⨁ fun _ : J => A) :
    ∃ (i : J → (A ⟶ B)) (r : J → (B ⟶ A)), (∀ j, i j ≫ r j = 𝟙 _) ∧
      (∀ j k, j ≠ k → i j ≫ r k = 0) ∧ (∑ j, r j ≫ i j = 𝟙 _) := by
  classical
  let T := fun _ : J => A
  refine ⟨fun j => biproduct.ι T j ≫ e.inv, fun j => e.hom ≫ biproduct.π T j, ?_, ?_, ?_⟩
  · intro j
    simp [T]
  · intro j k h
    simp [h]
  · simp only [Category.assoc, ← Preadditive.comp_sum]
    have hh (j : J) : biproduct.π T j ≫ biproduct.ι T j ≫ e.inv =
        (biproduct.π T j ≫ biproduct.ι T j) ≫ e.inv := (Category.assoc _ _ _).symm
    simp only [hh, ← Preadditive.sum_comp, biproduct.total, Category.id_comp, Iso.hom_inv_id]

/-- A point fibre of a vector bundle over a connected variety is a direct sum
of copies of the structure sheaf indexed by its rank at any specified point. -/
theorem seidelFibreBasis {X : Scheme.{0}} [PreconnectedSpace X] (p : S ⟶ X)
    (V : FiniteLocallyFreeSheaf X) (x : X) :
    ∃ (i : Fin (V.rank x) → (U ⟶ (Scheme.Modules.pullback p).obj V.obj))
      (r : Fin (V.rank x) → ((Scheme.Modules.pullback p).obj V.obj ⟶ U)),
      (∀ j, i j ≫ r j = 𝟙 _) ∧ (∀ j k, j ≠ k → i j ≫ r k = 0) ∧
      (∑ j, r j ≫ i j = 𝟙 _) := by
  let W := (FiniteLocallyFreeSheaf.pullback p).obj V
  have h (y : S) : W.rank y = V.rank x :=
    (FiniteLocallyFreeSheaf.rank_pullback_apply p V y).trans
      (V.rank.isLocallyConstant.apply_eq_of_preconnectedSpace _ _)
  obtain ⟨e⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum W h
  have e' := (Scheme.Modules.isFiniteLocallyFree S).ι.mapIso e
  rw [← FiniteLocallyFreeSheaf.pullback_obj_obj]
  let T : Fin (V.rank x) → (S).Modules := fun _ => U
  have : HasBiproduct T := inferInstanceAs (HasBiproduct (fun _ : Fin (V.rank x) => U))
  refine seidelFibreBasisMaps (C := (S).Modules) (A := U) (e' ≪≫ ?_)
  exact Sigma.whiskerEquiv (f := fun _ : ULift.{0} (Fin (V.rank x)) => U)
      (g := fun _ : Fin (V.rank x) => U) Equiv.ulift (fun _ => Iso.refl _) ≪≫
    (biproduct.isoCoproduct T).symm

end HodgeAtoms
