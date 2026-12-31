module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.marked_iso
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Field.IsField
public import TauCeti.AlgebraicGeometry.VectorBundle.Affine.Semilocal
public import StacksFrontier.AlgebraicGeometry.Modules.FreeSheafMatrix
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeProjection
public import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolGeneral.NormalizationUniformizer

public meta import HodgeAtoms.Blueprint.Attr
public noncomputable section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open CategoryTheory.Limits MonoidalCategory
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)

/-- Every functional on `K` factors through `a`, and `K`, `Q` have the same rank at
the point of `Spec ℂ`; hence `a` is an isomorphism. -/
@[blueprint "HodgeAtoms.seidelPointFunctional"]
theorem seidelPointFunctional (K Q : FiniteLocallyFreeSheaf S) (a : K.obj ⟶ Q.obj)
    (hr : K.rank default = Q.rank default)
    (h : ∀ φ : K.obj ⟶ 𝟙_ (S).Modules, ∃ ψ : Q.obj ⟶ 𝟙_ (S).Modules, a ≫ ψ = φ) :
    IsIso a := by
  haveI : Subsingleton (PrimeSpectrum ℂ) :=
    PrimeSpectrum.subsingleton_iff_isField_of_isReduced.mpr (Field.toIsField ℂ)
  haveI : Finite (MaximalSpectrum ℂ) := Stacks.Chow.finite_maximalSpectrum_of_finite ℂ ℂ
  have hpt : ∀ x : S, x = default := fun x => Subsingleton.elim x default
  obtain ⟨eK⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum K
    (n := K.rank default) (fun x => by rw [hpt x])
  obtain ⟨eQ⟩ := FiniteLocallyFreeSheaf.nonempty_iso_free_of_finite_maximalSpectrum Q
    (n := K.rank default) (fun x => by rw [hpt x]; exact hr.symm)
  let α : K.obj ≅ Stacks.FreeSheafMatrix.F S (K.rank default) :=
    (Scheme.Modules.isFiniteLocallyFree S).ι.mapIso eK
  let β : Q.obj ≅ Stacks.FreeSheafMatrix.F S (K.rank default) :=
    (Scheme.Modules.isFiniteLocallyFree S).ι.mapIso eQ
  have hex : ∀ i : ULift (Fin (K.rank default)), ∃ ψ : Q.obj ⟶ 𝟙_ (S).Modules,
      a ≫ ψ = α.hom ≫ Stacks.SheafOfModules.freeProjection i := fun i => h _
  choose ψ hψ using hex
  let b : Q.obj ⟶ K.obj := ∑ i, ψ i ≫ SheafOfModules.ιFree i ≫ α.inv
  have hb : a ≫ b = 𝟙 K.obj := by
    calc a ≫ b = ∑ i, (a ≫ ψ i) ≫ SheafOfModules.ιFree i ≫ α.inv := by
          simp only [b, Preadditive.comp_sum, Category.assoc]
      _ = ∑ i, α.hom ≫ (Stacks.SheafOfModules.freeProjection i ≫
            SheafOfModules.ιFree i) ≫ α.inv := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hψ i]
          simp only [Category.assoc]
      _ = α.hom ≫ (∑ i, Stacks.SheafOfModules.freeProjection i ≫
            SheafOfModules.ιFree i) ≫ α.inv := by
          simp only [← Preadditive.sum_comp, ← Preadditive.comp_sum]
      _ = 𝟙 K.obj := by
          have hsum : (∑ i, Stacks.SheafOfModules.freeProjection i ≫
                SheafOfModules.ιFree i) =
              𝟙 (Stacks.FreeSheafMatrix.F S (K.rank default)) :=
            Stacks.SheafOfModules.sum_freeProjection_comp_ιFree
          rw [hsum, Category.id_comp, Iso.hom_inv_id]
  let A : Stacks.FreeSheafMatrix.F S (K.rank default) ⟶
      Stacks.FreeSheafMatrix.F S (K.rank default) := α.inv ≫ a ≫ β.hom
  let B : Stacks.FreeSheafMatrix.F S (K.rank default) ⟶
      Stacks.FreeSheafMatrix.F S (K.rank default) := β.inv ≫ b ≫ α.hom
  have hAB : A ≫ B = 𝟙 _ := by
    calc A ≫ B = α.inv ≫ (a ≫ b) ≫ α.hom := by simp [A, B]
      _ = 𝟙 _ := by rw [hb, Category.id_comp, Iso.inv_hom_id]
  have hBA : B ≫ A = 𝟙 _ := by
    have h1 : Stacks.FreeSheafMatrix.toMatrix B * Stacks.FreeSheafMatrix.toMatrix A = 1 := by
      rw [← Stacks.FreeSheafMatrix.toMatrix_comp, hAB, Stacks.FreeSheafMatrix.toMatrix_id]
    have h2 : Stacks.FreeSheafMatrix.toMatrix A * Stacks.FreeSheafMatrix.toMatrix B = 1 :=
      (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin (K.rank default)))).mp h1
    apply (Stacks.FreeSheafMatrix.toMatrixEquiv (K.rank default) (K.rank default)).injective
    show Stacks.FreeSheafMatrix.toMatrix (B ≫ A) =
      Stacks.FreeSheafMatrix.toMatrix (𝟙 _)
    rw [Stacks.FreeSheafMatrix.toMatrix_comp, h2, Stacks.FreeSheafMatrix.toMatrix_id]
  have ha : a = α.hom ≫ A ≫ β.inv := by simp [A]
  rw [ha]
  haveI : IsIso A := ⟨⟨B, hAB, hBA⟩⟩
  infer_instance
end HodgeAtoms
