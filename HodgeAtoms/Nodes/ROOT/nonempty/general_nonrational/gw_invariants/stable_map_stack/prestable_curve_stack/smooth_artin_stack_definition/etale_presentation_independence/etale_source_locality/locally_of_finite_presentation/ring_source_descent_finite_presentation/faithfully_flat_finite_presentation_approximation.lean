module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Etale.Descent
import StacksFrontier.RingTheory.FinitePresentation.ColimitsII.FaithfullyFlatModel

public section

open CategoryTheory Limits
open TensorProduct

/-- Stacks Project, Lemma 10.168.2: a faithfully flat finitely presented ring map
can be approximated by one over a finitely presented intermediate ring, with the
target recovered as the pushout (equivalently, the tensor product) over that ring. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality.locally_of_finite_presentation.ring_source_descent_finite_presentation.faithfully_flat_finite_presentation_approximation"]
theorem faithfully_flat_finite_presentation_approximation
    (R S T : CommRingCat) (f : R ⟶ S) (g : S ⟶ T)
    (hflat : g.hom.FaithfullyFlat) (hfp : g.hom.FinitePresentation) :
    ∃ (A₀ B₀ : CommRingCat) (f₀ : R ⟶ A₀) (i : A₀ ⟶ S) (j : A₀ ⟶ B₀) (k : B₀ ⟶ T),
      f₀ ≫ i = f ∧ j ≫ k = i ≫ g ∧
      f₀.hom.FinitePresentation ∧ j.hom.FaithfullyFlat ∧ j.hom.FinitePresentation ∧
      letI := j.hom.toAlgebra; letI := i.hom.toAlgebra; letI := k.hom.toAlgebra
      ∃ e : B₀ ⊗[A₀] S ≃ₐ[B₀] T, ∀ (b : B₀) (s : S), e (b ⊗ₜ s) = k b * g s := by
  let _ : Algebra R S := f.hom.toAlgebra
  let _ : Algebra S T := g.hom.toAlgebra
  have _ : Module.FaithfullyFlat S T := hflat
  have _ : Algebra.FinitePresentation S T := RingHom.finitePresentation_algebraMap.mp hfp
  obtain ⟨A₀, B₀, _, _, _, _, _, _, _, _, _, _, hfpA₀, hffB₀, hfpB₀, hpo⟩ :=
    Stacks.Algebra.exists_faithfullyFlat_finitePresentation_model (R := R) (A := S) (B := T)
  have hsmul1 : (CommRingCat.ofHom (algebraMap A₀ B₀)).hom.toAlgebra = ‹Algebra A₀ B₀› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  have hsmul2 : (CommRingCat.ofHom (algebraMap A₀ S)).hom.toAlgebra = ‹Algebra A₀ S› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  have hsmul3 : (CommRingCat.ofHom (algebraMap B₀ T)).hom.toAlgebra = ‹Algebra B₀ T› :=
    Algebra.algebra_ext _ _ fun _ => rfl
  refine ⟨CommRingCat.of A₀, CommRingCat.of B₀,
    CommRingCat.ofHom (algebraMap R A₀), CommRingCat.ofHom (algebraMap A₀ S),
    CommRingCat.ofHom (algebraMap A₀ B₀), CommRingCat.ofHom (algebraMap B₀ T),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x; exact (IsScalarTower.algebraMap_apply R A₀ S x).symm
  · ext x
    change (algebraMap B₀ T) ((algebraMap A₀ B₀) x) = g ((algebraMap A₀ S) x)
    rw [← IsScalarTower.algebraMap_apply A₀ B₀ T]
    exact IsScalarTower.algebraMap_apply A₀ S T x
  · exact RingHom.finitePresentation_algebraMap.mpr hfpA₀
  · rw [RingHom.FaithfullyFlat, hsmul1]; exact hffB₀
  · exact RingHom.finitePresentation_algebraMap.mpr hfpB₀
  · have _ : Algebra.IsPushout A₀ B₀ S T := hpo.symm
    let e0 : B₀ ⊗[A₀] S ≃ₐ[B₀] T := Algebra.IsPushout.equiv A₀ B₀ S T
    rw [hsmul1, hsmul2, hsmul3]
    refine ⟨e0, fun b s => ?_⟩
    exact Algebra.IsPushout.equiv_tmul A₀ B₀ S T b s

end
