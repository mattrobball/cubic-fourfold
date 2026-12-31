module

public meta import HodgeAtoms.Blueprint.Attr

public import Other.AlgebraicTopology.Singular.CohomologyZero
public import TauCeti.RingTheory.NovikovSeries.Grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.energy_completion_and_character_derivation.character_derivation_public.finiteDegreeSubalgebra
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.Lie.Prod
import Mathlib.Algebra.Module.GradedModule
import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Enriched.Ordinary.Basic
import Mathlib.CategoryTheory.Groupoid.VertexGroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.Data.FunLike.Fintype
import Mathlib.GroupTheory.Complement
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.DirectSum.Basis
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.LocallyConstant.Algebra
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
import TauCeti.CategoryTheory.Sites.ExtensionByZero.Basic
public import TauCeti.CategoryTheory.Sites.Preadditive
import TauCeti.CategoryTheory.Sites.Pullback
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory
open scoped Classical

open HodgeAtoms

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

open gw_invariants.numerical_curve_classes
  (effectiveNumericalCurveClasses energyOnEffectiveNumericalClasses)

/-- The finite-degree subalgebra of a Novikov series algebra is graded by the degree
pieces restricted from `TauCeti.NovikovSeries.gradeBy`. -/
theorem finiteDegreeSubalgebra_gradedAlgebra
    {R : Type*} [CommRing R] {M : Type*} [AddCommMonoid M]
    (g : M →+ ℤ) (e : M →+ ℝ) :
    let A := HodgeAtoms.ESeries.finiteDegreeSubalgebra (R := R) g e
    letI : Module R A := Algebra.toModule
    let pieces : ℤ → Submodule R A := fun w =>
      (TauCeti.NovikovSeries.gradeBy R e g w).comap A.val.toLinearMap
    Nonempty (GradedAlgebra pieces) := by
  intro A pieces
  have hGradedOfProj :
      ∀ {A0 : Type _} [CommRing A0] [Algebra R A0]
        (p : ℤ → Submodule R A0)
        (hone : (1 : A0) ∈ p 0)
        (hmul : ∀ i j (a b : A0), a ∈ p i → b ∈ p j → a * b ∈ p (i + j))
        (proj : ∀ w : ℤ, A0 →+ p w)
        (_hself : ∀ w (y : p w), proj w y.1 = y)
        (_hne : ∀ w v, v ≠ w → ∀ (y : p v), proj w y.1 = 0)
        (_hsum : ∀ a : A0, ∃ s : Finset ℤ, ∑ w ∈ s, ((proj w a : p w) : A0) = a),
        Nonempty (GradedAlgebra p) := by
    intro A0 _ _ p hone hmul proj hself hne hsum
    have hproj_coe (x : DirectSum ℤ (fun w => p w)) (w : ℤ) :
        proj w (DirectSum.coeAddMonoidHom p x) = x w := by
      induction x using DirectSum.induction_on with
      | zero => simp
      | of v y =>
        rw [DirectSum.coeAddMonoidHom_of]
        by_cases hvw : v = w
        · subst hvw
          rw [DirectSum.of_eq_same, hself]
        · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hvw), hne w v hvw]
      | add x y hx hy =>
        rw [map_add, map_add, hx, hy, DirectSum.add_apply]
    have hInternal : DirectSum.IsInternal p := by
      refine ⟨fun x y hxy => DirectSum.ext fun w => ?_, fun a => ?_⟩
      · rw [← hproj_coe x w, ← hproj_coe y w, hxy]
      · obtain ⟨s, hs⟩ := hsum a
        refine ⟨∑ w ∈ s, DirectSum.of (fun w => p w) w (proj w a), ?_⟩
        rw [map_sum]
        simpa only [DirectSum.coeAddMonoidHom_of] using hs
    let _ : DirectSum.Decomposition p := hInternal.chooseDecomposition
    exact ⟨{ one_mem := hone, mul_mem := hmul }⟩
  let proj : ∀ w : ℤ, A →+ pieces w := fun w =>
    { toFun := fun a =>
        ⟨⟨TauCeti.NovikovSeries.gradeProj R e g w a.1, by
          refine (Set.finite_singleton w).subset ?_
          rintro z ⟨β, hβ, rfl⟩
          exact TauCeti.NovikovSeries.mem_gradeBy_iff.mp
            (TauCeti.NovikovSeries.gradeProj_mem_gradeBy g w a.1) hβ⟩,
          TauCeti.NovikovSeries.gradeProj_mem_gradeBy g w a.1⟩
      map_zero' := by
        apply Subtype.ext; apply Subtype.ext
        exact map_zero (TauCeti.NovikovSeries.gradeProj R e g w)
      map_add' := fun a b => by
        apply Subtype.ext; apply Subtype.ext
        exact map_add (TauCeti.NovikovSeries.gradeProj R e g w) a.1 b.1 }
  exact hGradedOfProj (A0 := A) pieces
    (by
      change (1 : TauCeti.NovikovSeries R M e) ∈
        TauCeti.NovikovSeries.gradeBy R e g 0
      exact SetLike.GradedOne.one_mem)
    (fun i j a b ha hb => by
      change a.1 * b.1 ∈ TauCeti.NovikovSeries.gradeBy R e g (i + j)
      exact SetLike.GradedMul.mul_mem ha hb)
    proj
    (fun w y => by
      apply Subtype.ext; apply Subtype.ext
      exact TauCeti.NovikovSeries.gradeProj_eq_self_of_mem_gradeBy y.2)
    (fun w v hvw y => by
      apply Subtype.ext; apply Subtype.ext
      exact TauCeti.NovikovSeries.gradeProj_eq_zero_of_mem_gradeBy hvw y.2)
    (fun a => by
      have hfin : (g '' a.1.support).Finite := a.property
      refine ⟨hfin.toFinset, ?_⟩
      apply Subtype.ext
      change A.val (∑ w ∈ hfin.toFinset, ((proj w a : pieces w) : A)) = a.1
      rw [map_sum A.val]
      exact TauCeti.NovikovSeries.sum_gradeProj_eq_self (by simp))

/-- Every value of the actual Novikov grading on effective numerical curve classes is even. -/
theorem actualNovikovGrading_even
    {k : Type*} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom]
    (N : ℕ) [SmoothOfRelativeDimension N X.hom]
    (β : effectiveNumericalCurveClasses X.hom) :
    Even (novikov_ring.actualNovikovGrading X N β) := by
  unfold novikov_ring.actualNovikovGrading
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.grading_of_curve_monomials.gradingOfCurveMonomials
  dsimp only [AddMonoidHom.comp_apply, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.zero_apply]
  simp only [mul_zero, add_zero]
  exact even_two_mul _

-- Keep the local abbreviations in the instantiated coefficient-family statements.

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
