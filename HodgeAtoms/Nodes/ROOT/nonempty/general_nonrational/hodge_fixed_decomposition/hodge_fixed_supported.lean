module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.equivariance_clause
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span
import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Divisibility.Prod
public import Mathlib.Algebra.GCDMonoid.PUnit
public import Mathlib.Algebra.GroupWithZero.Action.Pointwise.Finset
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.Module.GradedModule
public import Mathlib.Algebra.Module.Torsion.Prod
public import Mathlib.Algebra.Order.PUnit
public import Mathlib.Algebra.Order.Ring.Prod
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Algebra.Order.Star.Prod
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.CategoryTheory.Bicategory.Product
public import Mathlib.CategoryTheory.Comma.Final
public import Mathlib.CategoryTheory.Discrete.SumsProducts
public import Mathlib.CategoryTheory.Enriched.Limits.HasConicalProducts
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Preadditive.Comma
public import Mathlib.Computability.Primrec.Basic
public import Mathlib.Condensed.Discrete.Characterization
public import Mathlib.Data.Finset.Functor
public import Mathlib.Data.Finset.Grade
public import Mathlib.Data.Finset.Interval
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.GroupTheory.GroupAction.CardCommute
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.LinearAlgebra.FreeProduct.Basic
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.GradedAlgebra.TensorProduct
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.Topology.Order.LowerUpperTopology
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.Homology.Monoidal.Braiding

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct
open HodgeAtoms.TwistInvariance

namespace HodgeAtoms

/-- Vectors fixed by the Hodge group are supported on the Hodge classes: if every rational Hodge
class lies in the span of `φ '' S`, then for any complex vector space `T` and `v : J → T` (the
coordinates of an element of `H^*(Y;ℂ) ⊗ T`) fixed by every matrix of
`smoothProjectiveHodgeGroupMatrices Y φ`, the coordinates outside `S` vanish. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_fixed_supported"]
theorem smoothProjectiveHodgeGroupMatrices_fixed_supported (Y : SmoothProjectiveComplexVariety)
    {J : Type} [Fintype J] [DecidableEq J]
    (φ : Module.Basis J ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)))
    (S : Finset J)
    (hspan : ∀ v : (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)),
      (1 : ℂ) ⊗ₜ[ℚ] v ∈ ⨆ p : ℤ, (smoothProjectiveBettiHodgeStructure Y.over).piece (p, p) →
        v ∈ Submodule.span ℚ (φ '' S))
    {T : Type*} [AddCommGroup T] [Module ℂ T] (v : J → T)
    (hfix : ∀ M ∈ @smoothProjectiveHodgeGroupMatrices
      (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type))
      _ _ (componentwiseBettiHodgeFacts Y.over).1
      (smoothProjectiveBettiHodgeStructure Y.over) J inferInstance inferInstance φ,
      ∀ β, ∑ α, M β α • v α = v β) :
    ∀ β ∉ S, v β = 0 := by
  classical
  have : FiniteDimensional ℚ (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) :=
    (componentwiseBettiHodgeFacts Y.over).1
  have gen : Offline.hodgeGroupComplexFixedSubspace (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over)
      ≤ Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φ) '' (S : Set J)) := by
    rw [hodgeGroupComplexFixedSubspace_eq_span]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨⟨x, hx⟩, rfl⟩
    have hxS : x ∈ Submodule.span ℚ (φ '' (S : Set J)) := hspan x hx
    refine Submodule.span_induction (p := fun y _ =>
      (1 : ℂ) ⊗ₜ[ℚ] y ∈ (Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φ) '' (S : Set J))).restrictScalars ℚ) ?_ ?_ ?_ ?_ hxS
    · intro z hz
      obtain ⟨γ, hγ, rfl⟩ := hz
      rw [← Algebra.TensorProduct.basis_apply]
      exact Submodule.subset_span ⟨γ, hγ, rfl⟩
    · rw [TensorProduct.tmul_zero]
      exact Submodule.zero_mem _
    · intro a b ha hb iha ihb
      rw [TensorProduct.tmul_add]
      exact add_mem iha ihb
    · intro a b hb ihb
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem _ a ihb
  have coord0 : ∀ y ∈ Offline.hodgeGroupComplexFixedSubspace (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over),
      ∀ β ∉ S, ((Algebra.TensorProduct.basis ℂ φ)).coord β y = 0 := by
    intro y hy β hβ
    have hy' : y ∈ Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φ) '' (S : Set J)) := gen hy
    have hle : Submodule.span ℂ ((Algebra.TensorProduct.basis ℂ φ) '' (S : Set J))
        ≤ LinearMap.ker (((Algebra.TensorProduct.basis ℂ φ)).coord β) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨α, hα, rfl⟩
      have hne : α ≠ β := fun e => hβ (Finset.mem_coe.1 (e ▸ hα))
      simp [LinearMap.mem_ker, Module.Basis.coord_apply, Module.Basis.repr_self, hne]
    exact hle hy'
  intro β hβ
  have key : ∀ i, (Module.Basis.ofVectorSpace ℂ T).coord i (v β) = 0 := by
    intro i
    have hyfix : (∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • (Algebra.TensorProduct.basis ℂ φ) α) ∈
        Offline.hodgeGroupComplexFixedSubspace (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) := by
      rw [Offline.mem_hodgeGroupComplexFixedSubspace_iff]
      intro g
      have hmem : (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) ∈
          @smoothProjectiveHodgeGroupMatrices (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) _ _
            (componentwiseBettiHodgeFacts Y.over).1 (smoothProjectiveBettiHodgeStructure Y.over) J _ _ φ := ⟨g, rfl⟩
      have hfixc : ∀ δ, (∑ α, (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α * ((Module.Basis.ofVectorSpace ℂ T).coord i (v α))) = (Module.Basis.ofVectorSpace ℂ T).coord i (v δ) := by
        intro δ
        have h := hfix _ hmem δ
        have h2 := congrArg ((Module.Basis.ofVectorSpace ℂ T).coord i) h
        simp only [map_sum, map_smul, smul_eq_mul] at h2
        exact h2
      have hAb : ∀ α, ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap) ((Algebra.TensorProduct.basis ℂ φ) α)
          = ∑ δ, (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α • (Algebra.TensorProduct.basis ℂ φ) δ := by
        intro α
        rw [← Module.Basis.sum_repr (Algebra.TensorProduct.basis ℂ φ) (((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap) ((Algebra.TensorProduct.basis ℂ φ) α))]
        apply Finset.sum_congr rfl
        intro δ _
        rw [LinearMap.toMatrix_apply]
      have hAy : ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap) (∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • (Algebra.TensorProduct.basis ℂ φ) α)
          = ∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • (Algebra.TensorProduct.basis ℂ φ) α := by
        calc _ = ∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap) ((Algebra.TensorProduct.basis ℂ φ) α) := by
              rw [map_sum]
              apply Finset.sum_congr rfl
              intro α _
              exact map_smul _ _ _
          _ = ∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • (∑ δ, (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α • (Algebra.TensorProduct.basis ℂ φ) δ) := by
              apply Finset.sum_congr rfl
              intro α _
              rw [hAb α]
          _ = ∑ α, ∑ δ, ((LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α * ((Module.Basis.ofVectorSpace ℂ T).coord i (v α))) • (Algebra.TensorProduct.basis ℂ φ) δ := by
              apply Finset.sum_congr rfl
              intro α _
              rw [Finset.smul_sum]
              apply Finset.sum_congr rfl
              intro δ _
              rw [smul_smul]
              congr 1
              exact mul_comm _ _
          _ = ∑ δ, ∑ α, ((LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α * ((Module.Basis.ofVectorSpace ℂ T).coord i (v α))) • (Algebra.TensorProduct.basis ℂ φ) δ := Finset.sum_comm
          _ = ∑ δ, (∑ α, (LinearMap.toMatrix (Algebra.TensorProduct.basis ℂ φ) (Algebra.TensorProduct.basis ℂ φ) ((hodgeGroupComplexPointActionHom (⨁ k : ℕ, (Singular.Cohomology ℚ (TopCat.of (ComplexPoint Y.over)) k : Type)) (smoothProjectiveBettiHodgeStructure Y.over) g).toLinearMap)) δ α * ((Module.Basis.ofVectorSpace ℂ T).coord i (v α))) • (Algebra.TensorProduct.basis ℂ φ) δ := by
              apply Finset.sum_congr rfl
              intro δ _
              exact Finset.sum_smul.symm
          _ = ∑ δ, ((Module.Basis.ofVectorSpace ℂ T).coord i (v δ)) • (Algebra.TensorProduct.basis ℂ φ) δ := by
              apply Finset.sum_congr rfl
              intro δ _
              rw [hfixc δ]
      exact hAy
    have hc0 := coord0 _ hyfix β hβ
    have hcb : ((Algebra.TensorProduct.basis ℂ φ)).coord β (∑ α, ((Module.Basis.ofVectorSpace ℂ T).coord i (v α)) • (Algebra.TensorProduct.basis ℂ φ) α) = (Module.Basis.ofVectorSpace ℂ T).coord i (v β) := by
      rw [map_sum]
      rw [Finset.sum_eq_single β]
      · simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self]
      · intro α _ hα
        simp [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self, hα]
      · simp
    rw [hcb] at hc0
    exact hc0
  have hrep : (Module.Basis.ofVectorSpace ℂ T).repr (v β) = 0 := Finsupp.ext fun i => by
    have h := key i
    rw [Module.Basis.coord_apply] at h
    simpa using h
  exact (Module.Basis.ofVectorSpace ℂ T).repr.injective (by rw [map_zero]; exact hrep)

end HodgeAtoms
