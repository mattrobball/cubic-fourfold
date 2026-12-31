module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.topological_duality.poincare_cup_product_nondegenerate.canonical_cohomology_cap_evaluation_comparison.betti_hc_cochain_iso
public import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.CategoryTheory.Action.Basic
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import TauCeti.AlgebraicTopology.TopologicalSimplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed.fixed_subspace.abstract_complex_fixed_subspace.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.componentwise_betti_hodge_piece.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.tate_twist_same_action.smooth_projective_betti_hodge_structure.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.fixed_le_span.rational_fixed_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.euler_restrictions.hodge_weight_spaces.abstract_fixed_span.span_le_fixed

public section

namespace HodgeAtoms

open CategoryTheory AlgebraicGeometry
open scoped DirectSum TensorProduct

/-- Every rational Hodge class of a smooth projective `Y` over `ℂ` — here a rational
vector whose complexification lies in the diagonal sum `⊕_p H^{p,p}` — is fixed by
every complex point of the Hodge group, every complex linear combination of rational
Hodge classes (i.e. every vector in the complex fixed subspace `Fix`) is fixed by
every complex point, the degree-zero unit class lies in `H^{0,0}` and is fixed, and
the same fixedness holds through any `ℚ`-algebraic homomorphism into the Hodge
group. The rational fixed subspace is the rational diagonal `H ∩ (⊕_p H^{p,p})`. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.rational_hodge_classes_fixed"]
theorem rationalHodgeClassesFixed (X : Over (Spec (CommRingCat.of ℂ)))
    [Smooth X.hom] [IsProjective X.hom] :
    let T := TopCat.of (ComplexPoint X)
    let H : Type := ⨁ k : ℕ, (AlgebraicTopology.Singular.Cohomology ℚ T k : Type)
    let D := TwistInvariance.smoothProjectiveBettiHodgeStructure X
    letI : FiniteDimensional ℚ H :=
      (TwistInvariance.componentwiseBettiHodgeFacts X).1
    let Fix := Offline.hodgeGroupComplexFixedSubspace H D
    let u0 : AlgebraicTopology.Singular.Cohomology ℚ T 0 :=
      (((HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) 0).mapIso
        (bettiHcCochainIso ℚ T).symm).toLinearEquiv.symm
        (TopCat.singularCohomologyZeroOne (k := ℚ) T))
    let u : H :=
      DirectSum.lof ℚ ℕ (fun k => AlgebraicTopology.Singular.Cohomology ℚ T k) 0 u0
    (∀ x : H, (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix ↔
      (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p)) ∧
    (∀ x : H, (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p) →
      ∀ g : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X),
        HodgeAtoms.hodgeGroupComplexPointActionHom H D g ((1 : ℂ) ⊗ₜ[ℚ] x) =
          (1 : ℂ) ⊗ₜ[ℚ] x) ∧
    (∀ x : H, (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix →
      ∀ g : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X),
        HodgeAtoms.hodgeGroupComplexPointActionHom H D g ((1 : ℂ) ⊗ₜ[ℚ] x) =
          (1 : ℂ) ⊗ₜ[ℚ] x) ∧
    (∀ y : ℂ ⊗[ℚ] H, y ∈ Fix →
      ∀ g : ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X),
        HodgeAtoms.hodgeGroupComplexPointActionHom H D g y = y) ∧
    (∀ (M : Type*)
      (ψ : M → ((Spec (CommRingCat.of ℂ)).asOver (Spec (CommRingCat.of ℚ)) ⟶
          ((Grp.forget₂Mon (Over (Spec (CommRingCat.of ℚ)))).obj
            (Subobject.underlying.obj (Offline.hodgeGroup H D).1)).X))
      (m : M) (y : ℂ ⊗[ℚ] H), y ∈ Fix →
      HodgeAtoms.hodgeGroupComplexPointActionHom H D (ψ m) y = y) ∧
    ((1 : ℂ) ⊗ₜ[ℚ] u ∈ D.piece (0, 0)) ∧
    ((1 : ℂ) ⊗ₜ[ℚ] u ∈ Fix) := by
  intro T H D Fix u0 u
  letI : FiniteDimensional ℚ H := (TwistInvariance.componentwiseBettiHodgeFacts X).1
  have hdiagonal (x : H) : (1 : ℂ) ⊗ₜ[ℚ] x ∈ Fix ↔
      (1 : ℂ) ⊗ₜ[ℚ] x ∈ ⨆ p : ℤ, D.piece (p, p) := by
    refine ⟨hodgeGroupRationalFixed_mem_diagonal H D x, ?_⟩
    intro hx
    exact hodgeGroupDiagonalSpan_le_fixedSubspace H D
      (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have hpoint (y : ℂ ⊗[ℚ] H) (hy : y ∈ Fix) :=
    (Offline.mem_hodgeGroupComplexFixedSubspace_iff H D y).1 hy
  have hu : (1 : ℂ) ⊗ₜ[ℚ] u ∈ D.piece (0, 0) := by
    rw [TwistInvariance.smoothProjectiveBettiHodgeStructure_piece X]
    exact TwistInvariance.degreeZero_mem_componentwiseBettiHodgePiece X u0
  exact ⟨hdiagonal,
    fun x hx => hpoint _ ((hdiagonal x).2 hx),
    fun x hx => hpoint _ hx,
    hpoint,
    fun _ ψ m y hy => hpoint y hy (ψ m),
    hu,
    (hdiagonal u).2 ((le_iSup (fun p : ℤ => D.piece (p, p)) 0) hu)⟩

end HodgeAtoms
