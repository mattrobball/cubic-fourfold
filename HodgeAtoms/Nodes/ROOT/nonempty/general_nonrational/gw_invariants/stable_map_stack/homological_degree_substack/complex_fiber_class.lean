module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.stable_map_homology_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data_public.complexFiberFamilyOf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_family_reparam
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class_reparametrization

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

namespace HodgeAtoms

local notation "B" => Spec (CommRingCat.of ℂ)

/-- There exists a unique integral singular 2-homology class of `Y(ℂ)` that equals the
component sum of `complexFiberFamilyOf` for every explicit projective-line parametrization of the
normalized fiber components. -/
theorem complexFiberClass_existsUnique
    (Y S : Over B) (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (s : ComplexPoint S) :
    ∃! β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y)),
      ∀ p : ComplexFiberParametrization Y n ξ s,
        β = stableMapHomologyClass Y (complexFiberComponents Y n ξ s)
          (fun v => Point.continuousMap (complexFiberFamilyOf Y n ξ s p v)) := by
  obtain ⟨p₀⟩ := complexFiberParametrization_nonempty Y n ξ s
  refine ⟨stableMapHomologyClass Y (complexFiberComponents Y n ξ s)
    (fun v => Point.continuousMap (complexFiberFamilyOf Y n ξ s p₀ v)), ?_, ?_⟩
  · intro p
    choose a ha using fun v => complexFiberFamilyOf_reparam Y n ξ s p₀ p v
    exact stableMapHomologyClass_reparametrization Y _ _ (Equiv.refl _) a ha
  · intro β hβ
    exact hβ p₀

/-- The integral singular homology class of the fiber of a genus-zero marked map at a complex
point. Defined as the unique class (`complexFiberClass_existsUnique`) equal to the component sum
of `complexFiberFamilyOf` for every explicit projective-line parametrization of the normalized
fiber components, avoiding any choice of a non-unique parametrization. This definition provides
the construction; the properties of isomorphism invariance, base-change compatibility, and
vanishing on contracted components are delegated to the theorems in this node and its children. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.homological_degree_substack.complex_fiber_class"]
noncomputable def complexFiberClass
    (Y S : Over B) (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (s : ComplexPoint S) :
    AlgebraicTopology.Singular.IntegralSingularHomology 2 (TopCat.of (ComplexPoint Y)) :=
  (complexFiberClass_existsUnique Y S n ξ s).choose

/-- Unfolding equation for `complexFiberClass`: it is the unique witness chosen from
`complexFiberClass_existsUnique`. -/
theorem complexFiberClass_def
    (Y S : Over B) (n : ℕ) (ξ : Stack.MarkedMapObject Y.hom S.hom n)
    (s : ComplexPoint S) :
    complexFiberClass Y S n ξ s = (complexFiberClass_existsUnique Y S n ξ s).choose := by
  rfl

end HodgeAtoms
