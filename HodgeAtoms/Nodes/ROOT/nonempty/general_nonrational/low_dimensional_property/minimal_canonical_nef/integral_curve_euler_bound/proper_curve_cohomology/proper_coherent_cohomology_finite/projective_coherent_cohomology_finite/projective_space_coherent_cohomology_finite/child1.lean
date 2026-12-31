module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.induction
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeAtoms.Nodes.def.parameter_space_of_cubics.cubic_hypersurface.relative_proj
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.Topology.Sheaves.Cohomology.Instances
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1.twists

@[expose] public section

-- Finding the sheafification instances behind `IsCoherent` over `Proj` takes longer than the
-- default limit.
set_option synthInstance.maxHeartbeats 200000

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

-- Elaborating `(kernel q).IsCoherent` over `Proj` needs more than the default limit.
set_option maxHeartbeats 1000000 in
/-- Serre's projective-space cohomology argument on the native `Proj` of the graded
polynomial ring. It records the twist calculation (including vanishing above the dimension),
the coherent finite-twist presentation with coherent kernel, and the resulting finiteness for
every coherent module and every cohomological degree. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite.child1"]
theorem projective_space_coherent_cohomology_finite_child1
    (k : Type u) [Field k] (n : ℕ) :
    let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
    let X := Proj A
    let f : X ⟶ Spec (.of k) :=
      Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom
        (algebraMap k (A 0)))
    letI : X.Over (Spec (.of k)) := (show (Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).Over (Spec (.of k)) from ⟨(relativeProjOverComplex (R := k) (A := MvPolynomial (Fin (n + 1)) k) (𝒜 := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)).hom⟩)
    (∀ (m : ℤ) (j : ℕ),
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology (Proj.twistingSheaf A m) j) ∧
        (n < j → Subsingleton (Sheaf.H
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj
            (Proj.twistingSheaf A m)) j))) ∧
      (∀ (G : X.Modules), (SheafOfModules.IsCoherent G) →
        ∃ (r : ℕ) (m : Fin r → ℤ)
          (q : (∐ fun a : Fin r => Proj.twistingSheaf A (m a)) ⟶ G),
          Epi q ∧ (SheafOfModules.IsCoherent (kernel q))) ∧
      (∀ (G : X.Modules), (SheafOfModules.IsCoherent G) → ∀ (j : ℕ),
        FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j)) := by
  intro A X f
  obtain ⟨hTwists, hVanishing⟩ := projective_space_twists_and_cohomological_dimension k n
  have hPresentation := projective_space_coherent_twist_presentation k n
  refine ⟨hTwists, hPresentation, ?_⟩
  exact projective_space_finite_dimensional_from_twists_and_presentations k n
    (fun m j => (hTwists m j).1) hPresentation hVanishing

end HodgeAtoms
