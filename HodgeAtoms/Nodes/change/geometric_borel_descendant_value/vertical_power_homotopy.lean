module

public import Mathlib.Topology.Homotopy.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.correlator_evaluation_public.schemePowerProjTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.stable_map_virtual_class_target_iso.target_postcomp_eval
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_power_projective_integral
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import TauCeti.AlgebraicTopology.Singular.ModuleChains.Basic
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

public section

open AlgebraicGeometry CategoryTheory Limits AlgebraicTopology.Singular
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate homotopies in a common chart suffice to compare the maps
on homology into an ordinary power, including the empty power. -/
theorem verticalPowerHomotopy (V : SmoothProjectiveComplexVariety) (n : ℕ)
    {X Y : TopCat} (e : ComplexPoint V.over ≃ₜ Y)
    (f g : X ⟶ TopCat.of (ComplexPoint (schemePower V.over n)))
    (h : ∀ i, ContinuousMap.Homotopic
      ((f ≫ Stack.schemePowerProjTop V.over n i) ≫ TopCat.ofHom e.toContinuousMap).hom
      ((g ≫ Stack.schemePowerProjTop V.over n i) ≫ TopCat.ofHom e.toContinuousMap).hom)
    (k : ℕ) : homologyMap ℚ k f = homologyMap ℚ k g := by
  let Z := schemePower V.over n
  let pr := Stack.schemePowerProjTop V.over n
  let a : ComplexPoint Z ≃ (Fin n → ComplexPoint V.over) :=
    { toFun := fun x i => pr i x
      invFun := fun y => schemePowerLift V.over n y
      left_inv := by
        intro x
        apply Over.OverMorphism.ext
        apply WidePullback.hom_ext (fun _ : Fin n => V.over.hom)
        · intro i
          exact congrArg (fun u => Over.Hom.left u)
            (schemePowerLift_proj V.over n (fun j => pr j x) i)
        · exact (Over.w _).trans (Over.w x).symm
      right_inv := by
        intro y
        funext i
        exact schemePowerLift_proj V.over n y i }
  have : IsProjective Z.hom := (schemePower_projective_integral V n).2.2.1
  let b : ComplexPoint Z ≃ₜ (Fin n → ComplexPoint V.over) :=
    Continuous.homeoOfEquivCompactToT2 (f := a) (continuous_pi fun i => (pr i).hom.continuous)
  have hi (i : Fin n) : ContinuousMap.Homotopic (f ≫ pr i).hom (g ≫ pr i).hom := by
    have hi := (ContinuousMap.Homotopic.refl e.symm.toContinuousMap).comp (h i)
    exact ⟨hi.some.cast (by apply ContinuousMap.ext; intro x; exact e.symm_apply_apply (pr i (f x)))
      (by apply ContinuousMap.ext; intro x; exact e.symm_apply_apply (pr i (g x)))⟩
  have ht := (ContinuousMap.Homotopic.refl b.symm.toContinuousMap).comp
    (ContinuousMap.Homotopic.pi (Y := fun _ : Fin n => ComplexPoint V.over) hi)
  have hh : ContinuousMap.Homotopic f.hom g.hom :=
    ⟨ht.some.cast (by apply ContinuousMap.ext; intro x; exact b.symm_apply_apply (f x))
      (by apply ContinuousMap.ext; intro x; exact b.symm_apply_apply (g x))⟩
  change ContinuousMap.singularHomologyMap ℚ k f.hom = ContinuousMap.singularHomologyMap ℚ k g.hom
  rw [ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map,
    ContinuousMap.singularHomologyMap_eq_homologyMap_toSSet_map,
    hh.homologyMap_eq (ModuleCat.of ℚ ℚ) k]

end HodgeAtoms
