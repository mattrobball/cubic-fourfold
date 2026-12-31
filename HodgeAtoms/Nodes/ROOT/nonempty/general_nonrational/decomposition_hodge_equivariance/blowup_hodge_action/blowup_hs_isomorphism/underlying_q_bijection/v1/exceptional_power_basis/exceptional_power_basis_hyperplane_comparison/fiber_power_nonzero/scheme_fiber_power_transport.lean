module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.Topology.Category.TopCat.Fiber
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.exceptional_class_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.fiber_power_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.underlying_q_bijection.v1.exceptional_power_basis.local_trivialization_power_basis.leray_hirsch_data.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.graded_cohomology_ring_public.singularCohomologyGSemiring

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology AlgebraicTopology.Singular

namespace HodgeAtoms

/-- An isomorphism of smooth complex schemes over a base that identifies two line bundles carries
nonvanishing of a power of the rational first Chern class on a fiber to nonvanishing on the
corresponding fiber. -/
@[blueprint "exceptional_power_basis_hyperplane_comparison.fiber_power_nonzero.scheme_fiber_power_transport"]
theorem firstChernClass_fiber_cupPower_ne_zero_of_iso
    (YD YP YZ : Over (Spec (CommRingCat.of ℂ))) (πD : YD ⟶ YZ) (πP : YP ⟶ YZ)
    (e : YD ≅ YP) (he : e.hom ≫ πP = πD) (d d' : ℕ)
    [SmoothOfRelativeDimension d YD.hom] [SmoothOfRelativeDimension d' YP.hom]
    [T2Space (ComplexPoint YD)] [SecondCountableTopology (ComplexPoint YD)]
    [T2Space (ComplexPoint YP)] [SecondCountableTopology (ComplexPoint YP)]
    (L : TauCeti.AlgebraicGeometry.InvertibleSheaf YP.left)
    (M : TauCeti.AlgebraicGeometry.InvertibleSheaf YD.left)
    (hline : Nonempty
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback e.hom.left).obj L).obj ≅ M.obj))
    (z : ComplexPoint YZ) (r : ℕ) (l : Fin (r - 1))
    (hpow :
      let TP : TopCat.{0} := TopCat.of (ComplexPoint YP)
      let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
      let πPTop : TP ⟶ TZ := TopCat.ofHom (Point.continuousMap πP)
      let F' : TopCat.{0} := πPTop.fiber z
      let H : ℕ → Type := fun k ↦
        F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
        (cohomologyMap ℚ 2 (πPTop.fiberι z)
          (integralToRationalCohomology TP 2 (algebraicLineBundleFirstChernClass YP d' L))))) ^
        (l.val + 1) ≠ 0) :
    let TD : TopCat.{0} := TopCat.of (ComplexPoint YD)
    let TZ : TopCat.{0} := TopCat.of (ComplexPoint YZ)
    let πDTop : TD ⟶ TZ := TopCat.ofHom (Point.continuousMap πD)
    let p : Cohomology ℚ TD 2 :=
      integralToRationalCohomology TD 2 (algebraicLineBundleFirstChernClass YD d M)
    cohomologyMap ℚ (2 * (l.val + 1)) (πDTop.fiberι z)
      (localTrivRationalCohomologyPowers TD p l.val) ≠ 0 := by
  intro TD TZ πDTop p
  let TP : TopCat.{0} := TopCat.of (ComplexPoint YP)
  have hmap : ∀ {A B C : Over (Spec (CommRingCat.of ℂ))} (f : A ⟶ B) (g : B ⟶ C),
      TopCat.ofHom (Point.continuousMap f) ≫ TopCat.ofHom (Point.continuousMap g) =
        TopCat.ofHom (Point.continuousMap (f ≫ g)) := by
    intro A B C f g
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact (Point.map_comp_apply f g x).symm
  have hid : ∀ A : Over (Spec (CommRingCat.of ℂ)),
      TopCat.ofHom (Point.continuousMap (𝟙 A)) = 𝟙 (TopCat.of (ComplexPoint A)) := by
    intro A
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Point.map_id x
  let E : TD ≅ TP := {
    hom := TopCat.ofHom (Point.continuousMap e.hom)
    inv := TopCat.ofHom (Point.continuousMap e.inv)
    hom_inv_id := by rw [hmap, e.hom_inv_id, hid]
    inv_hom_id := by rw [hmap, e.inv_hom_id, hid] }
  let πPTop : TP ⟶ TZ := TopCat.ofHom (Point.continuousMap πP)
  have hE : E.hom ≫ πPTop = πDTop := by
    change TopCat.ofHom (Point.continuousMap e.hom) ≫ TopCat.ofHom (Point.continuousMap πP) = _
    rw [hmap, he]
  have hp : p = cohomologyMap ℚ 2 E.hom (integralToRationalCohomology TP 2
      (algebraicLineBundleFirstChernClass YP d' L)) :=
    integralToRational_firstChernClass_of_iso_pullback YD YP d d' e.hom L M hline
  have hιP : πPTop.fiberι z =
      TopCat.ofHom (ContinuousMap.subtypeVal {x : TP | πPTop.hom x = z}) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact TopCat.Hom.fiberι_apply πPTop z x
  have hιD : πDTop.fiberι z =
      TopCat.ofHom (ContinuousMap.subtypeVal {x : TD | πDTop.hom x = z}) := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact TopCat.Hom.fiberι_apply πDTop z x
  have hpow' :
      let F' : TopCat.{0} := TopCat.of {x : TP | πPTop.hom x = z}
      let H : ℕ → Type := fun k ↦
        F'.singularCohomology (ModuleCat.of ℚ ℚ) ℚ (ModuleCat.of ℚ ℚ) k
      (DirectSum.of H 2 ((cochainModelComparison ℚ F' 2).hom
        (cohomologyMap ℚ 2
          (TopCat.ofHom (ContinuousMap.subtypeVal {x : TP | πPTop.hom x = z}))
          (integralToRationalCohomology TP 2 (algebraicLineBundleFirstChernClass YP d' L))))) ^
        (l.val + 1) ≠ 0 := by
    dsimp only
    rw [← hιP]
    exact hpow
  rw [hιD, localTrivRationalCohomologyPowers_apply]
  exact cohomologyMap_fiber_cupPower_ne_zero_of_iso E πDTop πPTop hE p _ hp z r l hpow'

end HodgeAtoms
