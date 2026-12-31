module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.standard_borel_stage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.point_variety
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_dressed_series_bulk_derivative.geometricBorelStage_forgetTarget.unpack_target
public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.borel_associated_stage_variety
public import HodgeAtoms.Nodes.change.borel_approximation_perm.homotopic_id
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.numerical_inclusion_pushforward
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.associated_bundle_basic
import HodgeAtoms.Nodes.def.chow.good_pair_quotient_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.initial_euler_eigenvalues.cup_at_zero.degree_zero_primary_correlators.fiber_zero
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api

public noncomputable section


open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open scoped MonObj TensorProduct Manifold ContDiff BigOperators Classical

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Coordinates of the standard base exist, compatibly with the quotient points. -/
@[blueprint "HodgeAtoms.standardBorelBase_nonempty"]
theorem standardBorelBase_nonempty (s : ℕ) :
    ∃ b : StandardBorelBase s, ∀ u : ComplexPoint (standardBorelPair s).torsorObject.E,
      b.points (Point.map (standardBorelPair s).torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (b.coordinates u) PUnit.unit := by
  classical
  let := pointVarietyModObj
  let := pointVarietyAction
  have : ContinuousSMul ℂˣ (ComplexPoint pointVariety.over) := ⟨continuous_snd⟩
  have : Subsingleton (ComplexPoint pointVariety.over) :=
    have := SmoothOfRelativeDimension.of_isIntegral pointVariety.over.hom
    ComplexPoint.subsingletonComplexPointOfDimensionEqZero pointVariety.over _ pointVariety_dim
  have hP : IsRankOneTorusAction pointVariety := fun _ _ => Subsingleton.elim _ _
  obtain ⟨stages, mark, -⟩ := exists_compatible_geometricBorelStages pointVariety hP 1 0
    (fun _ => 0) (fun _ => 0)
  have hm : 0 ∈ representedStableMapHomologyClasses pointVariety.over 0 := by
    apply (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite pointVariety 0)).mp
    rw [fiber_zero]
    exact Finset.mem_singleton_self _
  let c : representedStableMapNumericalFiber pointVariety 0 :=
    ⟨(0, 0), (mem_representedStableMapNumericalFiber pointVariety 0 (0, 0)).mpr ⟨hm, rfl⟩⟩
  obtain ⟨Yb, eB, eY, coords, labels, cover, eStage, hcoords, hchart, hass, -, -⟩ :=
    geometricBorelStage_unpack_target pointVariety 1 0 s
      ((stages s).reindex (fun _ : PUnit.{1} => c)) (mark s c)
  exact ⟨StandardBorelBase.mk eB coords labels hcoords, fun u => (((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 u).1⟩

/-- The algebraic finite model of the homotopy quotient exists over given coordinates whose
base points are compatible with the coordinates. -/
@[blueprint "HodgeAtoms.StandardBorelStage.nonempty"]
theorem StandardBorelStage.nonempty {s : ℕ} (b : StandardBorelBase s)
    (hb : ∀ u : ComplexPoint (standardBorelPair s).torsorObject.E,
      b.points (Point.map (standardBorelPair s).torsorObject.π u) =
        TauCeti.BalancedProduct.mk ℂˣ (b.coordinates u) PUnit.unit)
    (W : SmoothProjectiveComplexVariety)
    [ModObj (T₁).X W.over] [MulAction ℂˣ (ComplexPoint W.over)]
    [ContinuousSMul ℂˣ (ComplexPoint W.over)]
    (action : IsRankOneTorusAction W) : Nonempty (StandardBorelStage b W) := by
  classical
  obtain ⟨stages, mark, -⟩ := exists_compatible_geometricBorelStages W action 1 0
    (fun _ => 0) (fun _ => 0)
  have hm : 0 ∈ representedStableMapHomologyClasses W.over 0 := by
    apply (Set.Finite.mem_toFinset (representedStableMapHomologyClasses_finite W 0)).mp
    rw [fiber_zero]
    exact Finset.mem_singleton_self _
  let c : representedStableMapNumericalFiber W 0 :=
    ⟨(0, 0), (mem_representedStableMapNumericalFiber W 0 (0, 0)).mpr ⟨hm, rfl⟩⟩
  obtain ⟨Yb, eB, eY, coords, labels, cover, eStage, hcoords, hchart, hass, -, -⟩ :=
    geometricBorelStage_unpack_target W 1 0 s
      ((stages s).reindex (fun _ : PUnit.{1} => c)) (mark s c)
  -- The permutation relating the given coordinates to the unpacked ones.
  have hd : (standardBorelPair s).dimension = s + 1 :=
    mkStandardStablePair_rankOne_dimension 1 0 s (by omega)
  let eL : Fin (s + 1) ≃ ULift.{0} (Fin (standardBorelPair s).dimension) :=
    { toFun := fun j => labels.symm (⟨0⟩, ⟨j⟩)
      invFun := fun k => (labels k).2.down
      left_inv := fun j => by simp
      right_inv := fun k => by
        apply labels.injective
        apply Prod.ext
        · apply Subsingleton.elim
        · simp }
  let eB' : Fin (s + 1) ≃ ULift.{0} (Fin (standardBorelPair s).dimension) :=
    { toFun := fun j => b.labels.symm (⟨0⟩, ⟨j⟩)
      invFun := fun k => (b.labels k).2.down
      left_inv := fun j => by simp
      right_inv := fun k => by
        apply b.labels.injective
        apply Prod.ext
        · apply Subsingleton.elim
        · simp }
  let σ : Equiv.Perm (Fin (s + 1)) := eB'.trans eL.symm
  have hσ : ∀ (u : ComplexPoint (standardBorelPair s).torsorObject.E) (j : Fin (s + 1)),
      (b.coordinates u).val j = (coords u).val (σ j) := by
    intro u j
    rw [b.coordinates_val, hcoords]
    have hidx : b.labels.symm (⟨0⟩, ⟨j⟩) = labels.symm (⟨0⟩, ⟨σ j⟩) := by
      apply labels.injective
      rw [Equiv.apply_symm_apply]
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [hidx]
  let permHomeo : borelApproximation (ComplexPoint W.over) s ≃ₜ
      borelApproximation (ComplexPoint W.over) s :=
    { toFun := borelApproximationPerm (ComplexPoint W.over) s σ
      invFun := borelApproximationPerm (ComplexPoint W.over) s σ.symm
      left_inv := fun z => by
        show borelApproximationPerm (ComplexPoint W.over) s σ.symm
          (borelApproximationPerm (ComplexPoint W.over) s σ z) = z
        induction z using TauCeti.BalancedProduct.ind with
        | h v x =>
          rw [borelApproximationPerm_mk, borelApproximationPerm_mk]
          congr 1
          exact Subtype.ext (funext fun j => by simp)
      right_inv := fun z => by
        show borelApproximationPerm (ComplexPoint W.over) s σ
          (borelApproximationPerm (ComplexPoint W.over) s σ.symm z) = z
        induction z using TauCeti.BalancedProduct.ind with
        | h v x =>
          rw [borelApproximationPerm_mk, borelApproximationPerm_mk]
          congr 1
          exact Subtype.ext (funext fun j => by simp)
      continuous_toFun := (borelApproximationPerm (ComplexPoint W.over) s σ).hom.continuous
      continuous_invFun := (borelApproximationPerm (ComplexPoint W.over) s σ.symm).hom.continuous }
  let eY' := eY.trans permHomeo
  have hchart' : BorelAssociatedBundleChart s (standardBorelPair s).torsorObject.E W.over
      (standardBorelPair s).quotient Yb (standardBorelPair s).torsorObject.π cover
      b.coordinates b.points eY' := by
    refine (borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mpr <| And.intro ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).1 fun u => And.intro (hb u) fun x => ?_
    show permHomeo (eY (Point.map cover (lift u x))) = _
    rw [(((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hchart).2 u).2 x]
    show borelApproximationPerm (ComplexPoint W.over) s σ
        (TauCeti.BalancedProduct.mk ℂˣ (coords u) x) = _
    rw [borelApproximationPerm_mk]
    congr 1
    exact Subtype.ext (funext fun j => (hσ u j).symm)
  have hc : (0 : ℤ) - 1 < ((s + 1 : ℕ) : ℤ) := by omega
  have hi : IsIntegral Yb.left :=
    torusBorelAssociatedBundle_isIntegral W hc (mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) hc)
      rfl Yb cover hass
  have hp : IsProjective ((Over.map (standardBorelPair s).quotient.hom).obj Yb).hom :=
    (torusBorelAssociatedBundle_properties W hc
      (mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) hc) rfl Yb cover hass).2.2.2.2.2.2
  have hsmY : SmoothOfRelativeDimension (TopologicalSpace.dim W.over.left) Yb.hom := by
    have := SmoothOfRelativeDimension.of_isIntegral W.over.hom
    exact associatedBundle_smooth_dimension hass _
  have hb2 : SmoothOfRelativeDimension s (standardBorelPair s).quotient.hom := by
    have h := pair_quotient_smoothOfRelativeDimension 1 (k := ℂ)
      (mkStandardStablePair (k := ℂ) (r := 1) 1 0 (s + 1) (by omega))
    rw [mkStandardStablePair_rankOne_dimension 1 0 s (by omega), Nat.add_sub_cancel] at h
    exact h
  exact ⟨StandardBorelStage.mk Yb eY' cover hchart' hass hi hp
    (smoothOfRelativeDimension_comp (TopologicalSpace.dim W.over.left) s Yb.hom
      (standardBorelPair s).quotient.hom)⟩

end HodgeAtoms
