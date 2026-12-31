module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.mixedKroneckerPairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class_public.projectiveCycleClass
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.point_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting_private.helpers_0
import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles
import HodgeAtoms.Nodes.«def».chow.cycle_eq_sum_single
import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map.api
import TauCeti.AlgebraicGeometry.Chow.PointCycle
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Other.AlgebraicGeometry.Cycle.SmoothPair.PointCoclassSection

public section

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular
open TauCeti.AlgebraicGeometry.Chow
open scoped TensorProduct

namespace HodgeAtoms

/-- Degree-zero trace: evaluating the degree-zero unit cohomology class on the
rational cycle class of a zero-cycle equals its rational degree, viewed in `ℂ`.
Stated for any integral complex projective variety: the projective five-space
case is a special case. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.zero_cycle_degree_trace"]
theorem zero_cycle_degree_trace
    (X : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsIntegral X.left] [IsLocallyNoetherian X.left]
    [IsProjective X.hom] [LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ))]
    [IsProper (X.left ↘ Spec (CommRingCat.of ℂ))] :
    let T : TopCat := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    ∀ z : ℚ ⊗[ℤ] TauCeti.AlgebraicGeometry.Chow.ChowGroup X.left 0,
      (HodgeAtoms.mixedKroneckerPairing ℂ T 0 (T.singularCohomologyZeroOne (k := ℂ)))
        (HodgeAtoms.projectiveCycleClass X 0 z) =
        algebraMap ℚ ℂ ((HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.left).2 z) := by
  classical
  intro T
  let U := T.singularCohomologyZeroOne (k := ℂ)
  have hX : IsLocallyNoetherian X.left := inferInstance
  have hCompact : CompactSpace X.left :=
    (quasiCompact_iff_compactSpace (X.left ↘ Spec (CommRingCat.of ℂ))).mp inferInstance
  -- The one point of `Spec ℂ`, as a zero-cycle.
  let P : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (CommRingCat.of ℂ)))
  let _ : IsProjective P.hom := complexSpecIdentity_isProjective
  let _ : AlgebraicGeometry.IsIntegral P.left :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of ℂ)))
  let _ : IsLocallyNoetherian P.left :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of ℂ)))
  let _ : LocallyOfFiniteType (P.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of ℂ))))
  let _ : Unique P.left := by
    change Unique (Spec (CommRingCat.of ℂ))
    infer_instance
  have hpt : IsClosed ({default} : Set P.left) := by simp
  let α : cyclesOfDimension P.left 0 :=
    ⟨Function.locallyFinsuppWithin.single default (1 : ℤ),
      single_mem_cyclesOfDimension_zero hpt 1⟩
  have hα : cycleClass α = (ChowGroup.equivIntOfUnique P.left).symm 1 := by
    apply (ChowGroup.equivIntOfUnique P.left).injective
    rw [ChowGroup.equivIntOfUnique_cycleClass, AddEquiv.apply_symm_apply]
    simp [α]
  have hBase : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
      ((TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ))
      (projectiveCycleClass P 0
        ((1 : ℚ) ⊗ₜ[ℤ] (ChowGroup.equivIntOfUnique P.left).symm 1)) = 1 := by
    have hspec := projectiveCycleClass_specComplex
    exact hspec.2.1
  have hUnitP : mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
      ((TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ))
      (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α)) = 1 := by
    exact (congrArg (fun b : ChowGroup P.left 0 =>
      mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0
        ((TopCat.of (ComplexPoint P)).singularCohomologyZeroOne (k := ℂ))
        (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] b))) hα).trans hBase
  -- A closed point has trace one.
  have hPoint : ∀ (x : X.left) (hx : IsClosed ({x} : Set X.left)),
      mixedKroneckerPairing ℂ T 0 U (projectiveCycleClass X 0 ((1 : ℚ) ⊗ₜ[ℤ]
        cycleClass ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          single_mem_cyclesOfDimension_zero hx 1⟩)) = 1 := by
    intro x hx
    let z : P ⟶ X := Over.homMk (pointOfClosedPoint X.hom x hx)
      (pointOfClosedPoint_comp X.hom x hx)
    have hzcl : IsClosedImmersion z.left :=
      ComplexPoint.complexPoint_isClosedImmersion X z
    have hzx : z.left default = x := pointOfClosedPoint_apply X.hom x hx _
    have hmap : HodgeAtoms.Chow.ChowGroup.map ℂ z.left (cycleClass α) =
        cycleClass ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          single_mem_cyclesOfDimension_zero hx 1⟩ := by
      rw [HodgeAtoms.Chow.ChowGroup.map_cycleClass]
      refine congrArg cycleClass (Subtype.ext ?_)
      refine (cyclesMap_single ℂ z.left _).trans ?_
      rw [hzx, Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks, Nat.cast_one, mul_one]
    have hpush := projectiveCycleClass_proper_pushforward P X z 0
      ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α)
    have hmap' : TensorProduct.map LinearMap.id
        (HodgeAtoms.Chow.ChowGroup.map ℂ z.left).toIntLinearMap
          ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α) = (1 : ℚ) ⊗ₜ[ℤ]
        cycleClass ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          single_mem_cyclesOfDimension_zero hx 1⟩ := by
      rw [TensorProduct.map_tmul]
      exact congrArg ((1 : ℚ) ⊗ₜ[ℤ] ·) hmap
    have hnat := mixedKroneckerPairing_naturality ℂ (complexAnalytification.map z) 0 U
      (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α))
    rw [← hmap']
    refine (congrArg (mixedKroneckerPairing ℂ T 0 U) hpush).trans (hnat.symm.trans ?_)
    exact (congrArg (fun u => mixedKroneckerPairing ℂ (TopCat.of (ComplexPoint P)) 0 u
      (projectiveCycleClass P 0 ((1 : ℚ) ⊗ₜ[ℤ] cycleClass α)))
        (TauCeti.singularCohomologyMap_singularCohomologyZeroOne
          (complexAnalytification.map z))).trans hUnitP
  have hDegree : ∀ (x : X.left) (hx : IsClosed ({x} : Set X.left)),
      (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.left).1
        (cycleClass ⟨Function.locallyFinsuppWithin.single x (1 : ℤ),
          single_mem_cyclesOfDimension_zero hx 1⟩) = 1 := by
    intro x hx
    rw [HodgeAtoms.Chow.properDegreeOfZeroCycles_cycleClass, cyclesDegree_single]
    have h := TauCeti.AlgebraicGeometry.residueDegree_eq_one_of_section
      (pointOfClosedPoint_comp X.hom x hx) default
    rw [pointOfClosedPoint_apply] at h
    rw [show (X.left ↘ Spec (CommRingCat.of ℂ)).residueDegree x = 1 from h]
    simp
  -- Points of dimension zero are closed.
  have hClosed : ∀ x ∈ pointsOfDimension X.left 0, IsClosed ({x} : Set X.left) := by
    intro x hx
    obtain ⟨n, hn, hn0⟩ := mem_pointsOfDimension.mp hx
    have hmin : IsMin x := Order.height_eq_zero.mp (by
      rw [hn]; exact_mod_cast hn0)
    refine closure_subset_iff_isClosed.mp fun y hy => ?_
    have hxy : x ⤳ y := specializes_iff_mem_closure.mpr hy
    have hyx : y ⤳ x := hmin (show y ≤ x from hxy)
    exact (hyx.antisymm hxy).eq
  -- Both sides are additive, so integral zero-cycles reduce to closed points.
  let L : ChowGroup X.left 0 →+ ℂ :=
    ((mixedKroneckerPairing ℂ T 0 U).toAddMonoidHom.comp
      (projectiveCycleClass X 0).toAddMonoidHom).comp
        (TensorProduct.mk ℤ ℚ (ChowGroup X.left 0) 1).toAddMonoidHom
  let D : ChowGroup X.left 0 →+ ℂ :=
    (Int.castAddHom ℂ).comp (HodgeAtoms.Chow.properDegreeOfZeroCycles ℂ X.left).1
  have hLD : ∀ c : ChowGroup X.left 0, L c = D c := by
    intro c
    obtain ⟨γ, rfl⟩ := cycleClass_surjective c
    obtain ⟨s, hs, hγ⟩ := HodgeAtoms.Chow.cyclesOfDimension_eq_sum_single γ
    rw [hγ, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_zsmul, map_zsmul, map_zsmul]
    congr 1
    have hx := hClosed x.1 (hs x.1 x.2)
    refine (hPoint x.1 hx).trans ?_
    exact (congrArg (Int.cast : ℤ → ℂ) (hDegree x.1 hx)).trans Int.cast_one |>.symm
  intro z
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp only [map_add, ha, hb]
  | tmul q c =>
    have hq : q ⊗ₜ[ℤ] c = q • ((1 : ℚ) ⊗ₜ[ℤ] c) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hq, map_smul, map_smul, map_smul, Algebra.smul_def, smul_eq_mul, map_mul]
    congr 1
    refine (hLD c).trans ?_
    simp [D, HodgeAtoms.Chow.properDegreeOfZeroCycles]

end HodgeAtoms
