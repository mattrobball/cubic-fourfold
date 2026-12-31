module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.coordinates
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.correspondence
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_target_public.masterTarget_action_coordinates
public import HodgeAtoms.Nodes.«def».iritani.master_curve_coordinates.api
public import HodgeAtoms.Nodes.change.a1ac94ba142539b683c38138.equivariant_quantum_d_module_public.novikovCurveDegree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass

import HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped MonObj
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)

variable (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)] (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I
    ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)

open AlgebraicTopology.Singular

/-- A multiple relation between projected integral Borel classes gives
the same multiple relation between the cocharacters of their numerical images. -/
theorem masterCocharacterHom_of_projected_multiple :
    letI := masterTargetMulAction g
    letI := masterTarget_continuousSMul g
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    let W := (masterEquivariantTarget X I).over
    let p := borelApproximationMap (ContinuousMap.const (ComplexPoint W) PUnit.unit)
      (fun _ _ => Subsingleton.elim _ _) 2
    ∀ (b b₀ : borelGeneratedCurveSubgroup W) (n : ℕ),
      homologyMap ℤ 2 p b.val = n • homologyMap ℤ 2 p b₀.val →
      masterCocharacterHom X I r hr hcodim g (QuotientAddGroup.mk b) =
        n • masterCocharacterHom X I r hr hcodim g (QuotientAddGroup.mk b₀) := by
  letI := masterTargetMulAction g
  letI := masterTarget_continuousSMul g
  letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  intro W p b b₀ n hn
  obtain ⟨_,_,_,h1,hm,hc,_⟩ := weightOnePairing_proj g b
  let χ := equivariantDivisorPairing PUnit.{1} (fun _ => ℂ)
    (fun u _ => (u : ℂ) • ContinuousLinearMap.id ℂ ℂ) h1 hm hc
  have he (v : borelGeneratedCurveSubgroup W) :
      (masterCocharacterHom X I r hr hcodim g (QuotientAddGroup.mk v) : ℂ) =
        χ (homologyMap ℤ 2 p v.val) := by
    obtain ⟨_,_,_,_,_,_,hv⟩ := weightOnePairing_proj g v
    rw [masterCocharacterHom_cast_eq]
    refine Eq.trans (congrFun (congrArg DFunLike.coe
      (equivariantWeightOnePairing_eq_weightOnePairing g)) (QuotientAddGroup.mk v)) ?_
    exact hv
  apply Int.cast_injective (α := ℂ)
  simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, he, hn, map_nsmul]

end HodgeAtoms
