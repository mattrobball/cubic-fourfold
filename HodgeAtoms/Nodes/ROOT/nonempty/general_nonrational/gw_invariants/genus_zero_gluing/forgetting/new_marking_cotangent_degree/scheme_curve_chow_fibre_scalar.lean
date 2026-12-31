module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».proper_degree_of_zero_cycles_public.properDegreeOfZeroCycles
public import HodgeAtoms.Nodes.«def».first_chern_cap_operator_public.chernCap
public import TauCeti.AlgebraicGeometry.LineBundle.Degree
public import HodgeAtoms.Nodes.«def».chow.flat_pullback
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import HodgeAtoms.Nodes.«def».chow.proper_pushforward_public.map
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.«def».first_chern_cap_operator.comm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.tangent_first_chern_classChild2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.flat_chern_cap
import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.family_degrees_const.hyperplane_degree_const
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.cycle_fiber_integral.nodal_curve_family_fiber_integral.fiber_point_reduction.point_dual_reduction.proper_pushforward_chern
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.integral_top_chow_multiple
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.positive_top_cap_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.new_marking_cotangent_degree.fibre_cap_degree_zero_cycles

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open HodgeAtoms.Chow

namespace HodgeAtoms.Stack

open CategoryTheory.Limits

/-- Pushforward of the first Chern cap of a constant-fibre-degree line on a
prestable curve over a smooth projective integral base. -/
@[blueprint "HodgeAtoms.Stack.schemeCurveChowFibreScalar"]
theorem schemeCurveChowFibreScalar (T : Over (Spec (.of ℂ)))
    (d : ℕ) [AlgebraicGeometry.IsIntegral T.left] [SmoothOfRelativeDimension d T.hom]
    [IsProjective T.hom] [IsLocallyNoetherian T.left] {X : Scheme.{0}}
    [IsLocallyNoetherian X] (π : X ⟶ T.left) [PrestableFamily π]
    [PureRelativeDimension 1 π] (N : InvertibleSheaf X) (m : ℤ)
    (hdeg : ∀ (t : Spec (.of ℂ) ⟶ T.left), t ≫ T.hom = 𝟙 _ →
      let : (pullback π t).Over (Spec (.of ℂ)) := ⟨pullback.snd π t⟩
      InvertibleSheaf.eulerDegree ℂ ((InvertibleSheaf.pullback (pullback.fst π t)).obj N) = m) :
    letI : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
    letI : X.Over (Spec (.of ℂ)) := ⟨π ≫ T.hom⟩
    letI : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
    letI : IsProper (X ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (π ≫ T.hom))
    letI : π.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
    let t := cycleClass (closedSubschemeCycle (𝟙 T.left) (d : ℤ))
    ChowGroup.map ℂ π (ChowGroup.chernCap ℂ N.obj (n := d)
      (ChowGroup.flatPullback ℂ π 1 t)) = m • t := by
  classical
  let : T.left.Over (Spec (.of ℂ)) := ⟨T.hom⟩
  let : X.Over (Spec (.of ℂ)) := ⟨π ≫ T.hom⟩
  let : IsProper (T.left ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper T.hom)
  let : IsProper (X ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper (π ≫ T.hom))
  let : π.IsOver (Spec (.of ℂ)) := ⟨rfl⟩
  have : CompactSpace T.left := (quasiCompact_iff_compactSpace T.hom).mp inferInstance
  have : CompactSpace X := (quasiCompact_iff_compactSpace (X ↘ Spec (.of ℂ))).mp inferInstance
  let F (k : ℤ) (a : ChowGroup T.left k) : ChowGroup T.left k :=
    ChowGroup.map ℂ π (ChowGroup.chernCap ℂ N.obj (n := k) (ChowGroup.flatPullback ℂ π 1 a))
  let t := cycleClass (closedSubschemeCycle (𝟙 T.left) (d : ℤ))
  change F d t = m • t
  have hd := HodgeAtoms.topologicalKrullDim_eq_of_smoothOfRelativeDimension T d
  obtain ⟨r, hr⟩ := integralTopChowMultiple T.left d hd (F d t)
  change F d t = r • t at hr
  obtain ⟨L, hp⟩ := existsPositiveTopCapDegree T d
  have castStep {a b : ℤ} (e : a = b) (x : ChowGroup T.left a) (hx : F a x = r • x) :
      F b (Eq.mp (congrArg (ChowGroup T.left) e) x) =
        r • Eq.mp (congrArg (ChowGroup T.left) e) x := by
    subst b
    exact hx
  have step (k : ℤ) (x : ChowGroup T.left (k + 1)) (hx : F (k + 1) x = r • x) :
      F k (ChowGroup.chernCap ℂ L.obj (n := k) x) = r • ChowGroup.chernCap ℂ L.obj (n := k) x := by
    rw [← map_zsmul, ← hx]
    dsimp only [F]
    have hf := flatPullback_chernCap (k := ℂ) π 1 L.obj k rfl x
    simp only [Int.natCast_one, eq_mp_eq_cast, cast_eq] at hf
    rw [← hf, properPushforward_chernCap, ChowGroup.chernCap_comm]
  have powers (j : ℕ) (x : ChowGroup T.left (0 + (j : ℤ))) (hx : F _ x = r • x) :
      F 0 (ChernOperators.chernCapPow ℂ L.obj j 0 x) =
        r • ChernOperators.chernCapPow ℂ L.obj j 0 x := by
    induction j with
    | zero =>
      rw [ChernOperators.chernCapPow_zero_apply]
      exact castStep (show (0 : ℤ) + ((0 : ℕ) : ℤ) = 0 by simp) x hx
    | succ j ih =>
      rw [ChernOperators.chernCapPow_succ_apply]
      apply ih
      apply step
      exact castStep (show (0 : ℤ) + ((j + 1 : ℕ) : ℤ) = 0 + (j : ℤ) + 1 by omega) x hx
  let v := ChernOperators.chernCapPow ℂ L.obj d 0
    (Eq.mp (congrArg (ChowGroup T.left) (zero_add (d : ℤ)).symm) t)
  have hv : F 0 v = r • v := powers d _ (castStep (zero_add (d : ℤ)).symm t hr)
  have h := congrArg (properDegreeOfZeroCycles ℂ T.left).1 hv
  dsimp only [F] at h
  rw [properDegreeOfZeroCycles_map, fibreCapDegreeOnZeroCycles T π N m hdeg v,
    map_zsmul, zsmul_eq_mul] at h
  have em : m = r := mul_right_cancel₀ (ne_of_gt hp) h
  rw [em, hr]

end HodgeAtoms.Stack
