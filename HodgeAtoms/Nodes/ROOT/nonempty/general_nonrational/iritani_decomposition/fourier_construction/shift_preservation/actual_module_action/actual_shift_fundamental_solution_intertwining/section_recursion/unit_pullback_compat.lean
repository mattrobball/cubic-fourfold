module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.unit_stage
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.unit_pullback_compat.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pullback_two_step
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.borel_stage_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import TauCeti.AlgebraicTopology.Cohomology.HomotopyInvariance
import TauCeti.Topology.Algebra.Module.ExtendByZero

public noncomputable section

open CategoryTheory
open scoped TensorProduct

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
set_option autoImplicit false

attribute [local instance high] SubMulAction.mulAction

/-- A path in `ℂ^(n+1+(n+1))` from `a` padded by zero to `b` padded by zero: the first block
interpolates linearly from `a` to `b`, and the second block `t(1-t)(a-b)` keeps the
vector nonzero. -/
@[blueprint "HodgeAtoms.torusUnitRoofPath"]
def torusUnitRoofPath (n : ℕ) (t : unitInterval) (a b : Fin (n + 1) → ℂ) :
    Fin (n + 1 + (n + 1)) → ℂ :=
  fun i => if h : i.val < n + 1 then
    ((1 - (t : ℝ) : ℝ) : ℂ) * a ⟨i.val, h⟩ + ((t : ℝ) : ℂ) * b ⟨i.val, h⟩
  else
    (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) *
      (a ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩ -
        b ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩)

theorem torusUnitRoofPath_apply_left (n : ℕ) (t : unitInterval) (a b : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) :
    torusUnitRoofPath n t a b ⟨j.val, by have hj := j.isLt; omega⟩ =
      ((1 - (t : ℝ) : ℝ) : ℂ) * a j + ((t : ℝ) : ℂ) * b j := by
  simp only [torusUnitRoofPath, dif_pos j.isLt]

theorem torusUnitRoofPath_apply_right (n : ℕ) (t : unitInterval) (a b : Fin (n + 1) → ℂ)
    (j : Fin (n + 1)) :
    torusUnitRoofPath n t a b ⟨j.val + (n + 1), by have hj := j.isLt; omega⟩ =
      (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * (a j - b j) := by
  simp only [torusUnitRoofPath, dif_neg (by omega : ¬ (j.val + (n + 1) < n + 1))]
  congr 1
  congr 1
  · congr 1
    apply Fin.ext
    show j.val + (n + 1) - (n + 1) = j.val
    omega
  · congr 1
    apply Fin.ext
    show j.val + (n + 1) - (n + 1) = j.val
    omega

theorem torusUnitRoofPath_ne_zero (n : ℕ) (t : unitInterval) {a b : Fin (n + 1) → ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) : torusUnitRoofPath n t a b ≠ 0 := by
  intro h0
  have hleft : ∀ j : Fin (n + 1),
      ((1 - (t : ℝ) : ℝ) : ℂ) * a j + ((t : ℝ) : ℂ) * b j = 0 := fun j => by
    have hj := congrFun h0 ⟨j.val, by have hjj := j.isLt; omega⟩
    rwa [torusUnitRoofPath_apply_left] at hj
  have hright : ∀ j : Fin (n + 1),
      (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) * (a j - b j) = 0 := fun j => by
    have hj := congrFun h0 ⟨j.val + (n + 1), by have hjj := j.isLt; omega⟩
    rwa [torusUnitRoofPath_apply_right] at hj
  by_cases ht0 : (t : ℝ) = 0
  · apply ha
    funext j
    have hj := hleft j
    rw [ht0] at hj
    simpa using hj
  by_cases ht1 : (t : ℝ) = 1
  · apply hb
    funext j
    have hj := hleft j
    rw [ht1] at hj
    simpa using hj
  · have hcoeff : (((t : ℝ) * (1 - (t : ℝ)) : ℝ) : ℂ) ≠ 0 := by
      rw [Ne, Complex.ofReal_eq_zero]
      exact mul_ne_zero ht0 (sub_ne_zero.mpr (Ne.symm ht1))
    have hab : a = b := by
      funext j
      have hj := hright j
      rw [mul_eq_zero] at hj
      rcases hj with h | h
      · exact absurd h hcoeff
      · exact eq_of_sub_eq_zero h
    apply ha
    funext j
    have hj := hleft j
    rw [hab] at hj
    have hcc : ((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ) = 1 := by
      push_cast
      ring
    have hj' : (((1 - (t : ℝ) : ℝ) : ℂ) + ((t : ℝ) : ℂ)) * b j = 0 := by
      rw [add_mul]
      exact hj
    rw [hcc, one_mul] at hj'
    rw [hab]
    simpa using hj'

theorem torusUnitRoofPath_smul (n : ℕ) (t : unitInterval) (s : ℂˣ) (a b : Fin (n + 1) → ℂ) :
    torusUnitRoofPath n t ((s : ℂ) • a) ((s : ℂ) • b) =
      (s : ℂ) • torusUnitRoofPath n t a b := by
  funext i
  by_cases h : i.val < n + 1
  · simp only [torusUnitRoofPath, dif_pos h, Pi.smul_apply, smul_eq_mul]
    ring
  · simp only [torusUnitRoofPath, dif_neg h, Pi.smul_apply, smul_eq_mul]
    ring

theorem torusUnitRoofPath_zero_left (n : ℕ) (a b : Fin (n + 1) → ℂ) :
    torusUnitRoofPath n 0 a b =
      Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (by omega)) a := by
  funext i
  by_cases h : i.val < n + 1
  · have hex : ∃ j : Fin (n + 1), Fin.castLE (by omega : n + 1 ≤ n + 1 + (n + 1)) j = i :=
      ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    have hchoose : Classical.choose hex = ⟨i.val, h⟩ :=
      Fin.castLE_injective _ (Classical.choose_spec hex)
    simp only [torusUnitRoofPath, dif_pos h]
    simp [Function.ExtendByZero.continuousLinearMap_apply, Function.extend_def,
      dite_eq_left hex, hchoose]
  · have hnex : ¬ ∃ j : Fin (n + 1), Fin.castLE (by omega : n + 1 ≤ n + 1 + (n + 1)) j = i := by
      rintro ⟨j, hj⟩
      apply h
      have hval := congrArg Fin.val hj
      simp only [Fin.val_castLE] at hval
      rw [← hval]
      exact j.isLt
    simp only [torusUnitRoofPath, dif_neg h]
    simp [Function.ExtendByZero.continuousLinearMap_apply,
      Function.extend_apply' _ _ _ hnex]

theorem torusUnitRoofPath_one_left (n : ℕ) (a b : Fin (n + 1) → ℂ) :
    torusUnitRoofPath n 1 a b =
      Function.ExtendByZero.continuousLinearMap ℂ ℂ
        (Fin.castLE (by omega)) b := by
  funext i
  by_cases h : i.val < n + 1
  · have hex : ∃ j : Fin (n + 1), Fin.castLE (by omega : n + 1 ≤ n + 1 + (n + 1)) j = i :=
      ⟨⟨i.val, h⟩, Fin.ext rfl⟩
    have hchoose : Classical.choose hex = ⟨i.val, h⟩ :=
      Fin.castLE_injective _ (Classical.choose_spec hex)
    simp only [torusUnitRoofPath, dif_pos h]
    simp [Function.ExtendByZero.continuousLinearMap_apply, Function.extend_def,
      dite_eq_left hex, hchoose]
  · have hnex : ¬ ∃ j : Fin (n + 1), Fin.castLE (by omega : n + 1 ≤ n + 1 + (n + 1)) j = i := by
      rintro ⟨j, hj⟩
      apply h
      have hval := congrArg Fin.val hj
      simp only [Fin.val_castLE] at hval
      rw [← hval]
      exact j.isLt
    simp only [torusUnitRoofPath, dif_neg h]
    simp [Function.ExtendByZero.continuousLinearMap_apply,
      Function.extend_apply' _ _ _ hnex]

/-- The two maps from the identity roof at stage `n` to the `n`-th finite Borel model of
`Z` (through `Y` via `f`, and directly to `Z`) induce the same pullback in degrees
`k ≤ 2n`. -/
@[blueprint "HodgeAtoms.torusUnitRoof_id_pullback_eq"]
theorem torusUnitRoof_id_pullback_eq {Y Z : Type} [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y) (n k : ℕ) (hk : k ≤ 2 * n)
    (s : ↥((borelApproximation Z n).singularCohomology (ModuleCat.of ℂ ℂ) ℂ
      (ModuleCat.of ℂ ℂ) k)) :
    letI := unitTorusAction Y
    letI := unitTorusAction Z
    (TopCat.singularCohomologyMap
      (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
        borelApproximationMap f hf n) k).hom s =
    (TopCat.singularCohomologyMap
      (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f
        (fun t y => hf (t ()) y) n ≫ unitTorusBorelMap Z n) k).hom s := by
  letI := unitTorusAction Y
  letI := unitTorusAction Z
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hstab := finiteBorelCohomologyStability Z n (n + 1 + n) k (by omega) hk
  obtain ⟨u, hu⟩ := hstab.2 s
  have hu' : (TopCat.singularCohomologyMap
      (finiteModelInclusion Z n (n + 1 + n) (by omega)) k).hom u = s := hu
  have hu'' : ConcreteCategory.hom (TopCat.singularCohomologyMap
      (finiteModelInclusion Z n (n + 1 + n) (by omega)) k) u = s := hu
  have hPcont : Continuous
      (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
        torusUnitRoofPath n p.1 (p.2.1 ()).val (p.2.2.1 ()).val) := by
    apply continuous_pi
    intro i
    have hct : Continuous (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
        (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hc3 : Continuous (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
        (p.2.1 ()).val ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩) :=
      (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply ()).comp continuous_snd.fst))
    have hc4 : Continuous (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
        (p.2.2.1 ()).val ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩) :=
      (continuous_apply _).comp (continuous_subtype_val.comp
        ((continuous_apply ()).comp continuous_snd.snd.fst))
    by_cases h : i.val < n + 1
    · have hc1 : Continuous (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
          (p.2.1 ()).val ⟨i.val, h⟩) :=
        (continuous_apply _).comp (continuous_subtype_val.comp
          ((continuous_apply ()).comp continuous_snd.fst))
      have hc2 : Continuous (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
          (p.2.2.1 ()).val ⟨i.val, h⟩) :=
        (continuous_apply _).comp (continuous_subtype_val.comp
          ((continuous_apply ()).comp continuous_snd.snd.fst))
      have heq : (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
          torusUnitRoofPath n p.1 (p.2.1 ()).val (p.2.2.1 ()).val i) =
          fun p => ((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2.1 ()).val ⟨i.val, h⟩ +
            ((p.1 : ℝ) : ℂ) * (p.2.2.1 ()).val ⟨i.val, h⟩ := by
        funext p
        simp only [torusUnitRoofPath, dif_pos h]
      rw [heq]
      exact ((Complex.continuous_ofReal.comp (continuous_const.sub hct)).mul hc1).add
        ((Complex.continuous_ofReal.comp hct).mul hc2)
    · have heq : (fun p : unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)) =>
          torusUnitRoofPath n p.1 (p.2.1 ()).val (p.2.2.1 ()).val i) =
          fun p => (((p.1 : ℝ) * (1 - (p.1 : ℝ)) : ℝ) : ℂ) *
            ((p.2.1 ()).val ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩ -
              (p.2.2.1 ()).val ⟨i.val - (n + 1), by have hi := i.isLt; omega⟩) := by
        funext p
        simp only [torusUnitRoofPath, dif_neg h]
      rw [heq]
      exact (Complex.continuous_ofReal.comp (hct.mul (continuous_const.sub hct))).mul
        (hc3.sub hc4)
  let Hrep : C(unitInterval × (TorusVectors Unit n × (TorusVectors Unit n × Y)),
      borelApproximation Z (n + 1 + n)) :=
    ⟨fun p => TauCeti.BalancedProduct.mk ℂˣ
        ⟨torusUnitRoofPath n p.1 (p.2.1 ()).val (p.2.2.1 ()).val,
          torusUnitRoofPath_ne_zero n p.1 (p.2.1 ()).property (p.2.2.1 ()).property⟩
        (f p.2.2.2),
      continuous_quotient_mk'.comp
        ((hPcont.subtype_mk (fun p => torusUnitRoofPath_ne_zero n p.1
          (p.2.1 ()).property (p.2.2.1 ()).property)).prodMk
          (f.continuous.comp continuous_snd.snd.snd))⟩
  let Hmap : C(unitInterval × ↥(torusBorelRoof (MonoidHom.id (Unit → ℂˣ)) Y n),
      borelApproximation Z (n + 1 + n)) :=
    ⟨fun p => Quotient.lift (fun q : TorusVectors Unit n × (TorusVectors Unit n × Y) =>
        TauCeti.BalancedProduct.mk ℂˣ
          ⟨torusUnitRoofPath n p.1 (q.1 ()).val (q.2.1 ()).val,
            torusUnitRoofPath_ne_zero n p.1 (q.1 ()).property (q.2.1 ()).property⟩
          (f q.2.2))
      (by
        rintro ⟨a, w, y⟩ ⟨b, w', y'⟩ ⟨s, hs⟩
        obtain rfl : s • b = a := congrArg Prod.fst hs
        obtain rfl : s • w' = w := congrArg Prod.fst (congrArg Prod.snd hs)
        obtain rfl : s • y' = y := congrArg Prod.snd (congrArg Prod.snd hs)
        apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
        refine ⟨s (), ?_, ?_⟩
        · apply Subtype.ext
          show (s () : ℂ) • torusUnitRoofPath n p.1 (b ()).val (w' ()).val =
            torusUnitRoofPath n p.1 ((s • b) ()).val ((s • w') ()).val
          rw [show ((s • b) ()).val = (s () : ℂ) • (b ()).val from rfl,
            show ((s • w') ()).val = (s () : ℂ) • (w' ()).val from rfl,
            torusUnitRoofPath_smul]
        · show (s ()) • f y' = f (s • y')
          exact (hf (s ()) y').symm)
      (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n) p.2),
      by
        apply Topology.IsQuotientMap.continuous_lift_prod_right
          (f := fun q : TorusVectors Unit n × (TorusVectors Unit n × Y) =>
            cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) q.1 q.2))
        · exact torusBorelRoof_cast_isQuotientMap_mk (MonoidHom.id (Unit → ℂˣ)) n
        · apply Continuous.congr Hrep.continuous
          intro p
          show TauCeti.BalancedProduct.mk ℂˣ
              (⟨torusUnitRoofPath n p.1 (p.2.1 ()).val (p.2.2.1 ()).val, _⟩ :
                Units.nonZeroSubMul ℂ (Fin (n + 1 + n + 1) → ℂ)) (f p.2.2.2) =
            Quotient.lift _ _
              (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n)
                (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
                  (TauCeti.BalancedProduct.mk (Unit → ℂˣ) p.2.1 p.2.2)))
          simp [cast_cast]
          rfl⟩
  have hαpt : ∀ (v : TorusVectors Unit n) (wvec : TorusVectors Unit n) (y : Y),
      (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
          borelApproximationMap f hf n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega)).hom
          (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
            (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y))) =
        TauCeti.BalancedProduct.mk ℂˣ
          ⟨Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (by omega)) (v ()).val,
            (map_ne_zero_iff _ (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
              ℂ ℂ _ (Fin.castLE_injective _)).injective).2 (v ()).property⟩ (f y) := by
    intro v wvec y
    show (finiteModelInclusion Z n (n + 1 + n) (by omega)).hom
        ((borelApproximationMap f hf n).hom ((unitTorusBorelMap Y n).hom
          ((torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n).hom
            (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y)))))) = _
    erw [torusBorelRoofSource_cast_mk, unitTorusBorelMap_mk, borelApproximationMap_mk,
      finiteModelInclusion_mk]
  have hβpt : ∀ (v : TorusVectors Unit n) (wvec : TorusVectors Unit n) (y : Y),
      (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
          unitTorusBorelMap Z n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega)).hom
          (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
            (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y))) =
        TauCeti.BalancedProduct.mk ℂˣ
          ⟨Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE (by omega)) (wvec ()).val,
            (map_ne_zero_iff _ (Function.ExtendByZero.leftInverse_compRightL_continuousLinearMap
              ℂ ℂ _ (Fin.castLE_injective _)).injective).2 (wvec ()).property⟩ (f y) := by
    intro v wvec y
    show (finiteModelInclusion Z n (n + 1 + n) (by omega)).hom
        ((unitTorusBorelMap Z n).hom
          ((torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n).hom
            (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y))))) = _
    erw [torusBorelRoofTarget_cast_mk, unitTorusBorelMap_mk, finiteModelInclusion_mk]
  have hhom : TopCat.Homotopy
      (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
        borelApproximationMap f hf n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega))
      (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
        unitTorusBorelMap Z n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega)) := by
    have hcast : ∀ (v : TorusVectors Unit n) (wvec : TorusVectors Unit n) (y : Y),
        cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n)
            (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y))) =
          TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y) := by
      intro v wvec y
      simp [cast_cast]
    refine ⟨Hmap, ?_, ?_⟩
    · intro x
      obtain ⟨v, ⟨wvec, y⟩, rfl⟩ :=
        torusBorelRoof_exists_rep (MonoidHom.id (Unit → ℂˣ)) n x
      show Quotient.lift _ _
          (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n)
            (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y)))) = _
      rw [hcast v wvec y]
      show TauCeti.BalancedProduct.mk ℂˣ
          (⟨torusUnitRoofPath n 0 (v ()).val (wvec ()).val, _⟩ : Units.nonZeroSubMul ℂ (Fin (n + 1 + n + 1) → ℂ)) (f y) = _
      rw [hαpt v wvec y]
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨1, ?_, by simp⟩
      apply Subtype.ext
      simp only [one_smul]
      exact (torusUnitRoofPath_zero_left n (v ()).val (wvec ()).val).symm
    · intro x
      obtain ⟨v, ⟨wvec, y⟩, rfl⟩ :=
        torusBorelRoof_exists_rep (MonoidHom.id (Unit → ℂˣ)) n x
      show Quotient.lift _ _
          (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n)
            (cast (torusBorelRoof_carrier_eq (MonoidHom.id (Unit → ℂˣ)) n).symm
              (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v (wvec, y)))) = _
      rw [hcast v wvec y]
      show TauCeti.BalancedProduct.mk ℂˣ
          (⟨torusUnitRoofPath n 1 (v ()).val (wvec ()).val, _⟩ : Units.nonZeroSubMul ℂ (Fin (n + 1 + n + 1) → ℂ)) (f y) = _
      rw [hβpt v wvec y]
      apply TauCeti.BalancedProduct.mk_eq_mk_iff.mpr
      refine ⟨1, ?_, by simp⟩
      apply Subtype.ext
      simp only [one_smul]
      exact (torusUnitRoofPath_one_left n (v ()).val (wvec ()).val).symm
  have hmap := TopCat.Homotopy.congr_singularCohomologyMap hhom (ModuleCat.of ℂ ℂ) ℂ
    (ModuleCat.of ℂ ℂ) k
  have hαeq : (TopCat.singularCohomologyMap
        (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
          borelApproximationMap f hf n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega)) k).hom u =
      (TopCat.singularCohomologyMap
        (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
          borelApproximationMap f hf n) k).hom s := by
    have h1 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
        borelApproximationMap f hf n) (finiteModelInclusion Z n (n + 1 + n) (by omega)) k) u
    have h2 : ConcreteCategory.hom (TopCat.singularCohomologyMap
          (finiteModelInclusion Z n (n + 1 + n) (by omega)) k ≫
        TopCat.singularCohomologyMap
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
            borelApproximationMap f hf n) k) u =
        ConcreteCategory.hom (TopCat.singularCohomologyMap
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y n ≫ unitTorusBorelMap Y n ≫
            borelApproximationMap f hf n) k)
          (ConcreteCategory.hom (TopCat.singularCohomologyMap
            (finiteModelInclusion Z n (n + 1 + n) (by omega)) k) u) := rfl
    rw [h2, hu''] at h1
    exact h1
  have hβeq : (TopCat.singularCohomologyMap
        (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
          unitTorusBorelMap Z n ≫ finiteModelInclusion Z n (n + 1 + n) (by omega)) k).hom u =
      (TopCat.singularCohomologyMap
        (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
          unitTorusBorelMap Z n) k).hom s := by
    have h1 := ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp
      (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
        unitTorusBorelMap Z n) (finiteModelInclusion Z n (n + 1 + n) (by omega)) k) u
    have h2 : ConcreteCategory.hom (TopCat.singularCohomologyMap
          (finiteModelInclusion Z n (n + 1 + n) (by omega)) k ≫
        TopCat.singularCohomologyMap
          (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
            unitTorusBorelMap Z n) k) u =
        ConcreteCategory.hom (TopCat.singularCohomologyMap
          (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t y => hf (t ()) y) n ≫
            unitTorusBorelMap Z n) k)
          (ConcreteCategory.hom (TopCat.singularCohomologyMap
            (finiteModelInclusion Z n (n + 1 + n) (by omega)) k) u) := rfl
    rw [h2, hu''] at h1
    exact h1
  rw [← hαeq, ← hβeq]
  exact ConcreteCategory.congr_hom hmap u

/-- The unit-torus comparison commutes with Borel pullback: pulling back along an
equivariant map and then comparing is the torus pullback along the same map after
comparing. -/
@[blueprint "HodgeAtoms.unitTorusBorelComparison_borelCohomologyRingPullback"]
theorem unitTorusBorelComparison_borelCohomologyRingPullback {Y Z : Type}
    [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y]
    [TopologicalSpace Z] [MulAction ℂˣ Z] [ContinuousSMul ℂˣ Z]
    (f : C(Y, Z)) (hf : ∀ (t : ℂˣ) (y : Y), f (t • y) = t • f y)
    (y : BorelCohomologyRing Z ℂ) :
    letI := unitTorusAction Y
    letI := unitTorusAction Z
    letI : ContinuousSMul (Unit → ℂˣ) Y :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    letI : ContinuousSMul (Unit → ℂˣ) Z :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    (unitTorusBorelComparison_existsUnique Y).choose
        (borelCohomologyRingPullback (R := ℂ) f hf y) =
      torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id f
        (fun t yy => hf (t ()) yy)
        ((unitTorusBorelComparison_existsUnique Z).choose y) := by
  letI := unitTorusAction Y
  letI := unitTorusAction Z
  letI : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  letI : ContinuousSMul (Unit → ℂˣ) Z :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  have hstep : ∀ (m k : ℕ), k ≤ 2 * m →
      ((ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom
          (((unitTorusBorelComparison_existsUnique Y).choose
            (borelCohomologyRingPullback (R := ℂ) f hf y)).val m)) k) =
        ((ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom
          ((torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id f
            (fun t yy => hf (t ()) yy)
            ((unitTorusBorelComparison_existsUnique Z).choose y)).val m)) k) := by
    intro m k hk
    have hnat := LinearMap.congr_fun (borelStageRestriction_naturality f hf m) y
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hnat
    have hnatc := congrArg (fun z => z k) hnat
    rw [Stack.ordinaryCohomologyPullback_apply] at hnatc
    have hL : ((ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom
          (((unitTorusBorelComparison_existsUnique Y).choose
            (borelCohomologyRingPullback (R := ℂ) f hf y)).val m)) k) =
        (TopCat.singularCohomologyMap
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m ≫ unitTorusBorelMap Y m ≫
            borelApproximationMap f hf m) k).hom ((borelStageRestriction Z m y) k) := by
      simp [unitTorusBorelComparison_stage, Stack.ordinaryCohomologyPullback_apply, hnatc,
        TopCat.singularCohomologyMap_comp]
    have hR : ((ordinaryCohomologyPullback ℂ
          (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom
          ((torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id f
            (fun t yy => hf (t ()) yy)
            ((unitTorusBorelComparison_existsUnique Z).choose y)).val m)) k) =
        (TopCat.singularCohomologyMap
          (torusBorelRoofTarget (MonoidHom.id (Unit → ℂˣ)) f (fun t yy => hf (t ()) yy) m ≫
            unitTorusBorelMap Z m) k).hom ((borelStageRestriction Z m y) k) := by
      have hspec := torusBorelPullback_spec (MonoidHom.id (Unit → ℂˣ)) continuous_id f
        (fun t yy => hf (t ()) yy) ((unitTorusBorelComparison_existsUnique Z).choose y) m
      have hspecc := congrArg (fun z => z k) hspec
      rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply] at hspecc
      simp [Stack.ordinaryCohomologyPullback_apply, hspecc, unitTorusBorelComparison_stage,
        TopCat.singularCohomologyMap_comp]
    rw [hL, hR]
    exact torusUnitRoof_id_pullback_eq f hf m k hk ((borelStageRestriction Z m y) k)
  apply torusBorelCohomology_eq_of_roofSource_id
  intro m
  ext k
  by_cases hk : k ≤ 2 * m
  · exact hstep m k hk
  · have hmM : m ≤ m + k := Nat.le_add_right m k
    have hM : ∀ z : torusBorelCohomology Unit Y,
        ((ordinaryCohomologyPullback ℂ
            (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom (z.val m)) k) =
          ((ordinaryCohomologyPullback ℂ
            (torusBorelRoofInclusion (MonoidHom.id (Unit → ℂˣ)) Y hmM).hom
            ((ordinaryCohomologyPullback ℂ
              (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y (m + k)).hom
              (z.val (m + k))))) k) := by
      intro z
      have hring : ordinaryCohomologyPullback ℂ
            (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y m).hom (z.val m) =
          ordinaryCohomologyPullback ℂ
            (torusBorelRoofInclusion (MonoidHom.id (Unit → ℂˣ)) Y hmM).hom
            ((ordinaryCohomologyPullback ℂ
              (torusBorelRoofSource (MonoidHom.id (Unit → ℂˣ)) Y (m + k)).hom
              (z.val (m + k)))) := by
        rw [← torusBorelCohomology_pullback_inclusion z hmM,
          ← ordinaryCohomologyPullback_comp_stage, ← torusBorelRoofInclusion_source_sq,
          ordinaryCohomologyPullback_comp_stage]
      exact congrArg (fun w => w k) hring
    rw [hM, hM, Stack.ordinaryCohomologyPullback_apply, hstep (m + k) k (by omega)]
    conv_rhs => rw [Stack.ordinaryCohomologyPullback_apply]

#check @TopCat.Homotopy.congr_singularCohomologyMap
#check @ContinuousMap.Homotopy.mk
#check @Topology.IsQuotientMap.continuous_lift_prod_right
#check @Stack.ordinaryCohomologyPullback_apply
#check @TauCeti.BalancedProduct.mk_eq_mk_iff
#check @TauCeti.BalancedProduct.mapRight_mk
#check @HodgeAtoms.torusBorelRoofInclusion_source_sq
#check @HodgeAtoms.torusBorelRoofSource_pullback_inclusion_apply
#check @HodgeAtoms.torusBorelCohomology_eq_of_roofSource_id
#check @TopCat.Homotopy
#check @TopCat.singularCohomologyMap_comp
#check @TauCeti.BalancedProduct.mk_smul_left
#check @isQuotientMap_quotient_mk'
#check @HodgeAtoms.torusBorelRoofSource_cast_mk


end HodgeAtoms
