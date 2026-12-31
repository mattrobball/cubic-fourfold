module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage_kunneth
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass_central
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import SymplecticGeometry.AlgebraicTopology.Cohomology.MapComp

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

theorem finiteModelProjectiveProjection_mk_normVec {n : ℕ}
    (v : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)) (z : PUnit.{1}) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    finiteModelProjectiveProjection PUnit.{1} n
        (TauCeti.BalancedProduct.mk ℂˣ v z) =
      TauCeti.ComplexProjectiveSpace.mk n (normVec v) := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  have hmk : finiteModelProjectiveProjection PUnit.{1} n
        (TauCeti.BalancedProduct.mk ℂˣ v z) =
      TauCeti.ComplexProjectiveSpace.mk n
        (TauCeti.normalizeToSphere
          (fun p : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) × PUnit.{1} =>
            WithLp.toLp 2 p.1.val)
          ((PiLp.continuous_toLp 2 (fun _ : Fin (n + 1) => ℂ)).comp
            (continuous_subtype_val.comp continuous_fst))
          (fun p h => p.1.property (congrArg WithLp.ofLp h)) (v, z)) := rfl
  rw [hmk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.coe_normalizeToSphere_apply, coe_normVec, euclidOfVec_apply]

theorem finiteModelInclusion_proj_mk {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {n : ℕ} (h : 2 ≤ n)
    (v : Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) (y : Z) :
    finiteModelProjectiveProjection Z n
        (finiteModelInclusion Z 2 n h (TauCeti.BalancedProduct.mk ℂˣ v y)) =
      cpIncl h (finiteModelProjectiveProjection Z 2
        (TauCeti.BalancedProduct.mk ℂˣ v y)) := by
  induction n, h using Nat.le_induction with
  | base =>
    have hinc_id : finiteModelInclusion Z 2 2 (le_refl 2) = 𝟙 _ := by
      ext x
      refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
      change finiteModelInclusion Z 2 2 (le_refl 2)
          (TauCeti.BalancedProduct.mk ℂˣ e y) =
        TauCeti.BalancedProduct.mk ℂˣ e y
      rw [finiteModelInclusion_mk]
      congr 1
      apply Subtype.ext
      ext i
      change (Function.ExtendByZero.continuousLinearMap ℂ ℂ
          (Fin.castLE (Nat.add_le_add_right (le_refl 2) 1)) e.val) i = e.val i
      rw [Function.ExtendByZero.continuousLinearMap_apply]
      have hi : i = Fin.castLE (Nat.add_le_add_right (le_refl 2) 1) i := rfl
      conv_lhs => rw [hi]
      exact Function.Injective.extend_apply (Fin.castLE_injective _) e.val 0 i
    rw [hinc_id]
    change finiteModelProjectiveProjection Z 2 (TauCeti.BalancedProduct.mk ℂˣ v y) =
      cpIncl (le_refl 2) (finiteModelProjectiveProjection Z 2
        (TauCeti.BalancedProduct.mk ℂˣ v y))
    rw [cpIncl_refl, ContinuousMap.id_apply]
  | succ m h ih =>
    have htr : finiteModelInclusion Z 2 (m + 1) (h.trans (Nat.le_succ m))
          (TauCeti.BalancedProduct.mk ℂˣ v y) =
        finiteModelInclusion Z m (m + 1) (Nat.le_succ m)
          (finiteModelInclusion Z 2 m h (TauCeti.BalancedProduct.mk ℂˣ v y)) := by
      rw [← finiteModelInclusion_trans Z h (Nat.le_succ m)]
      rfl
    rw [htr, finiteModelInclusion_mk Z 2 m h v y,
      finiteModelProjectiveProjection_inclusion_mk,
      ← finiteModelInclusion_mk Z 2 m h v y, ih, cpIncl_succ, ContinuousMap.comp_apply]

/-- The stable realization of the degree-two parameter class at stage `n` is the
pullback of the weight-one class along the projective projection. -/
theorem stabilitySymm_borelLambda_two {Z : Type} [TopologicalSpace Z] [MulAction ℂˣ Z]
    [ContinuousSMul ℂˣ Z] {n : ℕ} (h : 2 ≤ n) :
    (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 2 n h).symm
        (DirectSum.component ℂ ℕ
          (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) Z k : Type)) 2
          (borelLambda Z ℂ)) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Z n)) 2).hom
        (weightOneChernClass n) := by
  apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Z 2 n h).injective
  rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply,
    borelLambda_component_two_eq,
    ← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ)]
  have hmap : finiteModelInclusion Z 2 n h ≫
        TopCat.ofHom (finiteModelProjectiveProjection Z n) =
      TopCat.ofHom (finiteModelProjectiveProjection Z 2) ≫ TopCat.ofHom (cpIncl h) := by
    ext p
    induction p using TauCeti.BalancedProduct.ind with
    | h v y =>
      show finiteModelProjectiveProjection Z n
          (finiteModelInclusion Z 2 n h (TauCeti.BalancedProduct.mk ℂˣ v y)) =
        cpIncl h (finiteModelProjectiveProjection Z 2
          (TauCeti.BalancedProduct.mk ℂˣ v y))
      exact finiteModelInclusion_proj_mk h v y
  have h2 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (finiteModelInclusion Z 2 n h ≫
          TopCat.ofHom (finiteModelProjectiveProjection Z n)) 2).hom
        (weightOneChernClass n) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Z 2) ≫
          TopCat.ofHom (cpIncl h)) 2).hom (weightOneChernClass n) :=
    congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ) f 2).hom (weightOneChernClass n)) hmap
  have h3 : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Z 2) ≫
          TopCat.ofHom (cpIncl h)) 2).hom (weightOneChernClass n) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (finiteModelProjectiveProjection Z 2)) 2).hom
          (weightOneChernClass 2) := by
    rw [TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
      (M := ModuleCat.of ℂ ℂ), weightOneChernClass_cpIncl h]
  exact (h2.trans h3).symm

/-- The degree-two component of the unit-torus comparison of the parameter class
at stage `n` is the pullback of the weight-one class along the composite of the
unit model map and the projective projection. -/
theorem unitBorelLambda_component_two {n : ℕ} (h : 2 ≤ n) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    (((unitTorusBorelComparison_existsUnique PUnit.{1}).choose
        (borelLambda PUnit.{1} ℂ)).val n) 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) ((unitTorusBorelMap PUnit.{1} n) ≫
          TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
        (weightOneChernClass n) := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  have hspec := (unitTorusBorelComparison_existsUnique PUnit.{1}).choose_spec.1
    2 (borelLambda PUnit.{1} ℂ 2) n h
  rw [of_borelLambda_two] at hspec
  have h2 := congrArg (fun z => z 2) hspec
  rw [Stack.ordinaryCohomologyPullback_apply, DirectSum.of_eq_same] at h2
  have hcomp2 : borelLambda PUnit.{1} ℂ 2 =
      DirectSum.component ℂ ℕ
        (fun k => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} k : Type)) 2
        (borelLambda PUnit.{1} ℂ) := rfl
  rw [hcomp2, stabilitySymm_borelLambda_two h] at h2
  exact h2.trans (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ)
    (k := ℂ) (M := ModuleCat.of ℂ ℂ) _ _ 2 _).symm

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  [ContinuousSMul (Bool → ℂˣ) Y]

/-- The evaluation map of finite Borel models, followed by the unit model map
and the projective projection, is the `i`-th stage projection. -/
theorem approxEvalMap_comp_proj (i : Bool) (n : ℕ) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    torusBorelApproxEvalMap (Y := Y) i n ≫ unitTorusBorelMap PUnit.{1} n ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n) =
      TopCat.ofHom (stageProjCP Y i n) := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  ext z
  induction z using TauCeti.BalancedProduct.ind with
  | h a y =>
    show finiteModelProjectiveProjection PUnit.{1} n
        ((unitTorusBorelMap PUnit.{1} n).hom
          ((torusBorelApproxEvalMap (Y := Y) i n).hom
            (TauCeti.BalancedProduct.mk (Bool → ℂˣ) a y))) =
      stageProjCP Y i n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) a y)
    rw [torusBorelApproxEvalMap_mk]
    erw [unitTorusBorelMap_mk]
    rw [finiteModelProjectiveProjection_mk_normVec, stageProjCP_mk]

/-- The target square for the evaluation roof map, followed by the unit model
map and the projective projection. -/
theorem evalRoofMap_target_sq (i : Bool) (n : ℕ) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
    torusBorelEvalRoofMap (Y := Y) i n ≫
        torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
          (fun _ _ => rfl) n ≫
        unitTorusBorelMap PUnit.{1} n ≫
        TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n) =
      torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
          (fun _ _ => rfl) n ≫
        TopCat.ofHom (stageProjCP Y i n) := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
  letI := torusRoofAction (Y := Y) (MonoidHom.id (Bool → ℂˣ)) n
  calc torusBorelEvalRoofMap (Y := Y) i n ≫
          torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => rfl) n ≫
          unitTorusBorelMap PUnit.{1} n ≫
          TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)
      = (torusBorelEvalRoofMap (Y := Y) i n ≫
          torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => rfl) n) ≫
          (unitTorusBorelMap PUnit.{1} n ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) := by
        rw [Category.assoc]
    _ = (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
            (fun _ _ => rfl) n ≫
          torusBorelApproxEvalMap (Y := Y) i n) ≫
          (unitTorusBorelMap PUnit.{1} n ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) :=
        congrArg (· ≫ (unitTorusBorelMap PUnit.{1} n ≫
          TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)))
          (torusBorelEvalRoofMap_target_sq (ι := Bool) (Y := Y) i n)
    _ = torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
            (fun _ _ => rfl) n ≫
          (torusBorelApproxEvalMap (Y := Y) i n ≫
            unitTorusBorelMap PUnit.{1} n ≫
            TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) := by
        rw [Category.assoc]
    _ = torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
            (fun _ _ => rfl) n ≫
          TopCat.ofHom (stageProjCP Y i n) :=
        congrArg (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ)) (ContinuousMap.id Y)
            (fun _ _ => rfl) n ≫ ·) (approxEvalMap_comp_proj Y i n)

theorem torusBorelEvalChar_continuous (i : Bool) :
    Continuous (torusBorelEvalChar i) := by
  rw [torusBorelEvalChar_eq]
  exact continuous_pi fun _ => continuous_apply i

/-- The degree-two component of the `i`-th character class at stage `n`, for
`2 ≤ n`, is the pullback of the weight-one class along the `i`-th stage
projection. -/
theorem torusBorelCharacterClass_eval_component_of_le (i : Bool) {n : ℕ} (h : 2 ≤ n) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ((torusBorelCharacterClass Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)).val n) 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) 2).hom
        (weightOneChernClass n) := by
  letI : MulAction ℂˣ PUnit.{1} :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  letI := torusRoofAction (Y := Y) (torusBorelEvalChar i) n
  letI := torusRoofAction (Y := Y) (MonoidHom.id (Bool → ℂˣ)) n
  have hc : torusBorelCharacterClass Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i) =
      torusBorelPullback (torusBorelEvalChar i)
        (torusBorelEvalChar_continuous i)
        (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
        ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose
          (borelLambda PUnit.{1} ℂ)) := by
    calc torusBorelCharacterClass Bool Y
          (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
        = borelToTorusPullback (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
            (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) (borelLambda PUnit.{1} ℂ) :=
          torusBorelCharacterClass_eq (ι := Bool) (Y := Y) _ _
      _ = torusBorelPullback (torusBorelEvalChar i) (torusBorelEvalChar_continuous i)
            (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
            ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose
              (borelLambda PUnit.{1} ℂ)) := by
          have h2 := borelToTorusPullback_eq (ι := Bool) (Y := Y)
            (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)
            (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
          have h3 : ((torusBorelPullback
                (MonoidHom.pi fun _ : Unit => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i)
                (continuous_pi fun _ => continuous_apply i)
                (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)).comp
              (unitTorusBorelComparison_existsUnique PUnit.{1}).choose.toAlgHom)
              (borelLambda PUnit.{1} ℂ) =
            torusBorelPullback (torusBorelEvalChar i) (torusBorelEvalChar_continuous i)
              (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
              ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose
                (borelLambda PUnit.{1} ℂ)) := by
            simp only [torusBorelEvalChar_eq, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]
          exact (congrArg (fun F => F (borelLambda PUnit.{1} ℂ)) h2).trans h3
  rw [hc]
  set u := (unitTorusBorelComparison_existsUnique PUnit.{1}).choose
    (borelLambda PUnit.{1} ℂ) with hu
  have hspec := torusBorelPullback_spec (torusBorelEvalChar i)
    (torusBorelEvalChar_continuous i) (ContinuousMap.const Y PUnit.unit)
    (fun _ _ => rfl) u n
  have hspec2 := congrArg (fun z => z 2) hspec
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply] at hspec2
  have hid := torusBorelRoof_id_pullback_eq (ι := Bool) (Y := Y)
    (torusBorelPullback (torusBorelEvalChar i) (torusBorelEvalChar_continuous i)
      (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) u) n
  have hid2 := congrArg (fun z => z 2) hid
  rw [Stack.ordinaryCohomologyPullback_apply, Stack.ordinaryCohomologyPullback_apply] at hid2
  have hunit := unitBorelLambda_component_two h
  rw [← hu] at hunit
  have hsrc : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y n) 2).hom
        ((torusBorelPullback (torusBorelEvalChar i)
          (torusBorelEvalChar_continuous i) (ContinuousMap.const Y PUnit.unit)
          (fun _ _ => rfl) u).val n 2) =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ))
          (ContinuousMap.id Y) (fun _ _ => rfl) n) 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) 2).hom
          (weightOneChernClass n)) := by
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y n) 2).hom
          ((torusBorelPullback (torusBorelEvalChar i)
            (torusBorelEvalChar_continuous i) (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => rfl) u).val n 2)
        = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelEvalRoofMap (Y := Y) i n ≫
              torusBorelRoofSource (torusBorelEvalChar i) Y n) 2).hom
          ((torusBorelPullback (torusBorelEvalChar i)
            (torusBorelEvalChar_continuous i) (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => rfl) u).val n 2) :=
          congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) f 2).hom _) (torusBorelEvalRoofMap_source_sq (Y := Y) i n).symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelEvalRoofMap (Y := Y) i n) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (torusBorelEvalChar i) Y n) 2).hom
          ((torusBorelPullback (torusBorelEvalChar i)
            (torusBorelEvalChar_continuous i) (ContinuousMap.const Y PUnit.unit)
            (fun _ _ => rfl) u).val n 2)) :=
          TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) _ _ 2 _
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelEvalRoofMap (Y := Y) i n) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (torusBorelEvalChar i)
              (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) n) 2).hom (u.val n 2)) :=
          congrArg _ hspec2
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelEvalRoofMap (Y := Y) i n ≫
              torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
                (fun _ _ => rfl) n) 2).hom (u.val n 2) :=
          (TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) _ _ 2 _).symm
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelEvalRoofMap (Y := Y) i n ≫
              torusBorelRoofTarget (torusBorelEvalChar i) (ContinuousMap.const Y PUnit.unit)
                (fun _ _ => rfl) n ≫
              unitTorusBorelMap PUnit.{1} n ≫
              TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} n)) 2).hom
            (weightOneChernClass n) := by
          simp only [TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ)]
          rw [hunit]
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ))
              (ContinuousMap.id Y) (fun _ _ => rfl) n) 2).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) 2).hom
            (weightOneChernClass n)) := by
          rw [evalRoofMap_target_sq Y i n]
          exact TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) _ _ 2 _
  have hinj : Function.Injective (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
        (k := ℂ) (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ))
          (ContinuousMap.id Y) (fun _ _ => rfl) n) 2).hom := by
    have hSiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSource (MonoidHom.id (Bool → ℂˣ)) Y n) 2) :=
      (torusBorelRoofSource_isNConnected (MonoidHom.id (Bool → ℂˣ)) continuous_id n).isIso_singularCohomologyMap
        (R := ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ) (m := 2) (by omega)
    have hswapiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := Bool) Y n) 2) := by
      have hh : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := Bool) Y n) 2 ≫
          TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelRoofSwap (ι := Bool) Y n) 2 = 𝟙 _ := by
        rw [← TopCat.singularCohomologyMap_comp, torusBorelRoofSwap_sq,
          TopCat.singularCohomologyMap_id]
      exact ⟨⟨_, hh, hh⟩⟩
    haveI := hSiso
    haveI := hswapiso
    have hTiso : IsIso (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelRoofTarget (MonoidHom.id (Bool → ℂˣ))
          (ContinuousMap.id Y) (fun _ _ => rfl) n) 2) := by
      rw [torusBorelRoofTarget_id_eq, TopCat.singularCohomologyMap_comp]
      infer_instance
    haveI := hTiso
    exact (ConcreteCategory.bijective_of_isIso _).1
  exact hinj (hid2.symm.trans hsrc)

/-- The degree-two component of the `i`-th character class at any stage is the
pullback of the weight-one class along the `i`-th stage projection. -/
theorem torusBorelCharacterClass_eval_component (i : Bool) (n : ℕ) :
    letI : MulAction ℂˣ PUnit.{1} :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ PUnit.{1})
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    ((torusBorelCharacterClass Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)).val n) 2 =
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) 2).hom
        (weightOneChernClass n) := by
  by_cases h : 2 ≤ n
  · exact torusBorelCharacterClass_eval_component_of_le Y i h
  · have hn : n ≤ 2 := by omega
    have hcompat := torusBorelCohomology_pullback_inclusion
      (torusBorelCharacterClass Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) i) (continuous_apply i)) hn
    have h2 := congrArg (fun z => z 2) hcompat
    rw [Stack.ordinaryCohomologyPullback_apply] at h2
    rw [← h2, torusBorelCharacterClass_eval_component_of_le Y i (le_refl 2),
      ← TopCat.singularCohomologyMap_comp_apply (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)]
    have hmap : torusBorelInclusion Bool Y hn ≫ TopCat.ofHom (stageProjCP Y i 2) =
        TopCat.ofHom (stageProjCP Y i n) ≫ TopCat.ofHom (cpIncl hn) := by
      ext z
      show stageProjCP Y i 2 ((torusBorelInclusion Bool Y hn).hom z) =
        cpIncl hn (stageProjCP Y i n z)
      exact ContinuousMap.congr_fun (stageProjCP_comp_inclusion Y i hn) z
    have hh : (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y hn ≫
            TopCat.ofHom (stageProjCP Y i 2)) 2).hom (weightOneChernClass 2) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n) ≫
            TopCat.ofHom (cpIncl hn)) 2).hom (weightOneChernClass 2) :=
      congrArg (fun f => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f 2).hom (weightOneChernClass 2)) hmap
    exact hh.trans (by rw [TopCat.singularCohomologyMap_comp_apply
      (R := ModuleCat.of ℂ ℂ) (k := ℂ) (M := ModuleCat.of ℂ ℂ),
      weightOneChernClass_cpIncl hn])

end HodgeAtoms
