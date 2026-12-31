module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Module.PUnit
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.BorelLoopCohomologyRing
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.SeidelFibreCohomology
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreAction_continuousSMul
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibrePullback
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelParameterHom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion

import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLoopParamCenterHom.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.fibre_cohomology_public.seidelFibreLoopParameter.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.pullback_two_step
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.grading
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.borelToTorusPullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.torusBorelCharacterClass.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelComparison_existsUnique
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.parameters_public.unitTorusBorelMap.cohomology_api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.api
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.section.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelApproximationMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.borelCohomology.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_inclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_borel_point_weight_basis
import TauCeti.AlgebraicTopology.Cohomology.LerayHirsch.Product

public noncomputable section

open CategoryTheory MonoidalCategory
open scoped Simplicial

namespace HodgeAtoms

attribute [local instance high] SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul

/-- At `k = 0`, the `n`-th finite Borel model of the `(ℂˣ)²`-action `seidelFibreAction 0 Y`
splits homeomorphically as the product of the `n`-th finite `ℂˣ`-Borel model of `Y` and the
`n`-th finite `ℂˣ`-Borel model of a point. -/
noncomputable def seidelZeroStageProdHomeo (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (n : ℕ) :
    letI := seidelFibreAction 0 Y
    ↥(torusBorelApproximation Bool Y n) ≃ₜ
      ↥(borelApproximation Y n) × ↥(borelApproximation PUnit.{1} n) := by
  letI := seidelFibreAction 0 Y
  letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  let E := (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)
  have hchar : ∀ t : Bool → ℂˣ, seidelFibreCharacter 0 t = t true := fun t => by
    rw [seidelFibreCharacter_apply, neg_zero, zpow_zero, mul_one]
  let toFun : ↥(torusBorelApproximation Bool Y n) →
      ↥(borelApproximation Y n) × ↥(borelApproximation PUnit.{1} n) :=
    Quotient.lift
      (fun p : TorusVectors Bool n × Y =>
        (TauCeti.BalancedProduct.mk ℂˣ (p.1 true) p.2,
          TauCeti.BalancedProduct.mk ℂˣ (p.1 false) PUnit.unit)) (by
        rintro ⟨a, y⟩ ⟨b, y'⟩ ⟨t, ht⟩
        obtain rfl : t • b = a := congrArg Prod.fst ht
        obtain rfl : t • y' = y := congrArg Prod.snd ht
        refine Prod.ext ?_ ?_
        · change TauCeti.BalancedProduct.mk ℂˣ (t true • b true) (seidelFibreCharacter 0 t • y') =
            TauCeti.BalancedProduct.mk ℂˣ (b true) y'
          rw [hchar t, TauCeti.BalancedProduct.mk_smul_left, inv_smul_smul]
        · change TauCeti.BalancedProduct.mk ℂˣ (t false • b false) PUnit.unit =
            TauCeti.BalancedProduct.mk ℂˣ (b false) PUnit.unit
          rw [TauCeti.BalancedProduct.mk_smul_left])
  let invFun : ↥(borelApproximation Y n) × ↥(borelApproximation PUnit.{1} n) →
      ↥(torusBorelApproximation Bool Y n) :=
    fun q => Quotient.lift₂
      (fun (p₁ : E × Y) (p₂ : E × PUnit.{1}) =>
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n)
          (fun i => if i then p₁.1 else p₂.1) p₁.2)
      (by
        rintro ⟨a₁, y₁⟩ ⟨a₂, u₁⟩ ⟨b₁, y₂⟩ ⟨b₂, u₂⟩ ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩
        obtain rfl : s₁ • b₁ = a₁ := congrArg Prod.fst hs₁
        obtain rfl : s₁ • y₂ = y₁ := congrArg Prod.snd hs₁
        obtain rfl : s₂ • b₂ = a₂ := congrArg Prod.fst hs₂
        let t : Bool → ℂˣ := fun i => if i then s₁ else s₂
        have hvec : (fun i : Bool => if i then s₁ • b₁ else s₂ • b₂ : TorusVectors Bool n) =
            t • (fun i : Bool => if i then b₁ else b₂ : TorusVectors Bool n) := by
          funext i
          cases i <;> rfl
        have hy : s₁ • y₂ = t • y₂ := by
          change s₁ • y₂ = seidelFibreCharacter 0 t • y₂
          rw [hchar t]
          rfl
        change TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n)
            (fun i => if i then s₁ • b₁ else s₂ • b₂) (s₁ • y₂) =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n)
            (fun i => if i then b₁ else b₂) y₂
        rw [hvec, hy]
        exact Quotient.sound ⟨t, Prod.ext rfl rfl⟩)
      q.1 q.2
  have hcontTo : Continuous toFun :=
    Continuous.quotient_lift
      ((continuous_quotient_mk'.comp
          (((continuous_apply true).comp continuous_fst).prodMk continuous_snd)).prodMk
        (continuous_quotient_mk'.comp
          (((continuous_apply false).comp continuous_fst).prodMk continuous_const))) _
  have hcontInv : Continuous invFun := by
    let q₁ : E × Y → ↥(borelApproximation Y n) :=
      fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2
    let q₂ : E × PUnit.{1} → ↥(borelApproximation PUnit.{1} n) :=
      fun p => TauCeti.BalancedProduct.mk ℂˣ p.1 p.2
    have hq₁ : IsOpenQuotientMap q₁ :=
      isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := E) (A := Y)
    have hq₂ : IsOpenQuotientMap q₂ :=
      isOpenQuotientMap_balancedProductMk (G := ℂˣ) (E := E) (A := PUnit.{1})
    refine (hq₁.prodMap hq₂).isQuotientMap.continuous_iff.mpr ?_
    have hcomp : invFun ∘ Prod.map q₁ q₂ = fun r : (E × Y) × (E × PUnit.{1}) =>
        TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n)
          (fun i => if i then r.1.1 else r.2.1) r.1.2 := by
      funext ⟨⟨e₁, y⟩, ⟨e₂, u⟩⟩
      rfl
    rw [hcomp]
    refine continuous_quotient_mk'.comp (Continuous.prodMk ?_ (continuous_snd.comp continuous_fst))
    refine continuous_pi fun i => ?_
    cases i
    · exact continuous_fst.comp continuous_snd
    · exact continuous_fst.comp continuous_fst
  exact
    { toFun := toFun
      invFun := invFun
      left_inv := fun x => by
        refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
        change TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n)
            (fun i => if i then e true else e false) y =
          TauCeti.BalancedProduct.mk (Bool → ℂˣ) (E := TorusVectors Bool n) e y
        congr 1
        funext i
        cases i <;> rfl
      right_inv := fun ⟨x₁, x₂⟩ => by
        refine Quotient.inductionOn₂ x₁ x₂ fun ⟨e₁, y⟩ ⟨e₂, u⟩ => ?_
        cases u
        rfl
      continuous_toFun := hcontTo
      continuous_invFun := hcontInv }

/-- Evaluating `seidelZeroStageProdHomeo` on a represented balanced-product class. -/
theorem seidelZeroStageProdHomeo_mk (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (n : ℕ)
    (v : TorusVectors Bool n) (y : Y) :
    letI := seidelFibreAction 0 Y
    seidelZeroStageProdHomeo Y n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y) =
      (TauCeti.BalancedProduct.mk ℂˣ (v true) y,
        TauCeti.BalancedProduct.mk ℂˣ (v false) PUnit.unit) := by
  rfl

/-- `seidelZeroStageProdHomeo` is compatible with the zero-padding inclusions of finite Borel
models in both factors. -/
theorem seidelZeroStageProdHomeo_inclusion (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] {n m : ℕ} (h : n ≤ m)
    (x : letI := seidelFibreAction 0 Y; torusBorelApproximation Bool Y n) :
    letI := seidelFibreAction 0 Y
    seidelZeroStageProdHomeo Y m ((torusBorelInclusion Bool Y h).hom x) =
      ((finiteModelInclusion Y n m h).hom (seidelZeroStageProdHomeo Y n x).1,
        (finiteModelInclusion PUnit.{1} n m h).hom (seidelZeroStageProdHomeo Y n x).2) := by
  let _ := seidelFibreAction 0 Y
  have hpad : ∀ (e : Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ)),
      padNonzero h e =
        ⟨Function.ExtendByZero.continuousLinearMap ℂ ℂ
          (Fin.castLE (Nat.add_le_add_right h 1)) e.1,
          (padNonzero h e).2⟩ := by
    intro e
    apply Subtype.ext
    funext i
    rw [padNonzero_apply]
    change _ = Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right h 1)) e.1 i
    rw [Function.ExtendByZero.continuousLinearMap_apply]
    split_ifs with hi
    · exact ((Fin.castLE_injective (Nat.add_le_add_right h 1)).extend_apply e.1 0
        (⟨i.val, hi⟩ : Fin (n + 1))).symm
    · rw [Function.extend_apply', Pi.zero_apply]
      rintro ⟨j, rfl⟩
      exact hi j.isLt
  refine TauCeti.BalancedProduct.ind (G := Bool → ℂˣ) (fun v y => ?_) x
  rw [torusBorelInclusion_mk, seidelZeroStageProdHomeo_mk]
  refine (seidelZeroStageProdHomeo_mk Y m (fun i => padNonzero h (v i)) y).trans ?_
  refine Prod.ext ?_ ?_
  · change TauCeti.BalancedProduct.mk ℂˣ (padNonzero h (v true)) y =
      (finiteModelInclusion Y n m h).hom (TauCeti.BalancedProduct.mk ℂˣ (v true) y)
    rw [finiteModelInclusion_mk]
    exact congrArg (fun u => TauCeti.BalancedProduct.mk ℂˣ u y) (hpad (v true))
  · change TauCeti.BalancedProduct.mk ℂˣ (padNonzero h (v false)) PUnit.unit =
      (finiteModelInclusion PUnit.{1} n m h).hom
        (TauCeti.BalancedProduct.mk ℂˣ (v false) PUnit.unit)
    rw [finiteModelInclusion_mk]
    exact congrArg (fun u => TauCeti.BalancedProduct.mk ℂˣ u PUnit.unit) (hpad (v false))

/-- Stage evaluation of `seidelFibrePullback 0 Y` on a homogeneous class of degree `k ≤ n`: it is
the pullback along the first factor of `seidelZeroStageProdHomeo Y n` of the stabilized class. -/
theorem seidelFibrePullback_zero_val (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (k n : ℕ) (hkn : k ≤ n)
    (a : borelCohomology (ModuleCat.of ℂ ℂ) Y k) :
    letI := seidelFibreAction 0 Y
    letI := seidelFibreAction_continuousSMul 0 Y
    let p_n : torusBorelApproximation Bool Y n ⟶ borelApproximation Y n :=
      TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).1,
        continuous_fst.comp (seidelZeroStageProdHomeo Y n).continuous⟩
    (seidelFibrePullback 0 Y
        (DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a)).val n =
      ordinaryCohomologyPullback ℂ p_n.hom
        (DirectSum.of (fun j => ((borelApproximation Y n).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k n hkn).symm a)) := by
  let _ := seidelFibreAction 0 Y
  let _ := seidelFibreAction_continuousSMul 0 Y
  let _ := unitTorusAction Y
  let _ : ContinuousSMul (Unit → ℂˣ) Y :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let p_n : torusBorelApproximation Bool Y n ⟶ borelApproximation Y n :=
    TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).1,
      continuous_fst.comp (seidelZeroStageProdHomeo Y n).continuous⟩
  let φ : (Bool → ℂˣ) →* (Unit → ℂˣ) := MonoidHom.pi fun _ => seidelFibreCharacter 0
  have hφ : Continuous φ := continuous_pi fun _ => seidelFibreCharacter_continuous 0
  have hchar : ∀ t : Bool → ℂˣ, seidelFibreCharacter 0 t = t true := fun t => by
    rw [seidelFibreCharacter_apply, neg_zero, zpow_zero, mul_one]
  let e : C(TorusVectors Bool n, TorusVectors Unit n) :=
    ⟨fun v _ => v true, continuous_pi fun _ => continuous_apply true⟩
  have he : ∀ t v, e (t • v) = φ t • e v := fun t v => by
    funext _
    change t true • v true = seidelFibreCharacter 0 t • v true
    rw [hchar t]
  have htgt : torusBorelDescend φ e he (ContinuousMap.id Y) (fun _ _ => rfl) ≫
      unitTorusBorelMap Y n = p_n := by
    ext x
    refine TauCeti.BalancedProduct.ind (G := Bool → ℂˣ) (fun v y => ?_) x
    change (unitTorusBorelMap Y n).hom
        ((torusBorelDescend φ e he (ContinuousMap.id Y) (fun _ _ => rfl)).hom
          (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)) =
      (seidelZeroStageProdHomeo Y n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)).1
    refine (congrArg (unitTorusBorelMap Y n).hom
      (torusBorelDescend_mk φ e he (ContinuousMap.id Y) (fun _ _ => rfl) v y)).trans ?_
    rw [unitTorusBorelMap_mk, seidelZeroStageProdHomeo_mk]
    rfl
  let z := (unitTorusBorelComparison_existsUnique Y).choose
    (DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a)
  have hpb : seidelFibrePullback 0 Y
      (DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a) =
      torusBorelPullback φ hφ (ContinuousMap.id Y) (fun _ _ => rfl) z :=
    DFunLike.congr_fun
      (borelToTorusPullback_eq (ι := Bool) (Y := Y) (Z' := Y)
        (seidelFibreCharacter 0) (seidelFibreCharacter_continuous 0)
        (ContinuousMap.id Y) (fun _ _ => rfl))
      (DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) k a)
  have hval := torusBorelPullback_val_of_vectorMap φ hφ (ContinuousMap.id Y)
    (fun _ _ => rfl) n e he z
  have hz : z.val n = ordinaryCohomologyPullback ℂ (unitTorusBorelMap Y n).hom
      (DirectSum.of (fun j => ((borelApproximation Y n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) k
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y k n hkn).symm a)) :=
    (unitTorusBorelComparison_existsUnique Y).choose_spec.1 k a n hkn
  rw [hpb, hval, hz, ← ordinaryCohomologyPullback_comp_stage, htgt]

/-- Stage evaluation of `seidelFibreLoopParameter 0 Y` at stage `n ≥ 2`: it is the pullback along
the second factor of `seidelZeroStageProdHomeo Y n` of the stabilized weight-one class on the
finite Borel model of a point. -/
theorem seidelFibreLoopParameter_zero_val (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (n : ℕ) (hn : 2 ≤ n) :
    letI := seidelFibreAction 0 Y
    letI := seidelFibreAction_continuousSMul 0 Y
    letI : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
    let q_n : torusBorelApproximation Bool Y n ⟶ borelApproximation PUnit.{1} n :=
      TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).2,
        continuous_snd.comp (seidelZeroStageProdHomeo Y n).continuous⟩
    (seidelFibreLoopParameter 0 Y).val n =
      ordinaryCohomologyPullback ℂ q_n.hom
        (DirectSum.of (fun j => ((borelApproximation PUnit.{1} n).singularCohomology
            (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
          ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
            ((borelLambda PUnit.{1} ℂ) 2))) := by
  let _ := seidelFibreAction 0 Y
  let _ := seidelFibreAction_continuousSMul 0 Y
  let _ : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  let _ := unitTorusAction PUnit.{1}
  let _ : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
    ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
  let q_n : torusBorelApproximation Bool Y n ⟶ borelApproximation PUnit.{1} n :=
    TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).2,
      continuous_snd.comp (seidelZeroStageProdHomeo Y n).continuous⟩
  let χ : (Bool → ℂˣ) →* ℂˣ := Pi.evalMonoidHom (fun _ : Bool => ℂˣ) false
  have hχ : Continuous χ := continuous_apply false
  let φ' : (Bool → ℂˣ) →* (Unit → ℂˣ) := MonoidHom.pi fun _ => χ
  have hφ' : Continuous φ' := continuous_pi fun _ => hχ
  let e' : C(TorusVectors Bool n, TorusVectors Unit n) :=
    ⟨fun v _ => v false, continuous_pi fun _ => continuous_apply false⟩
  have he' : ∀ t v, e' (t • v) = φ' t • e' v := fun _ _ => rfl
  have htgt : torusBorelDescend φ' e' he' (ContinuousMap.const Y PUnit.unit)
      (fun _ _ => rfl) ≫ unitTorusBorelMap PUnit.{1} n = q_n := by
    ext x
    refine TauCeti.BalancedProduct.ind (G := Bool → ℂˣ) (fun v y => ?_) x
    change (unitTorusBorelMap PUnit.{1} n).hom
        ((torusBorelDescend φ' e' he' (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)).hom
          (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)) =
      (seidelZeroStageProdHomeo Y n (TauCeti.BalancedProduct.mk (Bool → ℂˣ) v y)).2
    rw [torusBorelDescend_mk, unitTorusBorelMap_mk, seidelZeroStageProdHomeo_mk]
    rfl
  have hlam : borelLambda PUnit.{1} ℂ =
      DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) 2
        ((borelLambda PUnit.{1} ℂ) 2) := by
    refine DirectSum.ext fun j => ?_
    by_cases hj : j = 2
    · subst hj
      rw [DirectSum.of_eq_same]
    · rw [DirectSum.of_eq_of_ne 2 j _ hj]
      exact DirectSum.of_eq_of_ne 2 j _ hj
  let z := (unitTorusBorelComparison_existsUnique PUnit.{1}).choose
    (DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) 2
      ((borelLambda PUnit.{1} ℂ) 2))
  have hpb : seidelFibreLoopParameter 0 Y =
      torusBorelPullback φ' hφ' (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl) z := by
    rw [seidelFibreLoopParameter_def]
    refine (torusBorelCharacterClass_eq (ι := Bool) (Y := Y) χ hχ).trans ?_
    refine (DFunLike.congr_fun
      (borelToTorusPullback_eq (ι := Bool) (Y := Y) (Z' := PUnit.{1}) χ hχ
        (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl))
      (borelLambda PUnit.{1} ℂ)).trans ?_
    change torusBorelPullback φ' hφ' (ContinuousMap.const Y PUnit.unit) (fun _ _ => rfl)
      ((unitTorusBorelComparison_existsUnique PUnit.{1}).choose (borelLambda PUnit.{1} ℂ)) = _
    rw [hlam]
  have hval := torusBorelPullback_val_of_vectorMap φ' hφ' (ContinuousMap.const Y PUnit.unit)
    (fun _ _ => rfl) n e' he' z
  have hz : z.val n = ordinaryCohomologyPullback ℂ (unitTorusBorelMap PUnit.{1} n).hom
      (DirectSum.of (fun j => ((borelApproximation PUnit.{1} n).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
        ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
          ((borelLambda PUnit.{1} ℂ) 2))) :=
    (unitTorusBorelComparison_existsUnique PUnit.{1}).choose_spec.1 2
      ((borelLambda PUnit.{1} ℂ) 2) n hn
  rw [hpb, hval, hz, ← ordinaryCohomologyPullback_comp_stage, htgt]

/-- At `k = 0`, the polynomial-loop comparison `seidelFibreFromLoop 0 Y` is bijective. -/
theorem seidelFibreFromLoop_zero_bijective (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    Function.Bijective (seidelFibreFromLoop 0 Y) := by
  classical
  let _ := seidelFibreAction 0 Y
  let _ := seidelFibreAction_continuousSMul 0 Y
  let _ : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  let R := ModuleCat.of ℂ ℂ
  let M : ℕ → TopCat.{0} := fun n => torusBorelApproximation Bool Y n
  let A : ℕ → TopCat.{0} := fun n => borelApproximation Y n
  let B : ℕ → TopCat.{0} := fun n => borelApproximation PUnit.{1} n
  let H := fun (X : TopCat.{0}) d => X.singularCohomology R ℂ R d
  let pull {X Z : TopCat.{0}} (f : X ⟶ Z) (d : ℕ) : H Z d ⟶ H X d :=
    TopCat.singularCohomologyMap (R := R) (k := ℂ) (M := R) f d
  let p : ∀ n, M n ⟶ A n := fun n =>
    TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).1,
      continuous_fst.comp (seidelZeroStageProdHomeo Y n).continuous⟩
  let q : ∀ n, M n ⟶ B n := fun n =>
    TopCat.ofHom ⟨fun x => (seidelZeroStageProdHomeo Y n x).2,
      continuous_snd.comp (seidelZeroStageProdHomeo Y n).continuous⟩
  have hLiftIso (n : ℕ) : IsIso (CartesianMonoidalCategory.lift (p n) (q n)) := by
    have hLift : CartesianMonoidalCategory.lift (p n) (q n) =
        (TopCat.isoOfHomeo (seidelZeroStageProdHomeo Y n)).hom := by
      apply ConcreteCategory.hom_injective
      apply ContinuousMap.ext
      intro z
      rfl
    rw [hLift]
    infer_instance
  have hpIncl (n m : ℕ) (h : n ≤ m) :
      torusBorelInclusion Bool Y h ≫ p m = p n ≫ finiteModelInclusion Y n m h := by
    ext x
    exact congrArg Prod.fst (seidelZeroStageProdHomeo_inclusion Y h x)
  have hqIncl (n m : ℕ) (h : n ≤ m) :
      torusBorelInclusion Bool Y h ≫ q m = q n ≫ finiteModelInclusion PUnit.{1} n m h := by
    ext x
    exact congrArg Prod.snd (seidelZeroStageProdHomeo_inclusion Y h x)
  obtain ⟨lambdaB, hRep, hLambda, hProj, hFin, hBasis, hZero⟩ :=
    finiteBorelPointWeightBasis ℂ (RingEquiv.refl ℂ)
  -- Identify `lambdaB 2` with `(borelLambda PUnit.{1} ℂ) 2`, hence `lambdaB n` for `n ≥ 2`.
  have hLambdaB_two : lambdaB 2 = (borelLambda PUnit.{1} ℂ) 2 := by
    let P2 : TopCat.{0} := TopCat.of (TauCeti.ComplexProjectiveSpace 2)
    let pr : B 2 ⟶ P2 := TopCat.ofHom (finiteModelProjectiveProjection PUnit.{1} 2)
    let CP := P2.singularCochainComplex R ℂ R
    let CB := (B 2).singularCochainComplex R ℂ R
    obtain ⟨φ, hφ⟩ := HomologicalComplex.moduleCat_homologyπ_surjective CP 2
      (weightOneChernClass 2)
    obtain ⟨ψ, hψ, hvalues⟩ := hRep 2 φ hφ
    let c := TopCat.singularCochainComplexMap (R := R) (k := ℂ) (M := R) pr
    have hcochain : CB.iCycles 2 (HomologicalComplex.cyclesMap c 2 φ) =
        (c.f 2) (CP.iCycles 2 φ) := by
      rw [← ConcreteCategory.comp_apply, HomologicalComplex.cyclesMap_i]
      rfl
    have hcycles : ψ = HomologicalComplex.cyclesMap c 2 φ := by
      apply HomologicalComplex.moduleCat_iCycles_injective CB 2
      apply (TauCeti.cochainValuesEquiv ℂ R (TopCat.toSSet.obj (B 2)) 2).injective
      funext σ
      rw [hcochain, TopCat.singularCochainComplexMap_f_apply,
        TauCeti.cochainValuesEquiv_chainComplexMap]
      have hv := hvalues σ
      dsimp only at hv ⊢
      have ht : ((P2.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm)
            ((finiteModelProjectiveProjection PUnit.{1} 2).comp
              (((B 2).toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ)) =
          (TopCat.toSSet.map pr).app (.op (SimplexCategory.mk 2)) σ := by
        apply (P2.toSSetObjEquiv (.op (SimplexCategory.mk 2))).injective
        rw [Equiv.apply_symm_apply, TauCeti.TopCat.toSSetObjEquiv_toSSet_map_app]
        rfl
      change TauCeti.cochainValuesEquiv ℂ R (TopCat.toSSet.obj (B 2)) 2 (CB.iCycles 2 ψ) σ =
        TauCeti.cochainValuesEquiv ℂ R (TopCat.toSSet.obj P2) 2 (CP.iCycles 2 φ)
          (((P2.toSSetObjEquiv (.op (SimplexCategory.mk 2))).symm)
            ((finiteModelProjectiveProjection PUnit.{1} 2).comp
              (((B 2).toSSetObjEquiv (.op (SimplexCategory.mk 2))) σ))) at hv
      rw [ht] at hv
      exact hv
    have hclass : CB.homologyπ 2 (HomologicalComplex.cyclesMap c 2 φ) =
        (pull pr 2).hom (weightOneChernClass 2) := by
      rw [← hφ, ← ConcreteCategory.comp_apply, ← HomologicalComplex.homologyπ_naturality]
      rfl
    have hL2 : lambdaB 2 = (pull pr 2).hom (weightOneChernClass 2) :=
      hψ.symm.trans (hcycles ▸ hclass)
    have hcomp2 : (borelLambda PUnit.{1} ℂ) 2 = (pull pr 2).hom (weightOneChernClass 2) := by
      dsimp only [pull, pr]
      exact borelLambda_component_two_eq PUnit.{1}
    exact hL2.trans hcomp2.symm
  have hLambdaB_stab (n : ℕ) (hn : 2 ≤ n) :
      lambdaB n = (borelStabilityEquiv R PUnit.{1} 2 n hn).symm ((borelLambda PUnit.{1} ℂ) 2) := by
    apply (borelStabilityEquiv R PUnit.{1} 2 n hn).injective
    rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
    exact (hLambda 2 n hn).trans hLambdaB_two
  -- Cup powers and Leray-Hirsch stage equivalences.
  let pow (X : TopCat.{0}) (b : H X 2) (j : ℕ) : H X (2 * j) :=
    Nat.rec ((X.singularCochainComplex R ℂ R).homologyπ 0 (X.constSingularCocycle ℂ (𝟙 R)))
      (fun r previous => X.singularCup ℂ (λ_ R).inv (λ_ R).hom
        (2 * r) 2 (2 * (r + 1)) (by omega) previous b) j
  have hpow_eq_cupPower (X : TopCat.{0}) (b : H X 2) (j : ℕ) :
      pow X b j = (singularCohomologyCupPower X b).1 j := by
    induction j with
    | zero => exact (singularCohomologyCupPower X b).2.1.symm
    | succ j ih =>
      rw [(singularCohomologyCupPower X b).2.2.1 j]
      change X.singularCup ℂ (λ_ R).inv (λ_ R).hom (2 * j) 2 (2 * (j + 1)) (by omega)
        (pow X b j) b = _
      rw [ih]
  have pull_pow {X Z : TopCat.{0}} (f : X ⟶ Z) (b : H Z 2) (j : ℕ) :
      pull f (2 * j) (pow Z b j) = pow X (pull f 2 b) j := by
    induction j with
    | zero => exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f ℂ (𝟙 R)
    | succ j ih =>
      change pull f _ (Z.singularCup ℂ (λ_ R).inv (λ_ R).hom
        (2 * j) 2 (2 * (j + 1)) (by omega) (pow Z b j) b) =
        X.singularCup ℂ (λ_ R).inv (λ_ R).hom
          (2 * j) 2 (2 * (j + 1)) (by omega) (pow X (pull f 2 b) j) (pull f 2 b)
      exact (TopCat.singularCup_naturality f ℂ (λ_ R).inv (λ_ R).hom
        (2 * j) 2 (2 * (j + 1)) (by omega) (pow Z b j) b).symm.trans
          (congrArg (fun c => X.singularCup ℂ (λ_ R).inv (λ_ R).hom
            (2 * j) 2 (2 * (j + 1)) (by omega) c (pull f 2 b)) ih)
  let lambdaM (n : ℕ) : H (M n) 2 := pull (q n) 2 (lambdaB n)
  let power (n j : ℕ) : H (M n) (2 * j) := pow (M n) (lambdaM n) j
  let J : ℕ → ℕ → Type := fun n k => {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
  let G : (n k : ℕ) → J n k → Type := fun n k j => (H (A n) (k - 2 * j.1) : Type)
  let generator (n k : ℕ) (j : J n k) : G n k j →ₗ[ℂ] H (M n) k :=
    ((M n).singularCup ℂ (λ_ R).inv (λ_ R).hom
      (k - 2 * j.1) (2 * j.1) k (by have := j.2.2; omega)).flip (power n j.1) ∘ₗ
      (pull (p n) (k - 2 * j.1)).hom
  let L (n k : ℕ) : DirectSum (J n k) (G n k) →ₗ[ℂ] H (M n) k :=
    DirectSum.toModule ℂ (J n k) (H (M n) k) (generator n k)
  have hBij (n k : ℕ) : Function.Bijective (L n k) := by
    let I : ℕ → Type := fun d => {j : ℕ // j ≤ n ∧ 2 * j = d}
    let b (d : ℕ) (i : I d) : H (B n) d := i.2.2 ▸ pow (B n) (lambdaB n) i.1
    let c (d : ℕ) (i : I d) : H (M n) d := pull (q n) d (b d i)
    let E := CartesianMonoidalCategory.lift (p n) (q n)
    let _ : IsIso E := hLiftIso n
    let _ : ∀ d, Projective (((AlgebraicTopology.singularHomologyFunctor
      (ModuleCat.{0} ℂ) d).obj R).obj (B n)) := hProj n
    have hb : ∀ d ≤ k, LinearIndependent ℂ (b d) ∧
        ⊤ ≤ Submodule.span ℂ (Set.range (b d)) := fun d _ => by
      have hbd : b d = fun i : I d =>
          i.2.2 ▸ (singularCohomologyCupPower (B n) (lambdaB n)).1 i.1 := by
        funext i
        dsimp only [b]
        rw [hpow_eq_cupPower]
      rw [hbd]
      exact hBasis n d
    have hprod := TopCat.lerayHirsch_fst_bijective (A n) b hb (fun d _ => hFin n d)
    have hLH : Function.Bijective (TopCat.lerayHirsch (p n) k c) := by
      refine (TopCat.lerayHirsch_bijective_iff_of_isIso E (𝟙 (A n)) ?_ ?_).2 hprod
      · rw [Category.comp_id, CartesianMonoidalCategory.lift_fst]
      · intro d _ i
        change pull E d (pull (SemiCartesianMonoidalCategory.snd (A n) (B n)) d (b d i)) =
          pull (q n) d (b d i)
        change TopCat.singularCohomologyMap E d
          (TopCat.singularCohomologyMap (SemiCartesianMonoidalCategory.snd (A n) (B n))
            d (b d i)) = _
        rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp,
          CartesianMonoidalCategory.lift_snd]
    let S := Σ pq : {pq : ℕ × ℕ // pq.1 + pq.2 = k}, I pq.val.1
    let σ : J n k ≃ S :=
      { toFun := fun j => ⟨⟨(2 * j.1, k - 2 * j.1), by have := j.2.2; simp only; omega⟩,
          ⟨j.1, j.2.1, rfl⟩⟩
        invFun := fun s => ⟨s.2.1, s.2.2.1, by
          have h₁ := s.1.2
          have h₂ := s.2.2.2
          omega⟩
        left_inv := fun _ => rfl
        right_inv := by
          rintro ⟨⟨⟨d, r⟩, h⟩, ⟨j, hj, hd⟩⟩
          have hd' : 2 * j = d := hd
          subst d
          obtain rfl : r = k - 2 * j := by simp only at h; omega
          rfl }
    let summand (s : S) := (H (A n) s.1.val.2 : Type)
    let index := DirectSum.lequivCongrLeft ℂ (M := summand) σ.symm
    have hIndex (j : J n k) (a : G n k j) :
        index.symm (DirectSum.lof ℂ (J n k) (G n k) j a) =
          DirectSum.lof ℂ S summand (σ j) a :=
      DirectSum.lequivCongrLeft_symm_lof ℂ (M := summand) (h := σ.symm) (k := j) (x := a)
    have hL : L n k = (TopCat.lerayHirsch (p n) k c).comp index.symm.toLinearMap := by
      apply DirectSum.linearMap_ext
      intro j
      apply LinearMap.ext
      intro a
      change L n k (DirectSum.lof ℂ (J n k) (G n k) j a) =
        TopCat.lerayHirsch (p n) k c (index.symm (DirectSum.lof ℂ (J n k) (G n k) j a))
      rw [hIndex]
      refine (DirectSum.toModule_lof ℂ (φ := generator n k) j a).trans ?_
      have hdegrees : 2 * j.1 + (k - 2 * j.1) = k := by have := j.2.2; omega
      refine Eq.trans ?_ (TopCat.lerayHirsch_lof (p n) k c (2 * j.1) (k - 2 * j.1)
        hdegrees ⟨j.1, j.2.1, rfl⟩ a).symm
      change _ = (M n).singularCup ℂ (λ_ R).inv (λ_ R).hom
        (k - 2 * j.1) (2 * j.1) k (by have := j.2.2; omega)
        (pull (p n) (k - 2 * j.1) a) (pull (q n) (2 * j.1) (pow (B n) (lambdaB n) j.1))
      rw [pull_pow]; rfl
    rw [hL]
    exact hLH.comp index.symm.bijective
  let K (n k : ℕ) : DirectSum (J n k) (G n k) ≃ₗ[ℂ] H (M n) k :=
    LinearEquiv.ofBijective (L n k) (hBij n k)
  -- Naturality of `K` under `torusBorelInclusion Bool Y`.
  have hK_nat (n m : ℕ) (hnm : n ≤ m) (k : ℕ) (v : H (M m) k) (j : J n k) :
      ((K n k).symm ((pull (torusBorelInclusion Bool Y hnm) k).hom v)) j =
        (pull (finiteModelInclusion Y n m hnm) (k - 2 * j.1)).hom
          (((K m k).symm v) ⟨j.1, j.2.1.trans hnm, j.2.2⟩) := by
    let f := torusBorelInclusion Bool Y hnm
    have hClass : pull f 2 (lambdaM m) = lambdaM n := by
      change TopCat.singularCohomologyMap f 2 (TopCat.singularCohomologyMap (q m) 2 (lambdaB m)) =
        TopCat.singularCohomologyMap (q n) 2 (lambdaB n)
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hqIncl n m hnm,
        TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hLambda n m hnm]
    have hPow (r : ℕ) : pull f (2 * r) (power m r) = power n r := by
      change pull f (2 * r) (pow (M m) (lambdaM m) r) = pow (M n) (lambdaM n) r
      rw [pull_pow, hClass]
    have hPowerZero (r : ℕ) (hr : n < r) : power n r = 0 := by
      change pow (M n) (pull (q n) 2 (lambdaB n)) r = 0
      have h0 : (singularCohomologyCupPower (B n) (lambdaB n)).1 r = 0 := hZero n r hr
      rw [← pull_pow, hpow_eq_cupPower, h0]
      exact (pull (q n) (2 * r)).hom.map_zero
    have hp_pull (d : ℕ) (x : H (A m) d) :
        pull f d (pull (p m) d x) = pull (p n) d (pull (finiteModelInclusion Y n m hnm) d x) := by
      change TopCat.singularCohomologyMap f d (TopCat.singularCohomologyMap (p m) d x) =
        TopCat.singularCohomologyMap (p n) d
          (TopCat.singularCohomologyMap (finiteModelInclusion Y n m hnm) d x)
      rw [← ConcreteCategory.comp_apply, ← TopCat.singularCohomologyMap_comp, hpIncl n m hnm,
        TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply]
    let truncSummand (i : J m k) : G m k i →ₗ[ℂ] DirectSum (J n k) (G n k) :=
      if hi : i.1 ≤ n then
        (DirectSum.lof ℂ (J n k) (G n k) ⟨i.1, hi, i.2.2⟩).comp
          (pull (finiteModelInclusion Y n m hnm) (k - 2 * i.1)).hom
      else 0
    let trunc : DirectSum (J m k) (G m k) →ₗ[ℂ] DirectSum (J n k) (G n k) :=
      DirectSum.toModule ℂ (J m k) (DirectSum (J n k) (G n k)) truncSummand
    have hComm : (pull f k).hom.comp (L m k) = (L n k).comp trunc := by
      apply DirectSum.linearMap_ext
      intro i
      apply LinearMap.ext
      intro x
      change pull f k (L m k (DirectSum.lof ℂ (J m k) (G m k) i x)) =
        L n k (trunc (DirectSum.lof ℂ (J m k) (G m k) i x))
      rw [DirectSum.toModule_lof ℂ (φ := generator m k) i x,
        DirectSum.toModule_lof ℂ (φ := truncSummand) i x]
      have hdeg : (k - 2 * i.1) + 2 * i.1 = k := by have := i.2.2; omega
      have hcup : pull f k (generator m k i x) =
          (M n).singularCup ℂ (λ_ R).inv (λ_ R).hom (k - 2 * i.1) (2 * i.1) k hdeg
            (pull (p n) (k - 2 * i.1) (pull (finiteModelInclusion Y n m hnm) (k - 2 * i.1) x))
            (power n i.1) := by
        exact (TopCat.singularCup_naturality f ℂ (λ_ R).inv (λ_ R).hom
          (k - 2 * i.1) (2 * i.1) k hdeg (pull (p m) (k - 2 * i.1) x) (power m i.1)).symm.trans
          (congrArg₂ (fun b c => (M n).singularCup ℂ (λ_ R).inv (λ_ R).hom
            (k - 2 * i.1) (2 * i.1) k hdeg b c) (hp_pull (k - 2 * i.1) x) (hPow i.1))
      rw [hcup]
      dsimp only [truncSummand]
      by_cases hi : i.1 ≤ n
      · rw [dite_eq_left hi]
        exact (DirectSum.toModule_lof ℂ (φ := generator n k) ⟨i.1, hi, i.2.2⟩ _).symm
      · rw [dite_eq_right hi, LinearMap.zero_apply, (L n k).map_zero,
          hPowerZero i.1 (by omega), map_zero]
    have hTruncEq : (K n k).symm ((pull f k).hom v) = trunc ((K m k).symm v) := by
      apply (K n k).injective
      rw [LinearEquiv.apply_symm_apply]
      change (pull f k).hom v = L n k (trunc ((K m k).symm v))
      have hv := congrArg (fun g => g ((K m k).symm v)) hComm
      change (pull f k).hom (K m k ((K m k).symm v)) = L n k (trunc ((K m k).symm v)) at hv
      rw [LinearEquiv.apply_symm_apply] at hv
      exact hv
    rw [hTruncEq]
    have hCoord : ∀ u : DirectSum (J m k) (G m k),
        (trunc u) j = (pull (finiteModelInclusion Y n m hnm) (k - 2 * j.1)).hom
          (u ⟨j.1, j.2.1.trans hnm, j.2.2⟩) := by
      intro u
      induction u using DirectSum.induction_on with
      | zero => simp
      | add u₁ u₂ hu₁ hu₂ =>
        simp only [map_add, DirectSum.add_apply, hu₁, hu₂]
      | of i x =>
        change (trunc (DirectSum.lof ℂ (J m k) (G m k) i x)) j = _
        rw [DirectSum.toModule_lof ℂ (φ := truncSummand) i x]
        dsimp only [truncSummand]
        by_cases hi : i.1 ≤ n
        · rw [dite_eq_left hi, LinearMap.comp_apply]
          by_cases hij : (⟨i.1, hi, i.2.2⟩ : J n k) = j
          · subst hij
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.of_eq_same]
          · have hij' : i ≠ ⟨j.1, j.2.1.trans hnm, j.2.2⟩ := by
              intro h; apply hij; exact Subtype.ext (congrArg (Subtype.val : J m k → ℕ) h)
            rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij),
              DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij'), map_zero]
        · rw [dite_eq_right hi, LinearMap.zero_apply, DirectSum.zero_apply]
          have hij' : i ≠ ⟨j.1, j.2.1.trans hnm, j.2.2⟩ := by
            intro h
            have : i.1 = j.1 := congrArg Subtype.val h
            have := j.2.1
            omega
          rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij'), map_zero]
    exact hCoord ((K m k).symm v)
  -- Relate powers in `OrdinaryCohomologyRing (M n) ℂ` to `pow (M n)`.
  have hPowRing (n : ℕ) (b : H (M n) 2) (r : ℕ) :
      (DirectSum.of (fun d => (H (M n) d : Type)) 2 b) ^ r =
        DirectSum.of (fun d => (H (M n) d : Type)) (2 * r) (pow (M n) b r) := by
    induction r with
    | zero =>
      rw [pow_zero, DirectSum.one_def]
      rfl
    | succ r ih =>
      rw [pow_succ, ih, DirectSum.of_mul_of]
      rfl
  -- Compute `(K n k).symm (((seidelFibreFromLoop 0 Y p).val n) k)` for `max k 2 ≤ n`.
  have hEval (poly : BorelLoopCohomologyRing Y ℂ) (n k : ℕ) (hkn : k ≤ n) (hn : 2 ≤ n)
      (j : J n k) :
      ((K n k).symm (((seidelFibreFromLoop 0 Y poly).val n) k)) j =
        (borelStabilityEquiv R Y (k - 2 * j.1) n (by omega)).symm
          ((poly.coeff j.1) (k - 2 * j.1)) := by
    induction poly using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      simp only [map_add, Polynomial.coeff_add]
      change (K n k).symm (((seidelFibreFromLoop 0 Y p₁).val n) k +
          ((seidelFibreFromLoop 0 Y p₂).val n) k) j =
        (borelStabilityEquiv R Y (k - 2 * j.1) n (by omega)).symm
          ((p₁.coeff j.1) (k - 2 * j.1) + (p₂.coeff j.1) (k - 2 * j.1))
      rw [map_add, DirectSum.add_apply, map_add, hp₁, hp₂]
    | monomial m c =>
      induction c using DirectSum.induction_on with
      | zero =>
        simp only [map_zero, Polynomial.coeff_zero]
        change (K n k).symm 0 j = (borelStabilityEquiv R Y (k - 2 * j.1) n (by omega)).symm 0
        simp
      | add c₁ c₂ hc₁ hc₂ =>
        simp only [map_add, Polynomial.coeff_add]
        change (K n k).symm (((seidelFibreFromLoop 0 Y (Polynomial.monomial m c₁)).val n) k +
            ((seidelFibreFromLoop 0 Y (Polynomial.monomial m c₂)).val n) k) j =
          (borelStabilityEquiv R Y (k - 2 * j.1) n (by omega)).symm
            (((Polynomial.monomial m c₁).coeff j.1) (k - 2 * j.1) +
              ((Polynomial.monomial m c₂).coeff j.1) (k - 2 * j.1))
        rw [map_add, DirectSum.add_apply, map_add, hc₁, hc₂]
      | of d a =>
        have hdeg_mem : seidelFibreFromLoop 0 Y (Polynomial.monomial m
            (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a)) ∈
            torusBorelDegree Bool Y ((d : ℤ) + 2 * (m : ℤ)) := by
          rw [seidelFibreFromLoop_apply, Polynomial.eval₂_monomial]
          have h1 : seidelFibrePullback 0 Y
              (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a) ∈
              torusBorelDegree Bool Y (d : ℤ) := by
            apply borelToTorusPullback_mem_degree_support
            intro r hr
            exact DirectSum.of_eq_of_ne (β := fun r => (borelCohomology R Y r : Type)) d r a hr
          have h2 : seidelFibreLoopParameter 0 Y ∈ torusBorelDegree Bool Y 2 := by
            rw [seidelFibreLoopParameter_def]
            exact torusBorelCharacterClass_mem_degree Bool Y _ _
          have hpow2 : ∀ r : ℕ, (seidelFibreLoopParameter 0 Y) ^ r ∈
              torusBorelDegree Bool Y (2 * (r : ℤ)) := by
            intro r
            induction r with
            | zero =>
              rw [torusBorelDegree_mem_iff]
              intro n' k' hk'
              simp only [pow_zero]
              change (1 : OrdinaryCohomologyRing (M n') ℂ) k' = 0
              rw [DirectSum.one_def]
              exact DirectSum.of_eq_of_ne 0 k' _ (by omega)
            | succ r ih =>
              rw [pow_succ, show 2 * ((r + 1 : ℕ) : ℤ) = 2 * (r : ℤ) + 2 by omega]
              exact torusBorelDegree_mul_mem Bool Y ih h2
          exact torusBorelDegree_mul_mem Bool Y h1 (hpow2 m)
        by_cases hkd : d + 2 * m = k
        · have hdn : d ≤ n := by omega
          have hmn : m ≤ n := by omega
          have hval : ((seidelFibreFromLoop 0 Y (Polynomial.monomial m
              (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a))).val n) =
              DirectSum.of (fun r => (H (M n) r : Type)) (d + 2 * m)
                ((M n).singularCup ℂ (λ_ R).inv (λ_ R).hom d (2 * m) (d + 2 * m) rfl
                  (pull (p n) d ((borelStabilityEquiv R Y d n hdn).symm a))
                  (power n m)) := by
            rw [seidelFibreFromLoop_apply, Polynomial.eval₂_monomial]
            change (seidelFibrePullback 0 Y
                (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a)).val n *
              ((seidelFibreLoopParameter 0 Y).val n) ^ m = _
            rw [seidelFibrePullback_zero_val Y d n hdn a,
              seidelFibreLoopParameter_zero_val Y n hn, ← hLambdaB_stab n hn]
            have hp_of : ordinaryCohomologyPullback ℂ (p n).hom
                (DirectSum.of (fun r => (H (A n) r : Type)) d
                  ((borelStabilityEquiv R Y d n hdn).symm a)) =
                DirectSum.of (fun r => (H (M n) r : Type)) d
                  (pull (p n) d ((borelStabilityEquiv R Y d n hdn).symm a)) := by
              refine DirectSum.ext fun r => ?_
              rw [Stack.ordinaryCohomologyPullback_apply]
              by_cases hr : d = r
              · subst hr; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
              · rw [DirectSum.of_eq_of_ne d r _ (Ne.symm hr),
                  DirectSum.of_eq_of_ne d r _ (Ne.symm hr), map_zero]
            have hq_of : ordinaryCohomologyPullback ℂ (q n).hom
                (DirectSum.of (fun r => (H (B n) r : Type)) 2 (lambdaB n)) =
                DirectSum.of (fun r => (H (M n) r : Type)) 2 (lambdaM n) := by
              refine DirectSum.ext fun r => ?_
              rw [Stack.ordinaryCohomologyPullback_apply]
              by_cases hr : 2 = r
              · subst hr; rw [DirectSum.of_eq_same, DirectSum.of_eq_same]
              · rw [DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr),
                  DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr), map_zero]
            rw [hp_of, hq_of, hPowRing n (lambdaM n) m, DirectSum.of_mul_of]
            rfl
          subst hkd
          have hsub : d + 2 * m - 2 * m = d := Nat.add_sub_cancel d (2 * m)
          let i : J n (d + 2 * m) := ⟨m, hmn, by omega⟩
          have hK_eq : ((seidelFibreFromLoop 0 Y (Polynomial.monomial m
              (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a))).val n) (d + 2 * m) =
              K n (d + 2 * m) (DirectSum.of (G n (d + 2 * m)) i
                (cast (congrArg (fun r => (H (A n) r : Type)) hsub.symm)
                  ((borelStabilityEquiv R Y d n hdn).symm a))) := by
            rw [hval, DirectSum.of_eq_same]
            change _ = L n (d + 2 * m) (DirectSum.lof ℂ (J n (d + 2 * m)) (G n (d + 2 * m)) i
              (cast (congrArg (fun r => (H (A n) r : Type)) hsub.symm)
                ((borelStabilityEquiv R Y d n hdn).symm a)))
            rw [DirectSum.toModule_lof ℂ (φ := generator n (d + 2 * m)) i]
            dsimp only [generator, LinearMap.comp_apply, LinearMap.flip_apply, i]
            have hgen_eq : ∀ {r : ℕ} (hr : d = r) (hrm : r + 2 * m = d + 2 * m) (v : H (A n) d),
                (M n).singularCup ℂ (λ_ R).inv (λ_ R).hom d (2 * m) (d + 2 * m) rfl
                  (pull (p n) d v) (power n m) =
                (M n).singularCup ℂ (λ_ R).inv (λ_ R).hom r (2 * m) (d + 2 * m) hrm
                  (pull (p n) r (cast (congrArg (fun t => (H (A n) t : Type)) hr) v))
                  (power n m) := by
              rintro _ rfl _ v; rfl
            exact hgen_eq hsub.symm _ _
          rw [hK_eq, LinearEquiv.symm_apply_apply]
          by_cases hjm : j.1 = m
          · have hgoal : ∀ j' : J n (d + 2 * m), j' = i →
                (DirectSum.of (G n (d + 2 * m)) i
                  (cast (congrArg (fun r => (H (A n) r : Type)) hsub.symm)
                    ((borelStabilityEquiv R Y d n hdn).symm a))) j' =
                (borelStabilityEquiv R Y (d + 2 * m - 2 * j'.1) n (by omega)).symm
                  (((Polynomial.monomial m
                    (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a)).coeff j'.1)
                    (d + 2 * m - 2 * j'.1)) := by
              rintro _ rfl
              rw [DirectSum.of_eq_same, Polynomial.coeff_monomial_same]
              have hEq_symm : ∀ {r : ℕ} (hr : d = r) (hrn : r ≤ n),
                  (cast (congrArg (fun t => (H (A n) t : Type)) hr)
                    ((borelStabilityEquiv R Y d n hdn).symm a) : H (A n) r) =
                  (borelStabilityEquiv R Y r n hrn).symm
                    ((DirectSum.of (fun t => (borelCohomology R Y t : Type)) d a) r) := by
                rintro _ rfl _
                rw [DirectSum.of_eq_same]
                rfl
              exact hEq_symm hsub.symm _
            exact hgoal j (Subtype.ext hjm)
          · have hij : i ≠ j := fun h => hjm (congrArg Subtype.val h).symm
            rw [DirectSum.of_eq_of_ne i j _ (Ne.symm hij),
              Polynomial.coeff_monomial_of_ne _ hjm, DirectSum.zero_apply, map_zero]
        · have hzero : ((seidelFibreFromLoop 0 Y (Polynomial.monomial m
              (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a))).val n) k = 0 :=
            (torusBorelDegree_mem_iff Bool Y).mp hdeg_mem n k (by omega)
          rw [hzero, map_zero, DirectSum.zero_apply]
          by_cases hjm : j.1 = m
          · have hcoeff_eq : ((Polynomial.monomial m
                (DirectSum.of (fun r => (borelCohomology R Y r : Type)) d a)).coeff j.1)
                (k - 2 * j.1) = 0 := by
              rw [hjm, Polynomial.coeff_monomial_same]
              exact DirectSum.of_eq_of_ne (β := fun r => (borelCohomology R Y r : Type)) d
                (k - 2 * m) a (by have := j.2.2; omega)
            rw [hcoeff_eq, map_zero]
          · rw [Polynomial.coeff_monomial_of_ne _ hjm, DirectSum.zero_apply, map_zero]
  constructor
  · -- Injectivity
    refine (injective_iff_map_eq_zero (seidelFibreFromLoop 0 Y)).mpr fun poly hpoly => ?_
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro m
    apply DirectSum.ext
    intro d
    change (poly.coeff m) d = 0
    let k := d + 2 * m
    let n := max k 2
    let j : J n k := ⟨m, by omega, by omega⟩
    have h1 := hEval poly n k (le_max_left k 2) (le_max_right k 2) j
    rw [hpoly] at h1
    have h0 : ((K n k).symm (((0 : SeidelFibreCohomology 0 Y).val n) k)) j = 0 := by
      change (K n k).symm 0 j = 0
      simp
    rw [h0] at h1
    have h2 : (poly.coeff m) (k - 2 * m) = 0 :=
      (borelStabilityEquiv R Y (k - 2 * m) n (by omega)).symm.injective
        (h1.symm.trans (map_zero _).symm)
    have hsub : k - 2 * m = d := Nat.add_sub_cancel d (2 * m)
    have hcast : ∀ {r s : ℕ} (hrs : r = s) (f : ∀ t, borelCohomology R Y t),
        f r = 0 → f s = 0 := by
      rintro r _ rfl _ h; exact h
    exact hcast hsub (fun t => (poly.coeff m) t) h2
  · -- Surjectivity
    intro x
    obtain ⟨hcompat, N, hbound⟩ := (mem_torusBorelCohomology_iff x.val).mp x.property
    let n₀ := max N 2
    let c (j d : ℕ) : borelCohomology R Y d :=
      if h : d + 2 * j ≤ N then
        borelStabilityEquiv R Y d n₀ (by omega)
          (Nat.add_sub_cancel d (2 * j) ▸
            (((K n₀ (d + 2 * j)).symm ((x.val n₀) (d + 2 * j))) ⟨j, by omega, by omega⟩))
      else 0
    let poly : BorelLoopCohomologyRing Y ℂ :=
      ∑ j ∈ Finset.range (N / 2 + 1),
        Polynomial.monomial j
          (∑ d ∈ Finset.range (N + 1 - 2 * j),
            DirectSum.of (fun r => (borelCohomology R Y r : Type)) d (c j d))
    have hpoly_coeff (j d : ℕ) : (poly.coeff j) d = c j d := by
      dsimp only [poly]
      rw [Polynomial.finsetSum_coeff]
      by_cases hj : j < N / 2 + 1
      · rw [Finset.sum_eq_single j
          (fun i _ hij => Polynomial.coeff_monomial_of_ne _ (Ne.symm hij))
          (fun h => absurd (Finset.mem_range.mpr hj) h),
          Polynomial.coeff_monomial_same, DFinsupp.finsetSum_apply]
        by_cases hd : d < N + 1 - 2 * j
        · rw [Finset.sum_eq_single d
            (fun r _ hrd => DirectSum.of_eq_of_ne r d _ (Ne.symm hrd))
            (fun h => absurd (Finset.mem_range.mpr hd) h),
            DirectSum.of_eq_same]
        · rw [Finset.sum_eq_zero fun r hr => DirectSum.of_eq_of_ne r d _ (by
            have := Finset.mem_range.mp hr; omega)]
          dsimp only [c]
          rw [dite_eq_right (by omega)]
      · rw [Finset.sum_eq_zero fun i hi => Polynomial.coeff_monomial_of_ne _ (by
          have := Finset.mem_range.mp hi; omega)]
        rw [DirectSum.zero_apply]
        dsimp only [c]
        rw [dite_eq_right (by omega)]
    refine ⟨poly, Subtype.ext (funext fun m => DirectSum.ext fun k => ?_)⟩
    let M' := max (max m n₀) k
    have hmM : m ≤ M' := (le_max_left _ _).trans (le_max_left _ _)
    have hn₀M : n₀ ≤ M' := (le_max_right _ _).trans (le_max_left _ _)
    have hkM : k ≤ M' := le_max_right _ _
    have h2M : 2 ≤ M' := (le_max_right N 2).trans hn₀M
    have hcompat_y : (pull (torusBorelInclusion Bool Y hmM) k).hom
        (((seidelFibreFromLoop 0 Y poly).val M') k) =
        ((seidelFibreFromLoop 0 Y poly).val m) k :=
      (Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion Bool Y hmM)
        ((seidelFibreFromLoop 0 Y poly).val M') k).symm.trans
        (congrArg (fun u => u k)
          (torusBorelCohomology_pullback_inclusion (seidelFibreFromLoop 0 Y poly) hmM))
    have hcompat_x : (pull (torusBorelInclusion Bool Y hmM) k).hom ((x.val M') k) =
        (x.val m) k :=
      (Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion Bool Y hmM)
        (x.val M') k).symm.trans
        (congrArg (fun u => u k) (torusBorelCohomology_pullback_inclusion x hmM))
    rw [← hcompat_y, ← hcompat_x]
    congr 1
    apply (K M' k).symm.injective
    apply DirectSum.ext
    rintro ⟨jv, hjv₁, hjv₂⟩
    rw [hEval poly M' k hkM h2M ⟨jv, hjv₁, hjv₂⟩, hpoly_coeff]
    by_cases hkN : k ≤ N
    · have hj_le : jv ≤ n₀ := by omega
      have hdj : (k - 2 * jv) + 2 * jv = k := Nat.sub_add_cancel hjv₂
      apply (borelStabilityEquiv R Y (k - 2 * jv) M' (by omega)).injective
      rw [LinearEquiv.apply_symm_apply]
      have hstab := unitTorusBorel_stab_trans Y (show k - 2 * jv ≤ n₀ by omega) hn₀M
        (((K M' k).symm ((x.val M') k)) ⟨jv, hjv₁, hjv₂⟩)
      rw [← hstab]
      have hnat := hK_nat n₀ M' hn₀M k ((x.val M') k) ⟨jv, hj_le, hjv₂⟩
      have hcompat_n₀ : (pull (torusBorelInclusion Bool Y hn₀M) k).hom ((x.val M') k) =
          (x.val n₀) k :=
        (Stack.ordinaryCohomologyPullback_apply ℂ (torusBorelInclusion Bool Y hn₀M)
          (x.val M') k).symm.trans
          (congrArg (fun u => u k) (torusBorelCohomology_pullback_inclusion x hn₀M))
      rw [hcompat_n₀] at hnat
      rw [← hnat]
      dsimp only [c]
      rw [dite_eq_left (by omega)]
      congr 1
      have hheq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h₁ : 2 * jv ≤ k₁) (h₂ : 2 * jv ≤ k₂)
          (hsub : k₁ - 2 * jv = k₂ - 2 * jv),
          (hsub ▸ (((K n₀ k₁).symm ((x.val n₀) k₁)) ⟨jv, hj_le, h₁⟩) :
            H (A n₀) (k₂ - 2 * jv)) =
          ((K n₀ k₂).symm ((x.val n₀) k₂)) ⟨jv, hj_le, h₂⟩ := by
        rintro k₁ _ rfl _ _ _
        rfl
      exact hheq ((k - 2 * jv) + 2 * jv) k hdj (by omega) hjv₂ (Nat.add_sub_cancel _ _)
    · have hxk : (x.val M') k = 0 := hbound M' k (by omega)
      rw [hxk, map_zero, DirectSum.zero_apply]
      dsimp only [c]
      rw [dite_eq_right (by omega), map_zero]

/-- The `ℂ`-algebra equivalence `BorelLoopCohomologyRing Y ℂ ≃ₐ[ℂ] SeidelFibreCohomology 0 Y`
given by `seidelFibreFromLoop 0 Y`. -/
noncomputable def seidelFibreFromLoopZeroEquiv (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] :
    BorelLoopCohomologyRing Y ℂ ≃ₐ[ℂ] SeidelFibreCohomology 0 Y :=
  AlgEquiv.ofBijective (seidelFibreFromLoop 0 Y) (seidelFibreFromLoop_zero_bijective Y)

/-- Evaluating `seidelFibreFromLoopZeroEquiv Y` agrees with `seidelFibreFromLoop 0 Y`. -/
theorem seidelFibreFromLoopZeroEquiv_apply (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (p : BorelLoopCohomologyRing Y ℂ) :
    seidelFibreFromLoopZeroEquiv Y p = seidelFibreFromLoop 0 Y p := by
  rfl

/-- `seidelFibreFromLoop 0 Y` intertwines the `MvPolynomial Bool ℂ`-algebra structure
`borelLoopAlgebra` on `BorelLoopCohomologyRing Y ℂ` with `torusBorelParameterHom Bool Y`. -/
theorem seidelFibreFromLoop_zero_parameterHom (Y : Type) [TopologicalSpace Y]
    [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (f : MvPolynomial Bool ℂ) :
    letI := seidelFibreAction 0 Y
    letI := seidelFibreAction_continuousSMul 0 Y
    seidelFibreFromLoop 0 Y (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) f) =
      (torusBorelParameterHom Bool Y f).val := by
  let _ := seidelFibreAction 0 Y
  let _ := seidelFibreAction_continuousSMul 0 Y
  let _ : ContinuousSMul ℂˣ PUnit.{1} := ⟨continuous_const⟩
  let lhsHom : MvPolynomial Bool ℂ →ₐ[ℂ] SeidelFibreCohomology 0 Y :=
    (seidelFibreFromLoop 0 Y).comp
      (IsScalarTower.toAlgHom ℂ (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ))
  let rhsHom : MvPolynomial Bool ℂ →ₐ[ℂ] SeidelFibreCohomology 0 Y :=
    (Subalgebra.val (Subalgebra.center ℂ (SeidelFibreCohomology 0 Y))).comp
      (torusBorelParameterHom Bool Y)
  suffices h : lhsHom = rhsHom from DFunLike.congr_fun h f
  apply MvPolynomial.algHom_ext
  intro i
  cases i
  · -- `i = false`: loop parameter `z`
    change seidelFibreFromLoop 0 Y
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.X false)) =
      (torusBorelParameterHom Bool Y (MvPolynomial.X false)).val
    rw [borelLoopAlgebra_algebraMap_X_false, seidelFibreFromLoop_apply, Polynomial.eval₂_X,
      seidelFibreLoopParameter_def, torusBorelParameterHom_X]
  · -- `i = true`: equivariant parameter `λ`
    change seidelFibreFromLoop 0 Y
        (algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ) (MvPolynomial.X true)) =
      (torusBorelParameterHom Bool Y (MvPolynomial.X true)).val
    have hXtrue : algebraMap (MvPolynomial Bool ℂ) (BorelLoopCohomologyRing Y ℂ)
        (MvPolynomial.X true) = Polynomial.C (borelLambda Y ℂ) :=
      borelLoopParamCenterHom_X_true Y _
    rw [hXtrue, seidelFibreFromLoop_apply, Polynomial.eval₂_C, torusBorelParameterHom_X]
    change seidelFibrePullback 0 Y (borelLambda Y ℂ) =
      torusBorelCharacterClass Bool Y (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
        (continuous_apply true)
    -- Show `seidelFibrePullback 0 Y (borelLambda Y ℂ) = torusBorelCharacterClass Bool Y (eval true)`.
    let _ := unitTorusAction Y
    let _ : ContinuousSMul (Unit → ℂˣ) Y :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    let _ := unitTorusAction PUnit.{1}
    let _ : ContinuousSMul (Unit → ℂˣ) PUnit.{1} :=
      ⟨((continuous_apply ()).comp continuous_fst).smul continuous_snd⟩
    let constMap : C(Y, PUnit.{1}) := ContinuousMap.const Y PUnit.unit
    let uY := (unitTorusBorelComparison_existsUnique Y).choose
    let uP := (unitTorusBorelComparison_existsUnique PUnit.{1}).choose
    -- Naturality of `unitTorusBorelComparison` along `constMap : Y → PUnit`.
    have hnat : uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => rfl)
        (borelLambda PUnit.{1} ℂ)) =
        torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id constMap (fun _ _ => rfl)
          (uP (borelLambda PUnit.{1} ℂ)) := by
      have hlamP : borelLambda PUnit.{1} ℂ =
          DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) PUnit.{1} j : Type)) 2
            ((borelLambda PUnit.{1} ℂ) 2) := by
        refine DirectSum.ext fun j => ?_
        by_cases hj : j = 2
        · subst hj; rw [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne 2 j _ hj]
          exact DirectSum.of_eq_of_ne 2 j _ hj
      have hstage (n : ℕ) (hn : 2 ≤ n) :
          (uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => rfl)
            (borelLambda PUnit.{1} ℂ))).val n =
          (torusBorelPullback (MonoidHom.id (Unit → ℂˣ)) continuous_id constMap (fun _ _ => rfl)
            (uP (borelLambda PUnit.{1} ℂ))).val n := by
        have htgt : torusBorelDescend (MonoidHom.id (Unit → ℂˣ))
            (ContinuousMap.id (TorusVectors Unit n)) (fun _ _ => rfl)
            constMap (fun _ _ => rfl) ≫ unitTorusBorelMap PUnit.{1} n =
            unitTorusBorelMap Y n ≫ borelApproximationMap constMap (fun _ _ => rfl) n := by
          ext x
          refine TauCeti.BalancedProduct.ind (G := Unit → ℂˣ) (fun v y => ?_) x
          change (unitTorusBorelMap PUnit.{1} n).hom
              ((torusBorelDescend (MonoidHom.id (Unit → ℂˣ))
                (ContinuousMap.id (TorusVectors Unit n)) (fun _ _ => rfl)
                constMap (fun _ _ => rfl)).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y)) =
            (borelApproximationMap constMap (fun _ _ => rfl) n).hom
              ((unitTorusBorelMap Y n).hom (TauCeti.BalancedProduct.mk (Unit → ℂˣ) v y))
          refine (congrArg (unitTorusBorelMap PUnit.{1} n).hom
            (torusBorelDescend_mk (MonoidHom.id (Unit → ℂˣ))
              (ContinuousMap.id (TorusVectors Unit n)) (fun _ _ => rfl)
              constMap (fun _ _ => rfl) v y)).trans ?_
          rw [unitTorusBorelMap_mk, unitTorusBorelMap_mk, borelApproximationMap_mk]
          rfl
        have hR := torusBorelPullback_val_of_vectorMap (MonoidHom.id (Unit → ℂˣ)) continuous_id
          constMap (fun _ _ => rfl) n (ContinuousMap.id (TorusVectors Unit n)) (fun _ _ => rfl)
          (uP (borelLambda PUnit.{1} ℂ))
        have huP : (uP (borelLambda PUnit.{1} ℂ)).val n =
            ordinaryCohomologyPullback ℂ (unitTorusBorelMap PUnit.{1} n).hom
              (DirectSum.of (fun j => ((borelApproximation PUnit.{1} n).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
                ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
                  ((borelLambda PUnit.{1} ℂ) 2))) := by
          conv_lhs => rw [hlamP]
          exact (unitTorusBorelComparison_existsUnique PUnit.{1}).choose_spec.1 2
            ((borelLambda PUnit.{1} ℂ) 2) n hn
        have hpb_of : borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => rfl)
            (borelLambda PUnit.{1} ℂ) =
            DirectSum.of (fun j => (borelCohomology (ModuleCat.of ℂ ℂ) Y j : Type)) 2
              ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => rfl) 2).hom
                ((borelLambda PUnit.{1} ℂ) 2)) := by
          conv_lhs => rw [hlamP, ← DirectSum.lof_eq_of ℂ]
          exact borelCohomologyRingPullback_apply_of constMap (fun _ _ => rfl) 2 _
        have hL : (uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => rfl)
            (borelLambda PUnit.{1} ℂ))).val n =
            ordinaryCohomologyPullback ℂ (unitTorusBorelMap Y n).hom
              (DirectSum.of (fun j => ((borelApproximation Y n).singularCohomology
                (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) j : Type)) 2
                ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).symm
                  ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => rfl) 2).hom
                    ((borelLambda PUnit.{1} ℂ) 2)))) := by
          rw [hpb_of]
          exact (unitTorusBorelComparison_existsUnique Y).choose_spec.1 2 _ n hn
        have hstab_comm :
            (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).symm
                ((borelRestriction (ModuleCat.of ℂ ℂ) constMap (fun _ _ => rfl) 2).hom
                  ((borelLambda PUnit.{1} ℂ) 2)) =
              (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (borelApproximationMap constMap (fun _ _ => rfl) n) 2).hom
                ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
                  ((borelLambda PUnit.{1} ℂ) 2)) := by
          apply (borelStabilityEquiv (ModuleCat.of ℂ ℂ) Y 2 n hn).injective
          rw [LinearEquiv.apply_symm_apply, borelStabilityEquiv_apply]
          have hsq : finiteModelInclusion Y 2 n hn ≫
              borelApproximationMap constMap (fun _ _ => rfl) n =
              borelApproximationMap constMap (fun _ _ => rfl) 2 ≫
                finiteModelInclusion PUnit.{1} 2 n hn := by
            ext x
            refine Quotient.inductionOn x fun ⟨e, y⟩ => ?_
            change borelApproximationMap constMap (fun _ _ => rfl) n
                (finiteModelInclusion Y 2 n hn (TauCeti.BalancedProduct.mk ℂˣ e y)) =
              finiteModelInclusion PUnit.{1} 2 n hn
                (borelApproximationMap constMap (fun _ _ => rfl) 2
                  (TauCeti.BalancedProduct.mk ℂˣ e y))
            rw [finiteModelInclusion_mk, borelApproximationMap_mk, borelApproximationMap_mk,
              finiteModelInclusion_mk]
          have hsq' := congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) g 2).hom
              ((borelStabilityEquiv (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn).symm
                ((borelLambda PUnit.{1} ℂ) 2))) hsq
          simp only [TopCat.singularCohomologyMap_comp, ModuleCat.hom_comp,
            LinearMap.comp_apply] at hsq'
          rw [hsq', borelRestriction_eq_singularCohomologyMap,
            ← borelStabilityEquiv_apply ℂ (ModuleCat.of ℂ ℂ) PUnit.{1} 2 n hn,
            LinearEquiv.apply_symm_apply]
          rfl
        rw [hL, hR, huP, ← ordinaryCohomologyPullback_comp_stage, htgt,
          ordinaryCohomologyPullback_comp_stage]
        congr 1
        refine DirectSum.ext fun r => ?_
        rw [Stack.ordinaryCohomologyPullback_apply]
        by_cases hr : 2 = r
        · subst hr
          rw [DirectSum.of_eq_same, DirectSum.of_eq_same, hstab_comm]
        · rw [DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr),
            DirectSum.of_eq_of_ne 2 r _ (Ne.symm hr), map_zero]
      apply Subtype.ext
      funext n
      by_cases hn : 2 ≤ n
      · exact hstage n hn
      · have hn2 : n ≤ 2 := by omega
        rw [← torusBorelCohomology_pullback_inclusion _ hn2,
          ← torusBorelCohomology_pullback_inclusion _ hn2, hstage 2 le_rfl]
    -- Apply `torusBorelPullback` along `seidelFibreCharacter 0` to `hnat`.
    have hpb_lhs : seidelFibrePullback 0 Y (borelLambda Y ℂ) =
        torusBorelPullback (MonoidHom.pi fun _ => seidelFibreCharacter 0)
          (continuous_pi fun _ => seidelFibreCharacter_continuous 0)
          (ContinuousMap.id Y) (fun _ _ => rfl)
          (uY (borelCohomologyRingPullback (R := ℂ) constMap (fun _ _ => rfl)
            (borelLambda PUnit.{1} ℂ))) := by
      rw [borelCohomologyRingPullback_lambda constMap (fun _ _ => rfl)]
      exact DFunLike.congr_fun
        (borelToTorusPullback_eq (ι := Bool) (Y := Y) (Z' := Y)
          (seidelFibreCharacter 0) (seidelFibreCharacter_continuous 0)
          (ContinuousMap.id Y) (fun _ _ => rfl))
        (borelLambda Y ℂ)
    have hpb_rhs : torusBorelCharacterClass Bool Y
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true) =
        torusBorelPullback (MonoidHom.pi fun _ => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
          (continuous_pi fun _ => continuous_apply true)
          constMap (fun _ _ => rfl) (uP (borelLambda PUnit.{1} ℂ)) := by
      refine (torusBorelCharacterClass_eq (ι := Bool) (Y := Y)
        (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true)).trans ?_
      exact DFunLike.congr_fun
        (borelToTorusPullback_eq (ι := Bool) (Y := Y) (Z' := PUnit.{1})
          (Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true) (continuous_apply true)
          constMap (fun _ _ => rfl))
        (borelLambda PUnit.{1} ℂ)
    rw [hpb_lhs, hnat, hpb_rhs]
    exact torusBorelPullback_pullback
      (MonoidHom.pi fun _ => seidelFibreCharacter 0)
      (continuous_pi fun _ => seidelFibreCharacter_continuous 0)
      (MonoidHom.id (Unit → ℂˣ)) continuous_id
      (ContinuousMap.id Y) (fun _ _ => rfl)
      constMap (fun _ _ => rfl)
      (MonoidHom.pi fun _ => Pi.evalMonoidHom (fun _ : Bool => ℂˣ) true)
      (continuous_pi fun _ => continuous_apply true)
      constMap (fun _ _ => rfl)
      (fun t => by
        funext _
        change seidelFibreCharacter 0 t = t true
        rw [seidelFibreCharacter_apply, neg_zero, zpow_zero, mul_one])
      (fun _ => rfl)
      (uP (borelLambda PUnit.{1} ℂ))

end HodgeAtoms
