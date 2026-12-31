module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.api.api
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_ring_carriers_public.borelLambda.general_component.api
import HodgeAtoms.Nodes.«def».iritani.borel_rank_one_fixed_localization.line_power_torsion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.weight_one_line_bundle.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.effective_divisor_chern_degree.pairing.c1_geometric_euler
import HodgeAtoms.Nodes.«def».geometric_line_euler_class.api
import HodgeAtoms.Nodes.«def».integral_line_first_chern_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.singular_cohomology_ulift_equiv.api
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.ulift_naturality
import HodgeAtoms.Nodes.«def».singular_cohomology_coefficient_change.naturality

public section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- A nowhere zero function of weight `m` on `V` shows that `m` kills the pullback of the first
Chern class of the weight-one line bundle to the second finite Borel model of `V`. -/
private theorem nsmul_pullback_firstChernClass_weightOne {V : Type} [TopologicalSpace V]
    [MulAction ℂˣ V] [ContinuousSMul ℂˣ V] {m : ℕ} (h : C(V, ℂ)) (h0 : ∀ v, h v ≠ 0)
    (heq : ∀ (t : ℂˣ) (v : V), h (t • v) = (t : ℂ) ^ m * h v) :
    m • TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
        (M := ModuleCat.of ℤ (ULift.{0} ℤ))
        (TopCat.ofHom (finiteModelProjectiveProjection V 2)) 2
        (TauCeti.firstChernClass ℂ (weightOneLineBundle 2).Fiber) = 0 := by
  classical
  letI : MulAction ℂˣ ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) :=
    SubMulAction.mulAction (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ))
  letI : MulAction ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V) := Prod.mulAction
  let W := weightOneLineBundle 2
  let q : C(borelApproximation V 2, TauCeti.ComplexProjectiveSpace 2) :=
    finiteModelProjectiveProjection V 2
  -- The homogeneous ratios of `q` on a representative.
  have hratio : ∀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V) (k j : Fin (2 + 1)),
      TauCeti.ComplexProjectiveSpace.ratio k j (q (Quotient.mk _ p)) =
        p.1.val j / p.1.val k := by
    intro p k j
    have hne : ‖(WithLp.toLp 2 p.1.val : EuclideanSpace ℂ (Fin (2 + 1)))‖ ≠ 0 := by
      rw [norm_ne_zero_iff]
      exact fun h => p.1.property (congrArg WithLp.ofLp h)
    have hv : Continuous (fun p' : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V =>
        (WithLp.toLp 2 p'.1.val : EuclideanSpace ℂ (Fin (2 + 1)))) :=
      (PiLp.continuous_toLp 2 (fun _ : Fin (2 + 1) => ℂ)).comp
        (continuous_subtypeVal.comp continuous_fst)
    have hv0 : ∀ p' : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V,
        (WithLp.toLp 2 p'.1.val : EuclideanSpace ℂ (Fin (2 + 1))) ≠ 0 :=
      fun p' h => p'.1.property (congrArg WithLp.ofLp h)
    have hq : q (Quotient.mk _ p) = TauCeti.ComplexProjectiveSpace.mk 2
        (TauCeti.normalizeToSphere _ hv hv0 p) := rfl
    rw [hq, TauCeti.ComplexProjectiveSpace.ratio_mk, TauCeti.coe_normalizeToSphere_apply]
    simp only [NormedSpace.normalize, PiLp.smul_apply]
    exact mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr (inv_ne_zero hne) : _)
  have hchart : ∀ (p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V) (i : Fin (2 + 1)),
      q (Quotient.mk _ p) ∈ W.baseSet i → p.1.val i ≠ 0 := by
    intro p i hp hzero
    rw [weightOneLineBundle_baseSet, TauCeti.ComplexProjectiveSpace.mem_affineOpen_iff,
      hratio] at hp
    exact hp (by rw [hzero, zero_div])
  -- The coordinate of the section in the chart `i`.
  have hwell : ∀ (i : Fin (2 + 1)) (p p' : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V),
      (MulAction.orbitRel ℂˣ (↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V)) p p' →
      h p.2 / p.1.val i ^ m = h p'.2 / p'.1.val i ^ m := by
    intro i p p' hrel
    obtain ⟨t, rfl⟩ := MulAction.orbitRel_apply.mp hrel
    change h (t • p'.2) / ((t : ℂ) * p'.1.val i) ^ m = h p'.2 / p'.1.val i ^ m
    rw [heq, mul_pow, mul_div_mul_left _ _ (pow_ne_zero m (Units.ne_zero t))]
  let σ : Fin (2 + 1) → borelApproximation V 2 → ℂ := fun i =>
    Quotient.lift (fun p => h p.2 / p.1.val i ^ m) (hwell i)
  have hσ : ∀ i, ContinuousOn (σ i) (q ⁻¹' W.baseSet i) := by
    intro i
    have hopen : IsOpen (q ⁻¹' W.baseSet i) := (W.isOpen_baseSet i).preimage q.continuous
    refine (isQuotientMap_quotient_mk'.continuousOn_isOpen_iff hopen).mpr ?_
    change ContinuousOn
      (fun p : ↥(Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ)) × V => h p.2 / p.1.val i ^ m) _
    refine ContinuousOn.div ((h.continuous.comp continuous_snd).continuousOn)
      (((continuous_apply i).comp
        (continuous_subtypeVal.comp continuous_fst)).pow m).continuousOn ?_
    intro p hp
    exact pow_ne_zero m (hchart p i hp)
  have hσ0 : ∀ i b, q b ∈ W.baseSet i → σ i b ≠ 0 := by
    intro i b hb
    induction b using Quotient.inductionOn with
    | _ p => exact div_ne_zero (h0 _) (pow_ne_zero m (hchart p i hb))
  have htrans : ∀ i j b, q b ∈ W.baseSet i → q b ∈ W.baseSet j →
      σ j b = W.coordChange i j (q b) 1 ^ m * σ i b := by
    intro i j b hi hj
    induction b using Quotient.inductionOn with
    | _ p =>
      have hc : W.coordChange i j (q (Quotient.mk _ p)) 1 = p.1.val i / p.1.val j := by
        change (weightOneLineBundle 2).coordChange i j (q (Quotient.mk _ p)) 1 = _
        rw [weightOneLineBundle_coordChange]
        simp [hratio]
      rw [hc]
      change h p.2 / p.1.val j ^ m = (p.1.val i / p.1.val j) ^ m * (h p.2 / p.1.val i ^ m)
      have hei := pow_ne_zero m (hchart p i hi)
      have hej := pow_ne_zero m (hchart p j hj)
      rw [div_pow]
      field_simp
  exact nsmul_firstChernClass_pullback_eq_zero W q m σ hσ hσ0 htrans

/-- The integral first Chern class of the weight-one line bundle on the projective plane, read
with `ULift ℤ` coefficients, is minus its topological first Chern class. -/
private theorem integralFirstChernClass_weightOne_ulift :
    letI := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
      (TauCeti.ComplexProjectiveSpace 2)
    letI := weightOneLineBundle_holomorphic 2
    (HomologicalComplex.homologyMapIso
        (singularCochainULiftIso ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace 2))).1 2).inv.hom
      ((cochainModelComparison ℤ (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) 2).hom
        (integralFirstChernClass 2 (TauCeti.ComplexProjectiveSpace 2)
          (weightOneLineBundle 2).Fiber)) =
      -TauCeti.firstChernClass ℂ (weightOneLineBundle 2).Fiber := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
    (TauCeti.ComplexProjectiveSpace 2)
  have := weightOneLineBundle_holomorphic 2
  have : VectorBundle ℝ ℂ (weightOneLineBundle 2).Fiber :=
    VectorBundle.restrictScalars ℝ ℂ ℂ (weightOneLineBundle 2).Fiber
  have hc1 := complexLineBundleC1_eq_geometricEuler 2 (TauCeti.ComplexProjectiveSpace 2)
    (weightOneLineBundle 2).Fiber
  dsimp only at hc1
  rw [geometricLineEulerClass_def, integralLineFirstChernClass_eq] at hc1
  have hc2 := hc1.trans (congrArg Neg.neg (singularCohomologyULiftEquiv_apply ℤ
    (TopCat.of (TauCeti.ComplexProjectiveSpace 2)) 2 _))
  rw [TauCeti.firstChernClass_eq_lineFirstChernClass (Module.finrank_self ℂ)]
  erw [hc2, map_neg]
  exact congrArg Neg.neg (ConcreteCategory.congr_hom
    (HomologicalComplex.homologyMapIso (singularCochainULiftIso ℤ
      (TopCat.of (TauCeti.ComplexProjectiveSpace 2))).1 2).hom_inv_id _)

/-- A class whose pullback is `m`-torsion has vanishing pullback after changing to
characteristic zero coefficients. -/
private theorem pullback_coefficientChange_neg_eq_zero {X Y : TopCat.{0}} (g : X ⟶ Y)
    (K : Type) [Field K] [CharZero K] {m : ℕ} (hm : m ≠ 0)
    (c : Y.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ (ModuleCat.of ℤ (ULift.{0} ℤ)) 2)
    (hc : m • TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
      (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2 c = 0) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of K K) (k := K) (M := ModuleCat.of K K)
        g 2).hom
      ((HomologicalComplex.homologyMapIso (singularCochainULiftIso K Y).1 2).hom.hom
        (((singularCoefficientChange (Int.castRingHom K) Y).1.2 2).hom (-c))) = 0 := by
  have hulift := (singularCochainULiftIso_naturality K g).2 2
  have hcoeff := (singularCoefficientChange_naturality (Int.castRingHom K) g).2 2
  have h1 := ConcreteCategory.congr_hom hulift
    (((singularCoefficientChange (Int.castRingHom K) Y).1.2 2).hom (-c))
  have h2 := ConcreteCategory.congr_hom hcoeff (-c)
  refine h1.symm.trans ?_
  have h3 : (TopCat.singularCohomologyMap (R := ModuleCat.of K (ULift.{0} K)) (k := K)
        (M := ModuleCat.of K (ULift.{0} K)) g 2).hom
      (((singularCoefficientChange (Int.castRingHom K) Y).1.2 2).hom (-c)) =
      ((singularCoefficientChange (Int.castRingHom K) X).1.2 2).hom
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
          (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom (-c)) := h2.symm
  change (HomologicalComplex.homologyMapIso (singularCochainULiftIso K X).1 2).hom.hom
    ((TopCat.singularCohomologyMap (R := ModuleCat.of K (ULift.{0} K)) (k := K)
        (M := ModuleCat.of K (ULift.{0} K)) g 2).hom
      (((singularCoefficientChange (Int.castRingHom K) Y).1.2 2).hom (-c))) = 0
  rw [h3]
  set z := (TopCat.singularCohomologyMap (R := ModuleCat.of ℤ (ULift.{0} ℤ)) (k := ℤ)
    (M := ModuleCat.of ℤ (ULift.{0} ℤ)) g 2).hom (-c) with hz
  have hmz : m • z = 0 := by
    rw [hz, map_neg, smul_neg, neg_eq_zero]
    exact hc
  have hy1 : m • ((singularCoefficientChange (Int.castRingHom K) X).1.2 2).hom z = 0 := by
    refine (map_nsmul (((singularCoefficientChange (Int.castRingHom K) X).1.2 2).hom) m z).symm.trans ?_
    rw [hmz]
    exact map_zero _
  have hy2 := congrArg (HomologicalComplex.homologyMapIso
    (singularCochainULiftIso K X).1 2).hom.hom hy1
  erw [map_nsmul, map_zero] at hy2
  rw [← Nat.cast_smul_eq_nsmul K] at hy2
  exact (smul_eq_zero.mp hy2).resolve_left (Nat.cast_ne_zero.mpr hm)

/-- A continuous nowhere zero function of positive weight kills the Borel parameter in
characteristic zero. -/
theorem borelLambda_eq_zero_of_pow_weight {V : Type} [TopologicalSpace V] [MulAction ℂˣ V]
    [ContinuousSMul ℂˣ V] {m : ℕ} (hm : 0 < m) (h : C(V, ℂ)) (h0 : ∀ v, h v ≠ 0)
    (heq : ∀ (t : ℂˣ) (v : V), h (t • v) = (t : ℂ) ^ m * h v)
    (K : Type) [Field K] [CharZero K] : borelLambda V K = 0 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (Fin 2 → ℂ)
    (TauCeti.ComplexProjectiveSpace 2)
  have := weightOneLineBundle_holomorphic 2
  have hcomp : (borelLambda V K) 2 = 0 := by
    rw [borelLambda_component_two_eq_general V K, integralFirstChernClass_weightOne_ulift]
    exact pullback_coefficientChange_neg_eq_zero _ K hm.ne' _
      (nsmul_pullback_firstChernClass_weightOne h h0 heq)
  rw [← of_borelLambda_two, hcomp, map_zero]

end HodgeAtoms
