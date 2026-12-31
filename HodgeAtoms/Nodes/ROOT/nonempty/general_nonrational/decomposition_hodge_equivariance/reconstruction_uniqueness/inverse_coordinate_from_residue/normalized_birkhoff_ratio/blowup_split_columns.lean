module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents.api
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.split_curve_class
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
public import HodgeAtoms.Nodes.«def».iritani.descendant_matrix_evaluation.unique
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.split_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.split_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.blowup_curve_finiteness
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open scoped Classical MonObj

open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward
namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The columns of the blowup descendant matrix along a centered even family are the projections
of columns over the split curve lattice, in which a curve class `β` of the blowup has exponent
`(β, 0)` and the exponents of the family are `(0, l)`. The split columns are values of the ordinary
fundamental solution on a cone with finite decompositions; over a base class only finitely many
curve classes of the blowup contribute, uniformly in the exceptional exponent. -/
theorem blowupDescendant_splitColumns
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hc : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I ⟨TauCeti.SplitTorus.groupScheme ℂ (Fin 1),
      projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    {K : Type} [Fintype K] [LinearOrder K] (deg : K → ℤ) (p : K → ZMod 2)
    (e : effectiveNumericalCurveClasses X.structureMap →+ ℝ)
    (b : Module.Basis K ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr hc).over) ℂ))
    (F : K → 𝒮(p,e,LaurentSeries ℂ)) (hF : ∀ i, ((F i).coeff 0).coeff 0 = 0)
    (hdeg : ∀ i, (deg i : ZMod 2) = p i)
    (hb : ∀ i, ∃ (q : ℕ) (x : _), b i = DirectSum.of _ q x ∧ (q : ZMod 2) = p i)
    (hparity : ∀ i d m, ((F i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (he : e = (ampleCurveEnergy X.structureMap ampleX).comp
      (effectiveNumericalCurveClasses X.structureMap).subtype)
    (M : Matrix K K 𝒮(p,e,ℙ)) :
    let Y := smoothCenterBlowupVariety X I r hr hc
    let ex := masterFourierNovikovExponents X I r hr hc g
    let s : ℤ := (if Even r then 1 else 2) * ((r : ℤ) - 1)
    IsDescendantPowerSeriesEvaluation Y b deg p (effectiveNumericalCurveClasses X.structureMap)
      e (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1) F M →
    let NY := oneCycleGroup Y.scheme ⧸
      (⨅ L : InvertibleSheaf Y.scheme, (oneCyclePairing Y.structureMap L).ker)
    let NX := oneCycleGroup X.scheme ⧸
      (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let DY := effectiveNumericalCurveClasses Y.structureMap
    let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
    let τ (l : NX × ℤ) (m : K →₀ ℕ) : H :=
      if h : l.1 ∈ DX then ∑ a, ((((F a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
    ∃ (δ : K → ℕ) (P : NY →+ NX × ℤ) (A : AddSubmonoid ((NY × (NX × ℤ)) × (K →₀ ℕ)))
      (G : K → NY × (NX × ℤ) → (K →₀ ℕ) → ℤ → H),
      (∀ i, ∃ x, b i = DirectSum.of _ (δ i) x) ∧
      (∀ β : DY, P β.val = ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) ∧
      (∀ β : DY, ((β.val, 0), 0) ∈ A) ∧
      (∀ x ∈ A, {fs : List ((NY × (NX × ℤ)) × (K →₀ ℕ)) |
        (∀ y ∈ fs, y ∈ A ∧ y ≠ 0) ∧ fs.sum = x}.Finite) ∧
      (∀ l m, (l, m) ∉ A → (if l.1 = 0 then τ l.2 m else 0) = 0) ∧
      (∀ i, OrdinaryFourierSolutionValue Y deg (fun β => (β.val, 0)) (fun _ => 1)
        (fun l m => if l.1 = 0 then τ l.2 m else 0)
        (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0) (G i)) ∧
      (∀ d m z i, ∃ (T : Set NY) (k₀ : ℤ), T.Finite ∧ ∀ t k,
        G i (t, (d, k) - P t) m z ≠ 0 → t ∈ T ∧ d ∈ DX ∧ k₀ ≤ k) ∧
      ∀ (j : K) (d : NX) (m : K →₀ ℕ) (k z : ℤ), (∑ᶠ t, G j (t, (d, k) - P t) m z) =
        if hd : d ∈ DX then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          (if z ≤ 0 then
            (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨d, hd⟩).coeff m)).coeff k
          else 0)) • b i
        else 0 := by
  intro Y ex s hEval NY NX DX DY H τ
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff] at hEval
  obtain ⟨δ, hδ, hM⟩ := hEval
  haveI : IsProper I.blowUpπ := by
    let := LocallyOfFiniteType.isLocallyNoetherian X.over.hom
    exact Scheme.IdealSheafData.blowUp.isProper_π _
  haveI : IsProper (Over.mk (I.blowUpπ ≫ X.over.hom)).hom :=
    inferInstanceAs (IsProper (I.blowUpπ ≫ X.over.hom))
  haveI : IsProper Y.structureMap := inferInstanceAs (IsProper Y.over.hom)
  let ampleY : AmpleRealDivisorClass Y.scheme :=
    Classical.choice (smoothProjectiveComplexVariety_exists_ample Y)
  have hEX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hEXt := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite Y.structureMap ampleY
  let eXt : DY →+ ℝ := (ampleCurveEnergy Y.structureMap ampleY).comp DY.subtype
  have hEX_pos : ∀ x : DX, x ≠ 0 → 0 < e x := by
    rw [he]
    exact hEX.1
  have hEX_fin : ∀ B : ℝ, {x : DX | e x < B}.Finite := by
    rw [he]
    exact hEX.2
  let push := properNumericalCurvePushforward I.blowUpπ
    (rfl : I.blowUpπ ≫ X.structureMap = I.blowUpπ ≫ X.over.hom)
  let exceptional : NY →+ ℤ := degreeOnNumericalQuotient (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
    g.ordinaryCartier.toInvertibleSheaf.dual
  let P : NY →+ NX × ℤ :=
    { toFun := fun n => (push n, s * exceptional n)
      map_zero' := by
        show (push 0, s * exceptional 0) = (0, 0)
        rw [map_zero, map_zero, mul_zero]
      map_add' := fun a b => by
        show (push (a + b), s * exceptional (a + b)) =
          (push a + push b, s * exceptional a + s * exceptional b)
        have h1 : push (a + b) = push a + push b := map_add push a b
        have h2 : exceptional (a + b) = exceptional a + exceptional b := map_add exceptional a b
        rw [h1, h2, mul_add] }
  have hP2 : ∀ β : DY, P β.val = ((ex.2.1 β).1, s * (ex.2.1 β).2 2) := by
    intro β
    have hba := masterFourierNovikovExponents_blowup_apply X I r hr hc g β
    dsimp only at hba
    have h1 := congrArg Prod.fst hba
    have h3 : ((masterFourierNovikovExponents X I r hr hc g).2.1 β).2 2 =
        degreeOnNumericalQuotient (Over.mk (I.blowUpπ ≫ X.over.hom)).hom
          g.ordinaryCartier.toInvertibleSheaf.dual β.val := by
      have h2 := congrArg Prod.snd hba
      simpa using congrFun h2 2
    rw [show (ex.2.1 β) = (masterFourierNovikovExponents X I r hr hc g).2.1 β from rfl]
    rw [h1, h3]
    rfl
  let c₀ : DX × (K →₀ ℕ) → ℕ := fun x =>
    if x = (0, 0) then 0
    else Finset.univ.sup fun a : K => (-((((F a).coeff x.1).coeff x.2).order)).toNat
  have hc₀0 : c₀ (0, 0) = 0 := by simp [c₀]
  have hbulk_D : ∀ (d : NX) (k : ℤ) (m : K →₀ ℕ), d ∉ DX → τ (d, k) m = 0 := by
    intro d k m hd
    exact dite_eq_right hd
  have hbulk_0 : ∀ k : ℤ, τ (0, k) 0 = 0 := by
    intro k
    dsimp only [τ]
    rw [dite_eq_left DX.zero_mem]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ((F a).coeff ⟨0, DX.zero_mem⟩).coeff 0 = 0 := hF a
    show ((((F a).coeff ⟨0, DX.zero_mem⟩).coeff 0).coeff k) • b a = 0
    rw [h0]
    simp
  have hbulk_k : ∀ (d : DX) (k : ℤ) (m : K →₀ ℕ), k < -(c₀ (d, m) : ℤ) → τ (d.1, k) m = 0 := by
    intro d k m hk
    by_cases hdm : (d, m) = (0, 0)
    · have hd0 : d.1 = 0 := congrArg (fun x : DX × (K →₀ ℕ) => x.1.1) hdm
      have hm0 : m = 0 := congrArg Prod.snd hdm
      rw [hd0, hm0]
      exact hbulk_0 k
    · dsimp only [τ]
      rw [dite_eq_left d.2]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsup : (-((((F a).coeff d).coeff m).order)).toNat ≤ c₀ (d, m) := by
        dsimp only [c₀]
        rw [ite_eq_right hdm]
        exact Finset.le_sup (f := fun i : K => (-((((F i).coeff d).coeff m).order)).toNat)
          (Finset.mem_univ a)
      have hlt_ord : k < (((F a).coeff d).coeff m).order := by
        have hsupZ : ((-((((F a).coeff d).coeff m).order)).toNat : ℤ) ≤ (c₀ (d, m) : ℤ) := by
          exact_mod_cast hsup
        omega
      have hc0 : (((F a).coeff d).coeff m).coeff k = 0 := by
        by_contra hne
        exact not_le_of_gt hlt_ord (HahnSeries.order_le_of_coeff_ne_zero hne)
      rw [hc0, zero_smul]
  have hint_odd_zmod : ∀ x : ℤ, Odd x ↔ (x : ZMod 2) = 1 := by
    intro x
    rw [Int.odd_iff]
    have h2 : (2 : ZMod 2) = 0 := rfl
    have hdiv : (x : ZMod 2) = ((x % 2 : ℤ) : ZMod 2) := by
      have hq : x = 2 * (x / 2) + x % 2 := by omega
      conv_lhs => rw [hq]
      push_cast
      rw [h2, zero_mul, zero_add]
    rw [hdiv]
    rcases Int.emod_two_eq_zero_or_one x with h0 | h1
    · rw [h0]; simp
    · rw [h1]; simp
  have hnat_odd_zmod : ∀ n : ℕ, Odd n ↔ (n : ZMod 2) = 1 := by
    intro n
    rw [← Int.odd_natCast, hint_odd_zmod]
    simp
  have hsum_mod : ∀ m : K →₀ ℕ,
      (((m.sum fun j k => (k : ℤ) * deg j) : ℤ) : ZMod 2) = (TauCeti.oddDegree p m : ZMod 2) := by
    intro m
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m₁ m₂ h₁ h₂ =>
        rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring),
          map_add, Int.cast_add, Nat.cast_add, h₁, h₂]
    | single j k =>
        rw [Finsupp.sum_single_index (by simp), TauCeti.oddDegree_single]
        push_cast
        rw [hdeg j]
        have hpj : p j = 0 ∨ p j = 1 := by
          generalize p j = t
          decide +revert
        rcases hpj with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
  have hparityτ : ∀ l m (n : ℕ), (τ l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro l m n hn
    by_cases hl : l.1 ∈ DX
    · dsimp only [τ] at hn
      rw [dite_eq_left hl] at hn
      have hex_a : ∃ a : K,
          ((((F a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) ≠ 0 ∧ (b a) n ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hn
        have hsum_zero : ∀ s : Finset K,
            (∑ a ∈ s, ((((F a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • b a) n = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, DirectSum.add_apply, DirectSum.smul_apply, ih, add_zero]
              by_cases hc : ((((F a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) = 0
              · rw [hc, zero_smul]
              · rw [hall a hc, smul_zero]
        exact hsum_zero Finset.univ
      obtain ⟨a, hca, hba⟩ := hex_a
      have hua_ne : ((F a).coeff ⟨l.1, hl⟩).coeff m ≠ 0 := by
        intro h0
        apply hca
        rw [h0]
        simp
      have hp_eq : (TauCeti.oddDegree p m : ZMod 2) = p a := hparity a ⟨l.1, hl⟩ m hua_ne
      obtain ⟨q, x, hxa, hq2⟩ := hb a
      have hn_eq : n = q := by
        by_contra hne
        apply hba
        rw [hxa]
        simp only [DirectSum.of, DFinsupp.singleAddHom]
        exact DFinsupp.single_eq_of_ne hne
      rw [hnat_odd_zmod n, hint_odd_zmod, hsum_mod m, hp_eq, hn_eq, hq2]
    · exact absurd (show (τ l m) n = 0 by simp [τ, hl]) hn
  obtain ⟨A, hA4, hA3, hA5'⟩ :=
    split_curve_support_cone DY eXt hEXt.1 hEXt.2 DX e hEX_pos hEX_fin c₀ hc₀0
  have hA3' : ∀ β : DY, ((β.val, (0 : NX × ℤ)), (0 : K →₀ ℕ)) ∈ A :=
    fun β => hA3 β.val β.property
  have hA5 : ∀ l m, (l, m) ∉ A → (if l.1 = 0 then τ l.2 m else 0) = 0 := by
    intro l m hnot
    obtain ⟨u, l'⟩ := l
    obtain ⟨d, k⟩ := l'
    dsimp only
    by_cases hu : u = 0
    · subst hu
      rw [if_pos rfl]
      by_cases hd : d ∈ DX
      · by_cases hk : k < -(c₀ (⟨d, hd⟩, m) : ℤ)
        · exact hbulk_k ⟨d, hd⟩ k m hk
        · exact absurd (hA5' ⟨d, hd⟩ k m (not_lt.mp hk)) hnot
      · exact hbulk_D d k m hd
    · rw [if_neg hu]
  by_cases hKne : Nonempty K
  · haveI := hKne
    have hPβ : ∀ β : DY, (P β.val).1 ∈ DX := by
      intro β
      rw [hP2 β]
      exact masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr hc g β
    have hprimed : ∀ j : K, ∃ (C : DX × (K →₀ ℕ) → ℕ)
        (out' : (NY × (NX × ℤ)) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ),
        OrdinaryFourierSolutionValue Y deg (fun β : DY => (β.val, (0 : NX × ℤ))) (fun _ => 1)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0)) (τ q.2 n) 0)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0))
          (@ite _ (q.2 = 0 ∧ n = 0) (Classical.propDecidable (q.2 = 0 ∧ n = 0))
            (Polynomial.C (b j)) 0) 0) out' ∧
        ∀ u d k m z, out' (u, (d, k)) m z ≠ 0 →
          u ∈ DY ∧ ∃ hd : d ∈ DX, -(C (⟨d, hd⟩, m) : ℤ) ≤ k := by
      intro j
      exact ordinaryFourierSolutionValue_splitCurveClass_exists Y DY eXt hEXt.1 hEXt.2
        DX e hEX_pos hEX_fin deg Subtype.val Subtype.val_injective (fun β => β.2) (fun _ => 1)
        τ (fun l m => @ite _ (l = 0 ∧ m = 0) (Classical.propDecidable _)
          (Polynomial.C (b j)) 0) c₀ hc₀0
        hbulk_D hbulk_k (hbulk_0 0)
        (fun d k m hd => by
          refine ite_eq_right fun h => hd ?_
          have h1 : d = 0 := congrArg Prod.fst h.1
          rw [h1]
          exact DX.zero_mem)
        (fun d k m hk => by
          refine ite_eq_right fun h => ?_
          have hd0 : d = 0 := Subtype.ext (congrArg Prod.fst h.1)
          have hk0 : k = 0 := congrArg Prod.snd h.1
          have hm0 : m = 0 := h.2
          have hdm : (d, m) = (0, 0) := Prod.ext hd0 hm0
          rw [hdm, hc₀0, hk0] at hk
          omega)
        hparityτ
    choose C out' hout' hsupp' using hprimed
    have hv_eq : ∀ j : K,
        (fun (q : NY × (NX × ℤ)) (n : K →₀ ℕ) =>
          @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0))
            (@ite _ (q.2 = 0 ∧ n = 0) (Classical.propDecidable (q.2 = 0 ∧ n = 0))
              (Polynomial.C (b j)) 0) 0) =
        fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0 := by
      intro j
      funext q m₀
      rcases q with ⟨u, ⟨d, k⟩⟩
      dsimp only
      by_cases hu : u = 0
      · subst hu
        by_cases hd : d = 0
        · subst hd
          by_cases hk : k = 0
          · subst hk
            by_cases hm : m₀ = 0
            · subst hm; simp
            · simp [hm]
          · simp [hk]
        · simp [hd]
      · simp [hu]
    have hv_τ : ∀ j : K,
        (fun (q : NY × (NX × ℤ)) (n : K →₀ ℕ) =>
          @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0)) (τ q.2 n) 0) =
        fun (l : NY × (NX × ℤ)) (m : K →₀ ℕ) => if l.1 = 0 then τ l.2 m else 0 := by
      intro j
      funext q m₀
      rcases q with ⟨u, ⟨d, k⟩⟩
      dsimp only
      by_cases hu : u = 0
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu]
    refine ⟨δ, P, A, out', hδ, hP2, hA3', hA4, hA5, ?_, ?_, ?_⟩
    · intro i
      have h6 := hout' i
      rw [hv_τ i, hv_eq i] at h6
      exact h6
    · intro d m z i
      obtain ⟨N₀, b₀, deg₀, _, _, _, hb₀⟩ := exists_homogeneousBasis_with_one Y
      have hfin : ∀ B cor, OrdinaryFundamentalSolutionInputs Y B cor →
          {β : DY | ∃ k k' a l₀ factors,
            ordinaryFourierSolutionRawTerm deg (fun β : DY => P β.val) (fun _ => 1)
              b₀ deg₀ B cor τ (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0) (d, k)
              m z (β, k', a, l₀, factors) ≠ 0}.Finite := by
        intro B cor hIn
        have hSβ := blowup_rawTerm_curveClass_finite X I r hr hc g ampleX deg s (fun _ => 1)
          B cor hIn b₀ deg₀ hb₀ τ hbulk_D hbulk_0 (b i) d m z
        refine hSβ.subset ?_
        rintro β ⟨k, k', a, l₀, factors, hne⟩
        have hf : (fun β : DY => P β.val) = fun β : DY => ((ex.2.1 β).1, s * (ex.2.1 β).2 2) :=
          funext fun β => hP2 β
        exact ⟨k, k', a, l₀, factors, fun h0 => hne (by rwa [← hf] at h0)⟩
      obtain ⟨B₀, cor₀, hIn, ht⟩ :=
        (ordinaryFourierSolutionValue_def_rawTerm Y deg
          (fun β : DY => (β.val, (0 : NX × ℤ))) (fun _ => 1)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0)) (τ q.2 n) 0)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable (q.1 = 0))
            (@ite _ (q.2 = 0 ∧ n = 0) (Classical.propDecidable (q.2 = 0 ∧ n = 0))
              (Polynomial.C (b i)) 0) 0)
          (out' i)).mp (hout' i)
      have hSβ := hfin B₀ cor₀ hIn
      let Sβ : Finset DY := hSβ.toFinset
      let lb : DY → ℤ := fun β =>
        if hsub : d - (P β.val).1 ∈ DX then
          (P β.val).2 - (C i (⟨d - (P β.val).1, hsub⟩, m) : ℤ) else 0
      let k₀ : ℤ := -((Sβ.sup fun β => (-lb β).toNat : ℕ) : ℤ)
      refine ⟨Subtype.val '' (↑Sβ : Set DY), k₀, Sβ.finite_toSet.image _, ?_⟩
      intro t k htne
      obtain ⟨htmem, hsub, hk⟩ := hsupp' i t (d - (P t).1) (k - (P t).2) m z htne
      let β : DY := ⟨t, htmem⟩
      have hβ : β ∈ Sβ := by
        by_contra hβ
        apply htne
        change out' i (β.1, (d, k) - P β.val) m z = 0
        rw [(ht N₀ b₀ deg₀ hb₀ (β.1, (d, k) - P β.val) m z).2]
        refine finsum_eq_zero_of_forall_eq_zero fun t' => ?_
        by_contra hne'
        have hnot : ¬ (t'.1.1 ≠ β.1 ∨ t'.2.2.2.1.1.1 ≠ 0 ∨ ∃ x ∈ t'.2.2.2.2, x.2.1.1 ≠ 0) := by
          intro hbad
          refine hne' ?_
          convert ordinaryFourierSolutionRawTerm_splitCurveClass_eq_zero deg Subtype.val
            (fun _ => 1) b₀ deg₀ B₀ cor₀ τ
            (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0)
            β.1 ((d, k) - P β.val) m z t' hbad
        push Not at hnot
        obtain ⟨h1, h2, h3⟩ := hnot
        have hd_eq : t'.1 = β := Subtype.ext h1
        rcases t' with ⟨d', k', a', ⟨⟨μ₀, l₀⟩, m₀⟩, factors'⟩
        dsimp only at hd_eq h2 h3
        subst hd_eq
        subst h2
        let factors := factors'.map fun x => (x.1, (x.2.1.2, x.2.2))
        have hfac_eq : factors' = factors.map fun x => (x.1, (((0 : NY), x.2.1), x.2.2)) := by
          dsimp only [factors]
          rw [List.map_map]
          conv_lhs => rw [← List.map_id factors']
          refine (List.map_congr_left fun x hx => ?_).symm
          rcases x with ⟨i', ⟨μx, lx⟩, mx⟩
          have hμx : μx = 0 := h3 (i', (μx, lx), mx) hx
          subst hμx
          rfl
        rw [hfac_eq] at hne'
        have hap := ordinaryFourierSolutionRawTerm_splitCurveClass_apply deg (fun β : DY => P β.val)
          Subtype.val (fun _ => 1) b₀ deg₀ B₀ cor₀ τ
          (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b i) else 0)
          (d, k) m z β k' a' l₀ m₀ factors
        apply hβ
        rw [Set.Finite.mem_toFinset]
        refine ⟨k, k', a', (l₀, m₀), factors, fun h0 => hne' ?_⟩
        convert hap.trans h0
      refine ⟨⟨β, hβ, rfl⟩, ?_, ?_⟩
      · have hp : (P t).1 ∈ DX := hPβ β
        simpa only [sub_add_cancel] using DX.add_mem hsub hp
      · have hle : lb β ≤ k := by
          have hkβ : -(C i (⟨d - (P β.val).1, hsub⟩, m) : ℤ) ≤ k - (P β.val).2 := hk
          change (if h : d - (P β.val).1 ∈ DX then
            (P β.val).2 - (C i (⟨d - (P β.val).1, h⟩, m) : ℤ) else 0) ≤ k
          rw [dite_eq_left hsub]
          omega
        have hsup : (-lb β).toNat ≤ Sβ.sup fun β => (-lb β).toNat :=
          Finset.le_sup (f := fun β => (-lb β).toNat) hβ
        unfold k₀
        omega
    · intro j d m k z
      have hbridge : (∑ᶠ t : NY, out' j (t, (d, k) - P t) m z) =
          ∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap,
            out' j (β.1, (d, k) - P β.val) m z := by
        classical
        set g : NY → H := fun t => out' j (t, (d, k) - P t) m z with hg
        have hvanish : ∀ t : NY, t ∉ DY → g t = 0 := by
          intro t hnt
          by_contra hne
          apply hnt
          exact (hsupp' j t (d - (P t).1) (k - (P t).2) m z hne).1
        have h1 : (∑ᶠ t : NY, g t) = ∑ᶠ (t : NY) (_ : t ∈ (↑DY : Set NY)), g t := by
          rw [finsum_mem_def]
          refine finsum_congr fun t => ?_
          by_cases h : t ∈ DY
          · exact (Set.indicator_of_mem (show t ∈ (↑DY : Set NY) from h) g).symm
          · rw [Set.indicator_of_notMem (show t ∉ (↑DY : Set NY) from h)]; exact hvanish t h
        have h2 : (∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap,
              out' j (β.1, (d, k) - P β.val) m z) =
            ∑ᶠ (t : NY) (_ : t ∈ (↑DY : Set NY)), g t := by
          have h := finsum_set_coe_eq_finsum_mem (↑DY : Set NY) (f := g)
          have hL : (∑ᶠ β : (↑DY : Set NY), g β.1) =
              ∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap, g β.1 := rfl
          exact hL.symm.trans h
        exact h1.trans h2.symm
      rw [hbridge]
      have hn_sum : (∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap,
            out' j (β.1, (d, k) - P β.val) m z) =
          ∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap,
            out' j (β.1, (d, k) - (((ex.2.1 β).1, s * (ex.2.1 β).2 2) : NX × ℤ)) m z := by
        refine finsum_congr fun β => ?_
        rw [hP2 β]
      rw [hn_sum]
      have hout_split : OrdinaryFourierSolutionValue Y deg
          (fun β : effectiveNumericalCurveClasses Y.structureMap =>
            ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) (fun _ => 1) τ
          (fun l m => @ite _ (l = 0 ∧ m = 0) (Classical.propDecidable (l = 0 ∧ m = 0))
            (Polynomial.C (b j)) 0)
          (fun l m z => ∑ᶠ β : effectiveNumericalCurveClasses Y.structureMap,
            out' j (β.1, l - ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) m z) :=
        ordinaryFourierSolutionValue_of_splitCurveClass Y deg
          (fun β : effectiveNumericalCurveClasses Y.structureMap =>
            ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) Subtype.val Subtype.val_injective
          (fun _ => 1) τ
          (fun l m => @ite _ (l = 0 ∧ m = 0) (Classical.propDecidable (l = 0 ∧ m = 0))
            (Polynomial.C (b j)) 0)
          (out' j) (hout' j) (by
            intro B cor hIn N bK degK hbK l m₀ z₀
            rcases l with ⟨l1, l2⟩
            have hfin_all := blowup_rawTerm_curveClass_finite X I r hr hc g ampleX deg s
              (fun _ => 1) B cor hIn bK degK hbK τ hbulk_D hbulk_0 (b j) l1 m₀ z₀
            refine hfin_all.subset ?_
            rintro β ⟨k', a, vIndex, factors, hne⟩
            refine ⟨l2, k', a, vIndex, factors, fun h0 => hne ?_⟩
            rw [← h0]
            congr 1
            funext l' m'
            split_ifs <;> rfl)
      obtain ⟨B, cor, hin, hval⟩ :=
        (ordinaryFourierSolutionValue_def_rawTerm Y deg
          (fun β : effectiveNumericalCurveClasses Y.structureMap =>
            ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) (fun _ => 1) _ _ _).mp (hM j)
      obtain ⟨B', cor', hin', hval'⟩ :=
        (ordinaryFourierSolutionValue_def_rawTerm Y deg
          (fun β : effectiveNumericalCurveClasses Y.structureMap =>
            ((ex.2.1 β).1, s * (ex.2.1 β).2 2)) (fun _ => 1) _ _ _).mp hout_split
      obtain ⟨hB, hcor⟩ := ordinaryFundamentalSolutionInputs_unique Y B B' cor cor' hin hin'
      subst hB
      subst hcor
      have hb : ∀ a, ∃ c, (b.reindex (Fintype.equivFin K)) a =
          DirectSum.of _ (δ ((Fintype.equivFin K).symm a)) c := fun a => by
        rw [Module.Basis.reindex_apply]
        exact hδ _
      have heq' := (hval' _ (b.reindex (Fintype.equivFin K)) _ hb (d, k) m z).2
      have heq := (hval _ (b.reindex (Fintype.equivFin K)) _ hb (d, k) m z).2
      rw [heq']
      exact (finsum_congr fun t => by
        congr 1
        funext l' m'
        split_ifs <;> rfl).trans heq.symm
  · haveI hE := not_nonempty_iff.mp hKne
    exact ⟨δ, P, A, fun _ _ _ _ => 0, hδ, hP2, hA3', hA4, hA5,
      fun i => (hE.false i).elim, fun d m z i => (hE.false i).elim,
      fun j d m k z => (hE.false j).elim⟩

end HodgeAtoms
