module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.finsum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.linear
import HodgeAtoms.Nodes.«def».iritani.master_fourier_source_filtration.base_map_sub
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.origin_coeff

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open scoped Classical MonObj

namespace HodgeAtoms

set_option quotPrecheck false
local notation "ℙ" => PowerSeries (LaurentSeries ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The specialization of a centered blowup descendant matrix commutes with
the constant matrix of cup product by a divisor pulled back from the base. -/
theorem normalizedBlowupOrigin_cup_comm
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
    (M : Matrix K K 𝒮(p,e,ℙ)) :
    let Y := smoothCenterBlowupVariety X I r hr hc
    let ex := masterFourierNovikovExponents X I r hr hc g
    let s : ℤ := (if Even r then 1 else 2) * ((r : ℤ) - 1)
    IsDescendantPowerSeriesEvaluation Y b deg p (effectiveNumericalCurveClasses X.structureMap)
      e (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1) F M →
    ∀ (ξ : (TopCat.of (ComplexPoint X.over)).singularCohomology
      (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) 2),
    let φ : Y.over ⟶ X.over := Over.homMk I.blowUpπ rfl
    let c := ordinaryCohomologyPullback ℂ (Point.continuousMap φ) (DirectSum.of _ 2 ξ)
    let embed (a : ℙ) : 𝒮(p,e,ℙ) :=
      TauCeti.NovikovSeries.single 0 (TauCeti.SuperMvPowerSeries.C p (AlgHom.id ℙ ℙ) a)
    let origin (x : 𝒮(p,e,ℙ)) := embed ((x.coeff 0).coeff 0)
    let cup := Matrix.of fun i j => embed (PowerSeries.C (HahnSeries.C (b.repr (c * b j) i)))
    cup * M.map origin = M.map origin * cup := by
  intro Y ex s hM ξ φ c embed origin cup
  let H := OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ
  let N := oneCycleGroup X.scheme ⧸ (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
  let D := effectiveNumericalCurveClasses X.structureMap
  let expo : effectiveNumericalCurveClasses Y.structureMap → N × ℤ :=
    fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)
  let τ (l : N × ℤ) (m : K →₀ ℕ) : H :=
    if h : l.1 ∈ D then ∑ a, ((((F a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  have hs : s = (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) := by
    rw [ramificationIndex_natCast]
    by_cases he : Even (r : ℤ)
    · have hn : Even r := by exact_mod_cast he
      simp [s, he, hn]
    · have hn : ¬ Even r := fun h => he (by exact_mod_cast h)
      simp [s, he, hn]
  have ht : ∀ q m, τ q m ≠ 0 → q.1 ∈ D := by
    intro q m h
    by_contra hn
    exact h (dif_neg hn)
  have ht0 : ∀ k : ℤ, τ (0, k) 0 = 0 := by
    intro k
    simp only [τ, dif_pos D.zero_mem]
    refine Finset.sum_eq_zero fun a _ => ?_
    change ((((F a).coeff 0).coeff 0).coeff k) • b a = 0
    rw [hF, HahnSeries.coeff_zero, zero_smul]
  have hf := (isDescendantPowerSeriesEvaluation_iff Y b deg p D e expo (fun _ => 1) F M).mp hM
  rw [isDescendantCoefficientFamily_iff] at hf
  obtain ⟨δ, -, hcols⟩ := hf
  let inp (x : H) (l : N × ℤ) (m : K →₀ ℕ) : Polynomial H :=
    if l = 0 ∧ m = 0 then Polynomial.C x else 0
  let out (j : K) (l : N × ℤ) (m : K →₀ ℕ) (z : ℤ) : H :=
    if h : l.1 ∈ D then ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
      (if z ≤ 0 then (PowerSeries.coeff (-z).toNat
        (((M i j).coeff ⟨l.1,h⟩).coeff m)).coeff l.2 else 0)) • b i else 0
  have ho (j : K) : OrdinaryFourierSolutionValue Y deg expo (fun _ => 1) τ (inp (b j)) (out j) :=
    by
      convert hcols j using 1
      all_goals
        funext l m
        try funext z
        dsimp only [τ, inp, out]
        split <;> rename_i hcase <;> simp only [hcase, ↓reduceDIte, ↓reduceIte]
  let cc (i j : K) := b.repr (c * b j) i
  refine rpow_origin_comm_of_coeff p e M cc ?_
  intro i j n k
  letI : Nonempty K := ⟨i⟩
  let v (t : K) := cc t j • inp (b t)
  let w (t : K) := cc t j • out t
  have hv (t : K) : OrdinaryFourierSolutionValue Y deg expo (fun _ => 1) τ (v t) (w t) :=
    ordinaryFourierSolutionValue_smul Y deg expo (fun _ => 1) τ (cc t j) (ho t)
  have hsum := ordinaryFourierSolutionValue_finsum Y deg expo (fun _ => 1) τ v w hv
    (fun _ _ => Set.finite_univ.subset (Set.subset_univ _))
    (fun _ _ => Set.finite_univ.subset (Set.subset_univ _))
  have hin : (fun l m => ∑ᶠ t, v t l m) = inp (c * b j) := by
    funext l m
    rw [finsum_eq_sum_of_fintype]
    by_cases hl : l = 0 ∧ m = 0
    · simp only [v, Pi.smul_apply, inp, if_pos hl, Polynomial.smul_C, ← map_sum, cc,
        b.sum_repr]
    · simp [v, inp, hl]
  rw [hin] at hsum
  have hb := birkhoffReferenceNovikovCommutation X I r hr hc g deg τ ht ht0 ξ (b j)
  have hex : expo = fun d => ((ex.2.1 d).1,
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) * (ex.2.1 d).2 2) := by
    funext d
    simp only [expo, hs]
  have hj := ho j
  rw [hex] at hj hsum
  have hcol : (∑ᶠ t, w t (0,k) 0 (-(n : ℤ))) = c * out j (0,k) 0 (-(n : ℤ)) :=
    hb _ _ hj hsum k (-(n : ℤ))
  let a (u t : K) := (PowerSeries.coeff n (((M u t).coeff 0).coeff 0)).coeff k
  have hout (t : K) : out t (0,k) 0 (-(n : ℤ)) = ∑ u, a u t • b u := by
    simp only [out, dif_pos D.zero_mem, map_zero, zero_mul, pow_zero, one_mul,
      if_pos (neg_nonpos.mpr (Int.natCast_nonneg n)), neg_neg, Int.toNat_natCast]
    rfl
  rw [finsum_eq_sum_of_fintype] at hcol
  simp only [w, Pi.smul_apply, hout, Finset.mul_sum, mul_smul_comm] at hcol
  have hrepr (t : K) : b.repr (∑ u, a u t • b u) i = a i t := by
    rw [map_sum, Finset.sum_apply', Finset.sum_eq_single i]
    · simp [map_smul, Module.Basis.repr_self]
    · intro u _ hu
      simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply, hu]
    · simp
  have heq := congrArg (fun x : H => b.repr x i) hcol
  rw [map_sum, Finset.sum_apply', map_sum, Finset.sum_apply'] at heq
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hrepr] at heq
  exact heq
end HodgeAtoms
