module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_novikov_exponents
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import HodgeAtoms.Nodes.«def».iritani.descendant_power_series_evaluation.api
import HodgeAtoms.Nodes.«def».iritani.descendant_coefficient_family.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.raw_term.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.split_curve_class
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_value.cone_existence
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.ample
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_basis_one
import HodgeAtoms.Nodes.«def».iritani.divisor_shifted_fourier_solution_value.uniqueness
import HodgeAtoms.Nodes.«def».iritani.finite_slice_kirwan_classes.degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.fundamental_solution.ordinary_fs_inputs_exist
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.blowup_ample_energy_pos_and_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.reference_novikov_commutation.blowup_exponent_effective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.descendant_ratio_unit_expansion.blowup_curve_finiteness
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical DirectSum BigOperators
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))
local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- Packing a basis-indexed family of `OrdinaryFourierSolutionValue` outputs whose `k`-support is
bounded below for each `(j, d, m, n)` into a matrix satisfying `IsDescendantPowerSeriesEvaluation`. -/
theorem isDescendantPowerSeriesEvaluation_of_solutionValues
    {J K Λ : Type} [Fintype J] [LinearOrder K] [AddCommGroup Λ]
    (Y : SmoothProjectiveComplexVariety)
    (b : Module.Basis J ℂ (OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ))
    (δ : J → ℕ) (hb : ∀ a, ∃ x, b a = DirectSum.of _ (δ a) x)
    (degree : K → ℤ) (p : K → ZMod 2)
    (hdeg_par : ∀ a : K, Odd (degree a) ↔ p a = 1)
    (D : AddSubmonoid Λ) (energy : D →+ ℝ)
    (he_fin : ∀ B : ℝ, {d : D | energy d < B}.Finite)
    (exponent : effectiveNumericalCurveClasses Y.structureMap → Λ × ℤ)
    (hexp_D : ∀ β, (exponent β).1 ∈ D)
    (character : effectiveNumericalCurveClasses Y.structureMap → ℂ)
    (u : J → TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p (AlgHom.id (LaurentSeries ℂ) (LaurentSeries ℂ)))
      D energy)
    (out : J → (Λ × ℤ) → (K →₀ ℕ) → ℤ → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ)
    (hout : ∀ j : J, OrdinaryFourierSolutionValue Y degree exponent character
      (fun l m => if h : l.1 ∈ D then
        ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0)
      (fun l m => if l = 0 ∧ m = 0 then Polynomial.C (b j) else 0) (out j))
    (hbound : ∀ (j : J) (d : D) (m : K →₀ ℕ) (n : ℕ),
      ∃ k₀ : ℤ, ∀ k < k₀, out j (d.1, k) m (-(n : ℤ)) = 0) :
    ∃ M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))))
      D energy),
      IsDescendantPowerSeriesEvaluation Y b degree p D energy exponent character u M := by
  let bulk : (Λ × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Y.over) ℂ :=
    fun l m => if h : l.1 ∈ D then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • b a else 0
  obtain ⟨N₀, b₀, deg₀, _, _, _, hb₀⟩ := exists_homogeneousBasis_with_one Y
  have hout_pos : ∀ (j : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ), 0 < z → out j l m z = 0 := by
    intro j l m z hz
    obtain ⟨B, cor, -, hterms⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Y degree exponent character bulk
        (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (b j) else 0) (out j)).mp (hout j)
    rw [(hterms N₀ b₀ deg₀ hb₀ l m z).2]
    refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    rcases t with ⟨d, k, a, ⟨l₀, m₀⟩, factors⟩
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    by_cases hkz : (k : ℤ) < z
    · exact ite_eq_left (Or.inr (Or.inr (Or.inl hkz)))
    · have hk0 : k ≠ 0 := by omega
      have hvc : ((if l₀ = 0 ∧ m₀ = 0 then Polynomial.C (b j) else 0).coeff k) = 0 := by
        split_ifs
        · rw [Polynomial.coeff_C, ite_eq_right hk0]
        · exact Polynomial.coeff_zero k
      by_cases hg : exponent d + (((l₀, m₀) :: factors.map Prod.snd).map Prod.fst).sum ≠ l ∨
          (((l₀, m₀) :: factors.map Prod.snd).map Prod.snd).sum ≠ m ∨ (k : ℤ) < z ∨
          ¬ (factors.map Prod.fst).Pairwise (· ≤ ·) ∨ (∃ j, Odd (degree j) ∧ 1 < m j)
      · exact ite_eq_left hg
      · rw [ite_eq_right hg, hvc]
        simp
  have hout_not_sqfree : ∀ (j : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ),
      ¬ TauCeti.OddSquarefree p m → out j l m z = 0 := by
    intro j l m z hnot
    obtain ⟨B, cor, -, hterms⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Y degree exponent character bulk
        (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (b j) else 0) (out j)).mp (hout j)
    rw [(hterms N₀ b₀ deg₀ hb₀ l m z).2]
    have hex : ∃ a : K, Odd (degree a) ∧ 1 < m a := by
      rw [TauCeti.oddSquarefree_iff] at hnot
      push Not at hnot
      obtain ⟨a, hpa, hgt⟩ := hnot
      exact ⟨a, (hdeg_par a).mpr hpa, hgt⟩
    refine finsum_eq_zero_of_forall_eq_zero fun t => ?_
    rcases t with ⟨d, k, a, ⟨l₀, m₀⟩, factors⟩
    rw [ordinaryFourierSolutionRawTerm_def]
    dsimp only
    exact ite_eq_left (Or.inr (Or.inr (Or.inr (Or.inr hex))))
  have hout_notD : ∀ (j : J) (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ), l.1 ∉ D → out j l m z = 0 := by
    intro j l m z hl
    let C : AddSubmonoid (Λ × ℤ) := D.prod ⊤
    exact ordinaryFourierSolutionValue_eq_zero_of_not_mem Y degree C exponent
      (fun β => ⟨hexp_D β, trivial⟩) character bulk
      (fun l' m' hl' => by
        have h1 : l'.1 ∉ D := fun h => hl' ⟨h, trivial⟩
        exact dite_eq_right h1)
      (fun l' m' => if l' = 0 ∧ m' = 0 then Polynomial.C (b j) else 0)
      (fun l' m' hl' => by
        have hne : ¬ (l' = 0 ∧ m' = 0) := fun h => hl' (by rw [h.1]; exact C.zero_mem)
        exact ite_eq_right hne)
      (out j) (hout j) l m z (fun h => hl h.1)
  let laurent (i j : J) (d : D) (m : K →₀ ℕ) (n : ℕ) : LaurentSeries ℂ :=
    { coeff := fun k => (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
        b.repr (out j (d.1, k) m (-(n : ℤ))) i
      isPWO_support' := by
        obtain ⟨k₀, hk₀⟩ := hbound j d m n
        refine (BddBelow.isWF ⟨k₀, fun k hk => ?_⟩).isPWO
        by_contra hlt
        push Not at hlt
        exact hk (by simp [hk₀ k hlt]) }
  let ps (i j : J) (d : D) (m : K →₀ ℕ) : PowerSeries (LaurentSeries ℂ) :=
    PowerSeries.mk (laurent i j d m)
  let smv (i j : J) (d : D) :
      TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))) :=
    { coeff := ps i j d
      coeff_eq_zero_of_not_oddSquarefree := fun {m} hnot => by
        refine PowerSeries.ext fun n => ?_
        rw [PowerSeries.coeff_mk, map_zero]
        refine HahnSeries.ext (funext fun k => ?_)
        change (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
          b.repr (out j (d.1, k) m (-(n : ℤ))) i = 0
        rw [hout_not_sqfree j (d.1, k) m (-(n : ℤ)) hnot, map_zero, Finsupp.zero_apply, mul_zero] }
  let M : Matrix J J (TauCeti.NovikovSeries
      (TauCeti.SuperMvPowerSeries p
        (AlgHom.id (PowerSeries (LaurentSeries ℂ)) (PowerSeries (LaurentSeries ℂ))))
      D energy) :=
    fun i j =>
      { coeff := smv i j
        finite_lt := fun C => (he_fin C).subset fun _ h => h.2 }
  refine ⟨M, ?_⟩
  rw [isDescendantPowerSeriesEvaluation_iff, isDescendantCoefficientFamily_iff]
  refine ⟨δ, hb, fun j => ?_⟩
  have hfun_eq :
      (fun (l : Λ × ℤ) (m : K →₀ ℕ) (z : ℤ) =>
        if h : l.1 ∈ D then
          ∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
            (if z ≤ 0 then
              (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨l.1, h⟩).coeff m)).coeff l.2
            else 0)) • b i
        else 0) = out j := by
    funext l m z
    by_cases hl : l.1 ∈ D
    · rw [dite_eq_left hl]
      by_cases hz : z ≤ 0
      · have hneg : -(((-z).toNat : ℕ) : ℤ) = z := by omega
        have hsum :
            (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (if z ≤ 0 then
                (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨l.1, hl⟩).coeff m)).coeff l.2
              else 0)) • b i) =
            ∑ i, (b.repr (out j l m z) i) • b i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [ite_eq_left hz]
          have hcoeff :
              (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨l.1, hl⟩).coeff m)).coeff l.2 =
                (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) * b.repr (out j l m z) i := by
            change (PowerSeries.coeff (-z).toNat (PowerSeries.mk (laurent i j ⟨l.1, hl⟩ m))).coeff l.2 = _
            rw [PowerSeries.coeff_mk]
            change (-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              b.repr (out j (l.1, l.2) m (-(((-z).toNat : ℕ) : ℤ))) i = _
            rw [hneg]
          rw [hcoeff, ← mul_assoc, ← mul_pow]
          have h1 : (-1 : ℂ) * (-1 : ℂ) = 1 := by ring
          rw [h1, one_pow, one_mul]
        rw [hsum, b.sum_repr]
      · have hzpos : 0 < z := by omega
        have hsum0 :
            (∑ i, ((-1 : ℂ) ^ (TauCeti.oddDegree p m * δ i) *
              (if z ≤ 0 then
                (PowerSeries.coeff (-z).toNat (((M i j).coeff ⟨l.1, hl⟩).coeff m)).coeff l.2
              else 0)) • b i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [ite_eq_right hz, mul_zero, zero_smul]
        rw [hsum0, hout_pos j l m z hzpos]
    · rw [dite_eq_right hl, hout_notD j l m z hl]
  rw [hfun_eq]
  exact hout j

/-- Existence of the blowup descendant fundamental solution matrix `M_X̃(u)` at every even formal
source parameter `u` vanishing at the joint origin `(0, 0)`. -/
theorem descendantRatioUnitExpansion_exists
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleX : AmpleRealDivisorClass X.scheme)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    [Fintype (Σ q, ιX q)] [Fintype (Σ q, ιZ q)]
    (bXt : Module.Basis (Idx(ιX,ιZ,r)) ℂ (OrdinaryCohomologyRing
      (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)) :
    let K := Idx(ιX,ιZ,r)
    let DX := effectiveNumericalCurveClasses X.structureMap
    let e := (ampleCurveEnergy X.structureMap ampleX).comp DX.subtype
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let S₀ := 𝒮(p,e,LaurentSeries ℂ)
    let ux := hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let uz := hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let deg : K → ℤ := Sum.elim (fun i => i.1) (fun i => i.1)
    let stride : ℤ := if Even r then 1 else 2
    let s := stride * ((r : ℤ) - 1)
    let ex := masterFourierNovikovExponents X I r hr codimension g
    let blowSol := IsDescendantPowerSeriesEvaluation Xt bXt deg p DX e
      (fun d => ((ex.2.1 d).1, s * (ex.2.1 d).2 2)) (fun _ => 1)
    (∀ i, bXt i = finiteSliceKirwanClasses X I r hr codimension g h bX bZ ux uz i) →
    ∀ (u : K → S₀), (∀ i, ((u i).coeff 0).coeff 0 = 0) →
    (∀ i d m, ((u i).coeff d).coeff m ≠ 0 → (TauCeti.oddDegree p m : ZMod 2) = p i) →
    ∃ desc, blowSol u desc := by
  intro K DX e p S₀ ux uz Xt deg stride s ex blowSol hbasis u hu0 hEven
  have : Nonempty K := by
    obtain ⟨i₀, _⟩ := hUnitX
    exact ⟨Sum.inl ⟨0, i₀⟩⟩
  let NX := oneCycleGroup X.scheme ⧸
    (⨅ L : InvertibleSheaf X.scheme, (oneCyclePairing X.structureMap L).ker)
  let NXt := oneCycleGroup Xt.scheme ⧸
    (⨅ L : InvertibleSheaf Xt.scheme, (oneCyclePairing Xt.structureMap L).ker)
  let DXt := effectiveNumericalCurveClasses Xt.structureMap
  let ampleXt : AmpleRealDivisorClass Xt.scheme :=
    Classical.choice (smoothProjectiveComplexVariety_exists_ample Xt)
  have : IsProjective X.over.hom := X.projective
  have : IsProper X.over.hom := inferInstance
  have : IsProper X.structureMap := inferInstanceAs (IsProper X.over.hom)
  have : IsProjective Xt.over.hom := Xt.projective
  have : IsProper Xt.over.hom := inferInstance
  have : IsProper Xt.structureMap := inferInstanceAs (IsProper Xt.over.hom)
  have hEX := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite X.structureMap ampleX
  have hEXt := BlowupCoefficientRings.ampleCurveEnergy_pos_and_finite Xt.structureMap ampleXt
  let eXt : DXt →+ ℝ := (ampleCurveEnergy Xt.structureMap ampleXt).comp DXt.subtype
  let δ : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
  let VXt : ℕ → Type := fun q => Hℂ (TopCat.of (ComplexPoint Xt.over)) q
  have hbXt_hom : ∀ a : K, ∃ x, bXt a = DirectSum.of VXt (δ a) x := by
    intro a
    refine ⟨(bXt a) (δ a), ?_⟩
    ext q
    by_cases hq : q = δ a
    · subst hq
      exact (DirectSum.of_eq_same (β := VXt) (δ a) ((bXt a) (δ a))).symm
    · rw [DirectSum.of_eq_of_ne (β := VXt) (δ a) q ((bXt a) (δ a)) hq, hbasis a]
      exact finiteSliceKirwanClasses_component X I r hr codimension g h bX bZ ux uz a q hq
  have hδ_mod : ∀ a : K, (δ a : ZMod 2) = p a := by
    intro a
    cases a with
    | inl i => rfl
    | inr i =>
        simp only [δ, p, Sum.elim_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
        have h2 : (2 : ZMod 2) = 0 := rfl
        rw [h2]
        ring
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
  have hdeg_mod : ∀ a : K, (deg a : ZMod 2) = p a := by
    intro a
    cases a with
    | inl i => simp [deg, p]
    | inr i => simp [deg, p]
  have hdeg_par : ∀ a : K, Odd (deg a) ↔ p a = 1 := by
    intro a
    rw [hint_odd_zmod, hdeg_mod]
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
        rw [hdeg_mod j]
        have hpj : p j = 0 ∨ p j = 1 := by
          generalize p j = t
          decide +revert
        rcases hpj with h0 | h1
        · rw [h0]; simp
        · rw [h1]; simp
  let bulk : (NX × ℤ) → (K →₀ ℕ) → OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
    fun l m => if h : l.1 ∈ DX then
      ∑ a, ((((u a).coeff ⟨l.1, h⟩).coeff m).coeff l.2) • bXt a else 0
  let c₀ : DX × (K →₀ ℕ) → ℕ := fun x =>
    if x = (0, 0) then 0
    else Finset.univ.sup fun a : K => (-((((u a).coeff x.1).coeff x.2).order)).toNat
  have hc₀0 : c₀ (0, 0) = 0 := by simp [c₀]
  have hbulk_D : ∀ (d : NX) (k : ℤ) (m : K →₀ ℕ), d ∉ DX → bulk (d, k) m = 0 := by
    intro d k m hd
    exact dite_eq_right hd
  have hbulk_0 : ∀ k : ℤ, bulk (0, k) 0 = 0 := by
    intro k
    dsimp only [bulk]
    rw [dite_eq_left DX.zero_mem]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h0 : ((u a).coeff 0).coeff 0 = 0 := hu0 a
    show ((((u a).coeff 0).coeff 0).coeff k) • bXt a = 0
    rw [h0]
    simp
  have hbulk_k : ∀ (d : DX) (k : ℤ) (m : K →₀ ℕ), k < -(c₀ (d, m) : ℤ) → bulk (d.1, k) m = 0 := by
    intro d k m hk
    by_cases hdm : (d, m) = (0, 0)
    · have hd0 : d.1 = 0 := congrArg (fun x : DX × (K →₀ ℕ) => x.1.1) hdm
      have hm0 : m = 0 := congrArg Prod.snd hdm
      rw [hd0, hm0]
      exact hbulk_0 k
    · dsimp only [bulk]
      rw [dite_eq_left d.2]
      refine Finset.sum_eq_zero fun a _ => ?_
      have hsup : (-((((u a).coeff d).coeff m).order)).toNat ≤ c₀ (d, m) := by
        dsimp only [c₀]
        rw [ite_eq_right hdm]
        exact Finset.le_sup (f := fun i : K => (-((((u i).coeff d).coeff m).order)).toNat)
          (Finset.mem_univ a)
      have hlt_ord : k < (((u a).coeff d).coeff m).order := by
        have hsupZ : ((-((((u a).coeff d).coeff m).order)).toNat : ℤ) ≤ (c₀ (d, m) : ℤ) := by
          exact_mod_cast hsup
        omega
      have hc0 : (((u a).coeff d).coeff m).coeff k = 0 := by
        by_contra hne
        exact not_le_of_gt hlt_ord (HahnSeries.order_le_of_coeff_ne_zero hne)
      rw [hc0, zero_smul]
  have hbulk_parity : ∀ (l : NX × ℤ) (m : K →₀ ℕ) (n : ℕ), (bulk l m) n ≠ 0 →
      (Odd n ↔ Odd (m.sum fun j k => (k : ℤ) * deg j)) := by
    intro l m n hn
    by_cases hl : l.1 ∈ DX
    · dsimp only [bulk] at hn
      rw [dite_eq_left hl] at hn
      have hex_a : ∃ a : K,
          ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) ≠ 0 ∧ (bXt a) n ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hn
        have hsum_zero : ∀ s : Finset K,
            (∑ a ∈ s, ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) • bXt a) n = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
              rw [Finset.sum_insert ha, DirectSum.add_apply, DirectSum.smul_apply, ih, add_zero]
              by_cases hc : ((((u a).coeff ⟨l.1, hl⟩).coeff m).coeff l.2) = 0
              · rw [hc, zero_smul]
              · rw [hall a hc, smul_zero]
        exact hsum_zero Finset.univ
      obtain ⟨a, hca, hba⟩ := hex_a
      have hua_ne : ((u a).coeff ⟨l.1, hl⟩).coeff m ≠ 0 := by
        intro h0
        apply hca
        rw [h0]
        simp
      have hp_eq : (TauCeti.oddDegree p m : ZMod 2) = p a := hEven a ⟨l.1, hl⟩ m hua_ne
      obtain ⟨xa, hxa⟩ := hbXt_hom a
      have hn_eq : n = δ a := by
        by_contra hne
        apply hba
        rw [hxa, DirectSum.of_eq_of_ne (δ a) n xa hne]
      rw [hnat_odd_zmod n, hint_odd_zmod, hsum_mod m, hp_eq, hn_eq, hδ_mod a]
    · exact absurd (by simp [bulk, hl]) hn
  let expo : DXt → NX × ℤ := fun β => ((ex.2.1 β).1, s * (ex.2.1 β).2 2)
  let vIn : K → (NX × ℤ) → (K →₀ ℕ) → Polynomial (OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ) :=
    fun j l m => @ite _ (l = 0 ∧ m = 0) (Classical.propDecidable _) (Polynomial.C (bXt j)) 0
  have hprimed : ∀ j : K,
      ∃ (C : DX × (K →₀ ℕ) → ℕ)
        (out' : (NXt × (NX × ℤ)) → (K →₀ ℕ) → ℤ →
          OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ),
        OrdinaryFourierSolutionValue Xt deg (fun β => (β.1, (0 : NX × ℤ))) (fun _ => 1)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable _) (bulk q.2 n) 0)
          (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable _) (vIn j q.2 n) 0) out' ∧
        ∀ μ d k m z, out' (μ, (d, k)) m z ≠ 0 →
          μ ∈ DXt ∧ ∃ hd : d ∈ DX, -(C (⟨d, hd⟩, m) : ℤ) ≤ k := by
    intro j
    exact ordinaryFourierSolutionValue_splitCurveClass_exists Xt DXt eXt hEXt.1 hEXt.2
      DX e hEX.1 hEX.2 deg Subtype.val Subtype.val_injective (fun β => β.2) (fun _ => 1)
      bulk (vIn j) c₀ hc₀0 hbulk_D hbulk_k (hbulk_0 0)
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
      hbulk_parity
  choose C out' hout' hsupp' using hprimed
  let out : K → (NX × ℤ) → (K →₀ ℕ) → ℤ →
      OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ :=
    fun j l m z => ∑ᶠ β : DXt, out' j (β.1, l - expo β) m z
  have hout_sol : ∀ j : K,
      OrdinaryFourierSolutionValue Xt deg expo (fun _ => 1) bulk (vIn j) (out j) := by
    intro j
    refine ordinaryFourierSolutionValue_of_splitCurveClass Xt deg expo Subtype.val
      Subtype.val_injective (fun _ => 1) bulk (vIn j) (out' j) (hout' j) ?_
    intro B cor hIn N b degB hbB l m z
    rcases l with ⟨l1, l2⟩
    have hfin_all := blowup_rawTerm_curveClass_finite X I r hr codimension g ampleX deg s
      (fun _ => 1) B cor hIn b degB hbB bulk hbulk_D hbulk_0 (bXt j) l1 m z
    refine hfin_all.subset ?_
    rintro β ⟨k, a, vIndex, factors, hne⟩
    refine ⟨l2, k, a, vIndex, factors, ?_⟩
    intro h0
    apply hne
    rw [← h0]
    congr 1
    funext l' m'
    dsimp only [vIn]
    split_ifs <;> rfl
  obtain ⟨B₀, cor₀, hIn₀⟩ := ordinaryFSInputsExist Xt
  obtain ⟨N₀, b₀, deg₀, _, _, _, hb₀⟩ := exists_homogeneousBasis_with_one Xt
  have hbound : ∀ (j : K) (d : DX) (m : K →₀ ℕ) (n : ℕ),
      ∃ k₀ : ℤ, ∀ k < k₀, out j (d.1, k) m (-(n : ℤ)) = 0 := by
    intro j d m n
    have hSβ := blowup_rawTerm_curveClass_finite X I r hr codimension g ampleX deg s
      (fun _ => 1) B₀ cor₀ hIn₀ b₀ deg₀ hb₀ bulk hbulk_D hbulk_0 (bXt j) d.1 m (-(n : ℤ))
    let Sβ : Finset DXt := hSβ.toFinset
    let lb : DXt → ℤ := fun β =>
      if hsub : d.1 - (expo β).1 ∈ DX then
        s * (ex.2.1 β).2 2 - (C j (⟨d.1 - (expo β).1, hsub⟩, m) : ℤ)
      else 0
    let k₀ : ℤ := -((Sβ.sup fun β => (-lb β).toNat : ℕ) : ℤ)
    refine ⟨k₀, fun k hk => ?_⟩
    obtain ⟨B', cor', hIn', hterms'⟩ :=
      (ordinaryFourierSolutionValue_def_rawTerm Xt deg (fun β => (β.1, (0 : NX × ℤ)))
        (fun _ => 1)
        (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable _) (bulk q.2 n) 0)
        (fun q n => @ite _ (q.1 = 0) (Classical.propDecidable _) (vIn j q.2 n) 0)
        (out' j)).mp (hout' j)
    obtain ⟨rfl, rfl⟩ := ordinaryFundamentalSolutionInputs_unique Xt B₀ B' cor₀ cor' hIn₀ hIn'
    refine finsum_eq_zero_of_forall_eq_zero fun β => ?_
    by_cases hβ : β ∈ Sβ
    · by_contra hne
      have hsup := hsupp' j β.1 (d.1 - (expo β).1)
        (k - s * (ex.2.1 β).2 2) m (-(n : ℤ)) hne
      obtain ⟨-, hsub, hk_ge⟩ := hsup
      have hlb_le : lb β ≤ k := by
        dsimp only [lb]
        rw [dite_eq_left hsub]
        linarith
      have hsup_le : (-lb β).toNat ≤ Sβ.sup fun β => (-lb β).toNat :=
        Finset.le_sup (f := fun β => (-lb β).toNat) hβ
      have hsupZ : ((-lb β).toNat : ℤ) ≤ ((Sβ.sup fun β => (-lb β).toNat : ℕ) : ℤ) := by
        exact_mod_cast hsup_le
      have hk0_le : k₀ ≤ lb β := by
        dsimp only [k₀]
        omega
      omega
    · rw [(hterms' N₀ b₀ deg₀ hb₀ (β.1, (d.1, k) - expo β) m (-(n : ℤ))).2]
      refine finsum_eq_zero_of_forall_eq_zero fun t' => ?_
      by_contra hne'
      have hnot : ¬ (t'.1.1 ≠ β.1 ∨ t'.2.2.2.1.1.1 ≠ 0 ∨ ∃ x ∈ t'.2.2.2.2, x.2.1.1 ≠ 0) := by
        intro hbad
        exact hne' (ordinaryFourierSolutionRawTerm_splitCurveClass_eq_zero deg Subtype.val
          (fun _ => 1) b₀ deg₀ B₀ cor₀ bulk (vIn j)
          β.1 ((d.1, k) - expo β) m (-(n : ℤ)) t' hbad)
      push Not at hnot
      obtain ⟨h1, h2, h3⟩ := hnot
      have hd_eq : t'.1 = β := Subtype.ext h1
      rcases t' with ⟨d', k', a', ⟨⟨μ₀, l₀⟩, m₀⟩, factors'⟩
      dsimp only at hd_eq h2 h3
      subst hd_eq
      subst h2
      let factors := factors'.map fun x => (x.1, (x.2.1.2, x.2.2))
      have hfac_eq : factors' = factors.map fun x => (x.1, (((0 : NXt), x.2.1), x.2.2)) := by
        dsimp only [factors]
        rw [List.map_map]
        conv_lhs => rw [← List.map_id factors']
        refine (List.map_congr_left fun x hx => ?_).symm
        rcases x with ⟨i, ⟨μx, lx⟩, mx⟩
        have hμx : μx = 0 := h3 (i, (μx, lx), mx) hx
        subst hμx
        rfl
      rw [hfac_eq, ordinaryFourierSolutionRawTerm_splitCurveClass_apply deg expo Subtype.val
        (fun _ => 1) b₀ deg₀ B₀ cor₀ bulk (vIn j)
        (d.1, k) m (-(n : ℤ)) d' k' a' l₀ m₀ factors] at hne'
      apply hβ
      rw [Set.Finite.mem_toFinset]
      refine ⟨k, k', a', (l₀, m₀), factors, ?_⟩
      intro h0
      apply hne'
      rw [← h0]
      congr 1
      funext l' m'
      dsimp only [vIn]
      split_ifs <;> rfl
  exact isDescendantPowerSeriesEvaluation_of_solutionValues Xt bXt δ hbXt_hom deg p hdeg_par
    DX e hEX.2 expo
    (fun β => masterFourierNovikovExponents_blowup_fst_mem_effective X I r hr codimension g β)
    (fun _ => 1) u out (fun j => by convert hout_sol j) hbound

end HodgeAtoms
