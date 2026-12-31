module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.loop_bulk_substitution
public import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star
public import HodgeAtoms.Nodes.change.ordinary_fundamental_solution_inputs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign
public import TauCeti.RingTheory.SuperMvPowerSeries.Derivative
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.LinearAlgebra.Matrix.Notation
public import TauCeti.RingTheory.HahnSeries.Map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.inverse_coordinate_from_residue.normalized_birkhoff_ratio.comparison_connection_bulk.loop_left_deriv_chain
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star.sign_in.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.star_sum
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input.sign.api
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.signs
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.grouping
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.support
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.product_weight
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.quantum.right_linear
import HodgeAtoms.Nodes.«def».iritani.fourier_left_bulk_coefficient.api
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.coefficients
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_substitution_ring
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.loop_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.structure_constants.bulk_coefficient_bookkeeping.coefficient_finiteness_public.bulkKoszulSign.api
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Multiset

public noncomputable section

open AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped BigOperators Classical
open TauCeti

namespace HodgeAtoms

set_option quotPrecheck false

local notation "A∞" => LaurentSeries (LaurentPolynomial ℂ)
local notation "𝒮(" p "," e "," A ")" => TauCeti.NovikovSeries
  (TauCeti.SuperMvPowerSeries p (AlgHom.id A A)) _ e


/-- Recover the signed polynomial convolution from the right matrix product reading.
The two Laurent lower bounds make the support of the polynomial sum finite. -/
@[blueprint "HodgeAtoms.rightConv_coeff_sum_eq"]
theorem rightConv_coeff_sum_eq
    {Λ K : Type} [AddCommGroup Λ] [Fintype K] [LinearOrder K]
    (Wdeg : AddSubmonoid Λ) (eW : Wdeg →+ ℝ)
    (hen : (∀ d : Wdeg, d ≠ 0 → 0 < eW d) ∧ ∀ c : ℝ, {d : Wdeg | eW d < c}.Finite)
    (p : K → ZMod 2) (deg : K → ℤ) (hp : ∀ i, Odd (deg i) ↔ p i = 1)
    (w : K → (Λ × ℤ) → (K →₀ ℕ) → ℂ)
    (hw_supp : ∀ i l u, l.1 ∉ Wdeg → w i l u = 0)
    (hw_low : ∀ i (d : Wdeg) u, ∃ lo : ℤ, ∀ k < lo, w i (d.val,k) u = 0)
    (l : Λ × ℤ) (m : K →₀ ℕ) (n : ℕ) :
    let L := Λ × ℤ
    let RW := 𝒮(p, eW, A∞)
    let coefW (x : RW) d m k z := (((x.coeff d).coeff m).coeff k).coeff z
    let sgn (m : K →₀ ℕ) (q : ℕ) : ℂ := (-1 : ℂ) ^ (TauCeti.oddDegree p m * q)
    let sign (u m : K →₀ ℕ) : ℤ := if u ≤ m ∧ ∀ i, Odd (deg i) → m i ≤ 1 then
      bulkKoszulSign deg (u.toMultiset.sort ++ (m - u).toMultiset.sort).get else 0
    ∀ {H : Type} [Ring H] [Algebra ℂ H] {ι : Type} [Fintype ι]
        (eι : ι ≃ Fin (Fintype.card ι))
        (bH : Module.Basis (Fin (Fintype.card ι)) ℂ H)
        (φH : ι → H) (hφH : ∀ i, bH (eι i) = φH i)
        (degH : ι → ℕ)
        (vH : K → L → (K →₀ ℕ) → Polynomial H)
        (hvH_supp : ∀ iK l' u', l'.1 ∉ Wdeg → vH iK l' u' = 0)
        (hvH_low : ∀ iK (d' : Wdeg) (u' : K →₀ ℕ), ∃ lo : ℤ, ∀ k' < lo, vH iK (d'.val, k') u' = 0)
        (M_row : ι → RW)
        (hRightH : ∀ (o : Fin (Fintype.card ι)) (d : Wdeg) (k : ℤ),
          coefW (M_row (eι.symm o)) d m k (n : ℤ) =
            if TauCeti.OddSquarefree p m then
              sgn m (degH (eι.symm o)) *
                ∑ iK : K, ∑ᶠ r : (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)),
                  if r.1.1 + r.2.1 = (d.val, k) ∧ r.1.2 + r.2.2 = m then
                    ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                      bH.repr ((((Polynomial.C (w iK r.1.1 r.1.2)).map (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
                  else 0
            else 0),
        (∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2)).coeff n =
          ∑ i : ι, (if hl : l.1 ∈ Wdeg then sgn m (degH i) * coefW (M_row i) ⟨l.1, hl⟩ m l.2 n else 0) • φH i := by
    intro L RW coefW sgn sign
    have hsq_iff : OddSquarefree p m ↔ ∀ i, Odd (deg i) → m i ≤ 1 := by
      rw [TauCeti.oddSquarefree_iff]
      exact forall_congr' fun i => ⟨fun h hi => h ((hp i).mp hi), fun h hi => h ((hp i).mpr hi)⟩
    have hsgn_sq : ∀ (u : K →₀ ℕ) (q : ℕ), sgn u q * sgn u q = 1 := fun u q => by
      dsimp only [sgn]
      rw [← pow_add, ← two_mul, pow_mul, show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow]
    have hfin_supp_conv : ∀ (P_v : K → L → (K →₀ ℕ) → Prop),
        (∀ iK (d' : Wdeg) (u' : K →₀ ℕ), ∃ lo : ℤ, ∀ k' < lo, ¬ P_v iK (d'.val, k') u') →
        (∀ iK l' u', l'.1 ∉ Wdeg → ¬ P_v iK l' u') →
        ∀ hl : l.1 ∈ Wdeg,
        {s : L × (K →₀ ℕ) | s.2 ≤ m ∧ (∀ i, Odd (deg i) → m i ≤ 1) ∧
          ∃ iK : K, w iK s.1 s.2 ≠ 0 ∧ P_v iK (l - s.1) (m - s.2)}.Finite := by
      intro P_v hPv_low hPv_supp hl
      let dL : Wdeg := ⟨l.1, hl⟩
      have hW_fin : {d1 : Wdeg | eW d1 < eW dL + 1}.Finite := hen.2 (eW dL + 1)
      have hM_fin : {u : K →₀ ℕ | u ≤ m}.Finite := Set.Finite.subset (Finset.Iic m).finite_toSet fun u hu => Finset.mem_Iic.mpr hu
      have hk_fin : ∀ (d1 : Wdeg) (u : K →₀ ℕ),
          {k1 : ℤ | ∃ iK : K,
            w iK (d1.val, k1) u ≠ 0 ∧
            P_v iK (l - (d1.val, k1)) (m - u)}.Finite := by
        intro d1 u
        by_cases hsub : l.1 - d1.val ∈ Wdeg
        · let d2 : Wdeg := ⟨l.1 - d1.val, hsub⟩
          choose loM hloM using fun iK => hw_low iK d1 u
          choose loV hloV using fun iK => hPv_low iK d2 (m - u)
          let lo1 : ℤ := if hne : (Finset.univ : Finset K).Nonempty then Finset.univ.inf' hne loM else 0
          let hi1 : ℤ := if hne : (Finset.univ : Finset K).Nonempty then
            Finset.univ.sup' hne (fun iK => l.2 - loV iK) else l.2
          refine (Finset.Icc lo1 hi1).finite_toSet.subset fun k1 hk1 => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩)
          · obtain ⟨iK, hwne, _⟩ := hk1
            by_contra hlt; push Not at hlt
            have hneK : (Finset.univ : Finset K).Nonempty := ⟨iK, Finset.mem_univ iK⟩
            have hkl : k1 < loM iK := lt_of_lt_of_le hlt (by dsimp only [lo1]; rw [dite_eq_left hneK]; exact Finset.inf'_le loM (Finset.mem_univ iK))
            exact hwne (hloM iK k1 hkl)
          · obtain ⟨iK, _, hPv⟩ := hk1
            by_contra hgt; push Not at hgt
            have hneK : (Finset.univ : Finset K).Nonempty := ⟨iK, Finset.mem_univ iK⟩
            have hhi : l.2 - loV iK ≤ hi1 := by
              dsimp only [hi1]; rw [dite_eq_left hneK]
              exact Finset.le_sup' (fun iK => l.2 - loV iK) (Finset.mem_univ iK)
            have hlt : l.2 - k1 < loV iK := by omega
            exact hloV iK (l.2 - k1) hlt hPv
        · refine Set.finite_empty.subset fun k1 ⟨iK, _, hPv⟩ => hPv_supp iK (l - (d1.val, k1)) (m - u) hsub hPv
      refine ((hW_fin.prod hM_fin).biUnion fun p _ =>
        (hk_fin p.1 p.2).image fun k1 => ((p.1.val, k1), p.2)).subset ?_
      rintro ⟨⟨l1, k1⟩, u⟩ ⟨hu, _, iK, hwne, hPv⟩
      have hl1 : l1 ∈ Wdeg := by by_contra h; exact hwne (by rw [hw_supp iK (l1, k1) u h])
      have hl2 : l.1 - l1 ∈ Wdeg := by by_contra h; exact hPv_supp iK (l - (l1, k1)) (m - u) h hPv
      have hd_add : (⟨l1, hl1⟩ : Wdeg) + ⟨l.1 - l1, hl2⟩ = dL := Subtype.ext (add_sub_cancel l1 l.1)
      have he_lt : eW ⟨l1, hl1⟩ < eW dL + 1 := by
        have hnn : 0 ≤ eW ⟨l.1 - l1, hl2⟩ := by
          by_cases h0 : (⟨l.1 - l1, hl2⟩ : Wdeg) = 0
          · rw [h0, map_zero]
          · exact le_of_lt (hen.1 _ h0)
        have hsum := congrArg eW hd_add
        rw [map_add] at hsum; linarith
      exact Set.mem_iUnion₂.mpr ⟨(⟨l1, hl1⟩, u), ⟨he_lt, hu⟩, k1, ⟨iK, hwne, hPv⟩, rfl⟩
    intro H _ _ ι _ eι bH φH hφH degH vH hvH_supp hvH_low M_row hRightH
    by_cases hl : l.1 ∈ Wdeg
    · by_cases hsq : TauCeti.OddSquarefree p m
      · have hodd_m : ∀ i, Odd (deg i) → m i ≤ 1 := hsq_iff.mp hsq
        have hSfin_set := hfin_supp_conv (fun iK l' u' => vH iK l' u' ≠ 0)
          (fun iK d' u' => by obtain ⟨lo, hlo⟩ := hvH_low iK d' u'; exact ⟨lo, fun k' hk' hne => hne (hlo k' hk')⟩)
          (fun iK l' u' hl' hne => hne (hvH_supp iK l' u' hl')) hl
        let Sfin : Finset (L × (K →₀ ℕ)) := hSfin_set.toFinset
        have hsupp_s : (Function.support fun s : L × (K →₀ ℕ) =>
            sign s.2 m • ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) ⊆
            (Sfin : Set (L × (K →₀ ℕ))) := by
          intro s hs
          rw [Finset.mem_coe, Set.Finite.mem_toFinset]
          rw [Function.mem_support] at hs
          have hsign_ne : sign s.2 m ≠ 0 := fun h => hs (by rw [h, zero_smul])
          have hle : s.2 ≤ m := by
            by_contra h; exact hsign_ne (by dsimp only [sign]; exact ite_eq_right fun hc => h hc.1)
          have hsum_ne : ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2) ≠ 0 :=
            fun h => hs (by rw [h, smul_zero])
          obtain ⟨iK, -, hiK⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
          exact ⟨hle, hodd_m, iK, left_ne_zero_of_smul hiK, right_ne_zero_of_smul hiK⟩
        rw [finsum_eq_sum_of_support_subset _ hsupp_s, Polynomial.finsetSum_coeff]
        symm
        have hrhs1 : ∑ i : ι, (if hl' : l.1 ∈ Wdeg then sgn m (degH i) * coefW (M_row i) ⟨l.1, hl'⟩ m l.2 n else 0) • φH i =
            ∑ o : Fin (Fintype.card ι),
              (∑ iK : K, ∑ᶠ r : (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)),
                if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
                  ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                    bH.repr ((((Polynomial.C (w iK r.1.1 r.1.2)).map (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
                else 0) • bH o := by
          rw [← eι.symm.sum_comp]
          refine Finset.sum_congr rfl fun o _ => ?_
          rw [dite_eq_left hl, hRightH o ⟨l.1, hl⟩ l.2, ite_eq_left hsq, ← mul_assoc, hsgn_sq m (degH (eι.symm o)),
            one_mul, ← hφH (eι.symm o), eι.apply_symm_apply]
        rw [hrhs1]
        have hreindex : ∀ (o : Fin (Fintype.card ι)) (iK : K),
            (∑ᶠ r : (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)),
              if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
                ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                  bH.repr ((((Polynomial.C (w iK r.1.1 r.1.2)).map (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
              else 0) =
            ∑ s ∈ Sfin,
              ((sign s.2 m : ℤ) : ℂ) *
                bH.repr (w iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o := by
          intro o iK
          let g (s : L × (K →₀ ℕ)) : ℂ :=
            ((sign s.2 m : ℤ) : ℂ) *
              bH.repr (w iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o
          let f (r : (L × (K →₀ ℕ)) × (L × (K →₀ ℕ))) : ℂ :=
            if r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m then
              ((bulkKoszulSign deg (r.1.2.toMultiset.sort (· ≤ ·) ++ r.2.2.toMultiset.sort (· ≤ ·)).get : ℤ) : ℂ) *
                bH.repr ((((Polynomial.C (w iK r.1.1 r.1.2)).map (algebraMap ℂ H)) * vH iK r.2.1 r.2.2).coeff n) o
            else 0
          have hterm_eq : ∀ s : L × (K →₀ ℕ),
              s.2 ≤ m → f (s, (l - s.1, m - s.2)) = g s := by
            intro s hsle
            dsimp only [f, g, sign]
            rw [ite_eq_left ⟨add_sub_cancel s.1 l, add_tsub_cancel_of_le hsle⟩, ite_eq_left ⟨hsle, hodd_m⟩]
            congr 1
            rw [Polynomial.map_C, Polynomial.coeff_C_mul, Algebra.smul_def]
          let ιPair : (L × (K →₀ ℕ)) → (L × (K →₀ ℕ)) × (L × (K →₀ ℕ)) :=
            fun s => (s, (l - s.1, m - s.2))
          have hι_inj : Function.Injective ιPair := fun s₁ s₂ h => congrArg Prod.fst h
          have hf_supp : Function.support f ⊆ ((Sfin.image ιPair : Finset _) : Set _) := by
            intro r hr
            rw [Function.mem_support] at hr
            have hcond : r.1.1 + r.2.1 = l ∧ r.1.2 + r.2.2 = m := by
              by_contra h; exact hr (by dsimp only [f]; exact ite_eq_right h)
            have hsle : r.1.2 ≤ m := hcond.2 ▸ le_self_add
            have hr2_1 : r.2.1 = l - r.1.1 := eq_sub_of_add_eq' hcond.1
            have hr2_2 : r.2.2 = m - r.1.2 := by rw [← hcond.2, add_tsub_cancel_left]
            have hr_eq : r = ιPair r.1 := Prod.ext rfl (Prod.ext hr2_1 hr2_2)
            rw [Finset.mem_coe, Finset.mem_image]
            refine ⟨r.1, ?_, hr_eq.symm⟩
            rw [Set.Finite.mem_toFinset]
            rw [hr_eq, hterm_eq r.1 hsle] at hr
            have hrepr_ne : bH.repr (w iK r.1.1 r.1.2 • (vH iK (l - r.1.1) (m - r.1.2)).coeff n) o ≠ 0 :=
              right_ne_zero_of_mul hr
            have hsmul_ne : w iK r.1.1 r.1.2 • (vH iK (l - r.1.1) (m - r.1.2)).coeff n ≠ 0 :=
              fun h => hrepr_ne (by rw [h, map_zero, Finsupp.zero_apply])
            exact ⟨hsle, hodd_m, iK, left_ne_zero_of_smul hsmul_ne,
              fun h0 => right_ne_zero_of_smul hsmul_ne (by rw [h0, Polynomial.coeff_zero])⟩
          rw [finsum_eq_sum_of_support_subset _ hf_supp, Finset.sum_image (fun s₁ _ s₂ _ h => hι_inj h)]
          refine Finset.sum_congr rfl fun s hs => ?_
          exact hterm_eq s ((Set.Finite.mem_toFinset _).mp hs).1
        simp_rw [hreindex]
        have hswap : ∀ o : Fin (Fintype.card ι),
            (∑ iK : K, ∑ s ∈ Sfin,
              ((sign s.2 m : ℤ) : ℂ) *
                bH.repr (w iK s.1 s.2 • (vH iK (l - s.1) (m - s.2)).coeff n) o) =
            bH.repr (∑ s ∈ Sfin,
              (sign s.2 m • ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2)).coeff n) o := by
          intro o
          rw [Finset.sum_comm, map_sum, Finsupp.finsetSum_apply]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [Polynomial.coeff_smul, map_zsmul, Finsupp.smul_apply, zsmul_eq_mul,
            Polynomial.finsetSum_coeff, map_sum, Finsupp.finsetSum_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun iK _ => ?_
          rw [Polynomial.coeff_smul]
        simp_rw [hswap]
        exact bH.sum_repr _
      · -- `¬ OddSquarefree p m`
        have hnot_odd : ¬ ∀ i, Odd (deg i) → m i ≤ 1 := fun h => hsq (hsq_iff.mpr h)
        have hlhs : (∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
            ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) = 0 := by
          refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
          have hs0 : sign s.2 m = 0 := by dsimp only [sign]; exact ite_eq_right fun hc => hnot_odd hc.2
          rw [hs0, zero_smul]
        rw [hlhs, Polynomial.coeff_zero]
        symm
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [dite_eq_left hl]
        have hc0 := hRightH (eι i) ⟨l.1, hl⟩ l.2
        rw [eι.symm_apply_apply, ite_eq_right hsq] at hc0
        rw [hc0, mul_zero, zero_smul]
    · -- `l.1 ∉ Wdeg`
      have hlhs : (∑ᶠ s : L × (K →₀ ℕ), sign s.2 m •
          ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2)) = 0 := by
        refine finsum_eq_zero_of_forall_eq_zero fun s => ?_
        have hsum0 : ∑ iK : K, w iK s.1 s.2 • vH iK (l - s.1) (m - s.2) = 0 := by
          refine Finset.sum_eq_zero fun iK _ => ?_
          by_cases hs1 : s.1.1 ∈ Wdeg
          · have hs2 : (l - s.1).1 ∉ Wdeg := fun h2 => hl (by
              have heq : s.1.1 + (l - s.1).1 = l.1 := add_sub_cancel s.1.1 l.1
              rw [← heq]; exact Wdeg.add_mem hs1 h2)
            rw [hvH_supp iK (l - s.1) (m - s.2) hs2, smul_zero]
          · rw [hw_supp iK s.1 s.2 hs1, zero_smul]
        rw [hsum0, smul_zero]
      rw [hlhs, Polynomial.coeff_zero]
      symm
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [dite_eq_right hl, zero_smul]

end HodgeAtoms
