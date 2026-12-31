module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.ordinary_novikov_descendant_potential
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.ordinary_ruling_on_formal_germ
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.SpecialLinearGroup
public import Mathlib.Order.CompleteLattice.PiLex
public import Mathlib.Topology.Instances.ZMod
public import Mathlib.Topology.Order.Completion

public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.word_extension
public import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ordinary_word
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.ruling_residue_bounds
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.quotient_suffix
import HodgeAtoms.Nodes.change.ordinary_novikov_potential_formal_ruling.operators.api
import TauCeti.Data.ZMod.Two
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.inverse_euler_quantum_riemann_roch.restricted_untwisting.word_twist
public noncomputable section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.zero_origin_inverse
open scoped BigOperators

namespace HodgeAtoms.FormalRuling
open QRR Filter

/-- Every displacement has a primary extracted from its second residue column at the unit letter. -/
theorem ruling_primary_of_displacement
    {I : Type} [Fintype I] [LinearOrder I] {R : Type} [Ring R] [Algebra ℂ R]
    [SupercommutativeRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [T2Space R] [Module ℚ R]
    {one : I} {deg : I → ℕ} {N : ℕ} {g : I → I → ℂ}
    {dual : (I → ℂ) ≃ₗ[ℂ] (I → ℂ)} {C : List (ℕ ×ₗ I) → R}
    (data : TopologicalWordData one deg N g dual C)
    (hadm :
      let grading := SupercommutativeRing.grading (A := R)
      letI : GradedRing grading := SupercommutativeRing.graded (A := R)
      (∀ U ∈ nhds (0 : R), ∃ J : Ideal R, J.IsTwoSided ∧ J.IsHomogeneous grading ∧
        IsOpen (J : Set R) ∧ (J : Set R) ⊆ U) ∧
      (∀ w, IsComplete (grading w : Set R)) ∧
      (∀ c : ℂ, algebraMap ℂ R c ∈ grading (0, 0)) ∧
      (∀ w x, x ∈ grading (w, 1) → x * x = 0)) :
    (by
        classical
        let grading := SupercommutativeRing.grading (A := R)
        letI : GradedRing grading := SupercommutativeRing.graded (A := R)
        let Index := ℕ ×ₗ I
        let F : (Index →₀ ℕ) → R := fun m => descendantBulkCoefficient
          (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) m C
        let Series := (Index →₀ ℕ) → R
        let Loop := ℤ → I → R
        let signDegree (a : I) : ZMod 2 := deg a
        let valid (m : Index →₀ ℕ) : Prop :=
          ∀ j : Index, signDegree j.2 = 1 → m j ≤ 1
        let D (j : Index) (f : Series) : Series := fun m =>
          let next := m + Finsupp.single j 1
          if valid next then
            let exponent := (signDegree j.2).val *
              m.sum (fun l e => if l < j then (signDegree l.2).val * e else 0)
            (-1 : R) ^ exponent * (m j + 1 : ℕ) * f next
          else 0
        let term (f : Series) (t : Loop) (m : Index →₀ ℕ) : R :=
          f m * ((m.support.sort (· ≤ ·)).map fun j => t j.1 j.2 ^ m j).prod
        let eval (f : Series) (t : Loop) : R := ∑' m, term f t m
        let z : Loop → Loop := fun v n a => v (n - 1) a
        let unit : Loop := fun n a => if n = 0 ∧ a = one then 1 else 0
        let ofWeight (w : ℤ × ZMod 2) (v : Loop) : Prop :=
          ∀ n a, v n a ∈ grading (w.1 - deg a - 2 * n, w.2 - signDegree a)
        let completed (v : Loop) : Prop :=
          (∀ U ∈ nhds (0 : R), {j : ℤ × I | v j.1 j.2 ∉ U}.Finite) ∧
          (∃ W : Finset (ℤ × ZMod 2), ∀ n a, v n a ∈
            ⨆ w ∈ W, grading (w.1 - deg a - 2 * n, w.2 - signDegree a))
        let small : Loop → Prop := fun v => ∀ n a, IsTopologicallyNilpotent (v n a)
        let pos : Loop → Loop := fun v n a => if n < 0 then 0 else v n a
        let P : Set Loop := {v | completed v ∧ pos v = v}
        let displacements : Set Loop := {t ∈ P | ofWeight (2, 0) t ∧ small t}
        let primaries : Set Loop := {τ ∈ displacements | ∀ n ≠ 0, ∀ a, τ n a = 0}
        let units : Set Loop := {v ∈ P | ofWeight (0, 0) v ∧ small (v - unit)}
        let residue (f : Index → R) : Loop := fun n b =>
          if n < 0 then
            let k := (-n - 1).toNat
            ∑ a, algebraMap ℂ R (dual (Pi.single a 1) b) *
              (-1 : R) ^ (k + (signDegree a).val) * f (k, a)
          else 0
        let gradient (t : Loop) : Loop := residue fun j => eval (D j F) t
        let graph (t : Loop) : Loop := z unit + t + gradient t
        let second (t : Loop) (l : Index) : Loop := residue fun j => eval (D l (D j F)) t
        exact (∀ t ∈ displacements,
          (fun n a => if n = 0 then second t (toLex (0, one)) (-1) a else 0) ∈ primaries)) := by
  intro grading Index F Series Loop signDegree valid D term eval z unit ofWeight completed
    small pos P displacements primaries units residue gradient graph second
  classical
  intro t ht
  let l0 : Index := toLex (0, one)
  obtain ⟨_, _, hdd, _, _, hres⟩ := ruling_residue_bounds data hadm t ht
  have hsc : ∀ c : ℂ, algebraMap ℂ R c ∈ grading (0, 0) := hadm.2.2.1
  have hdeg1 : deg one = 0 := data.rel.deg_one
  have hletter (j : Index) : letterDeg deg j = (deg (ofLex j).2 : ℤ) := by
    have hη : toLex ((ofLex j).1, (ofLex j).2) = j := by
      rw [Prod.mk.eta]
      exact toLex_ofLex j
    have h := letterDeg_toLex deg (ofLex j).1 (ofLex j).2
    rw [hη] at h
    exact h
  have hodd : (fun j : Index => decide (deg (ofLex j).2 % 2 = 1)) =
      (fun j : Index => decide (Odd (letterDeg deg j))) := by
    funext j
    rw [hletter j]
    by_cases h : deg (ofLex j).2 % 2 = 1
    · have hO : Odd ((deg (ofLex j).2 : ℕ) : ℤ) := by
        rw [Int.odd_natCast, Nat.odd_iff]
        exact h
      simp [h, hO]
    · have hO : ¬ Odd ((deg (ofLex j).2 : ℕ) : ℤ) := by
        rw [Int.odd_natCast, Nat.odd_iff]
        exact h
      simp [h, hO]
  have hsd : ∀ x : Index, (letterDeg deg x : ZMod 2) = signDegree x.2 := by
    intro x
    rw [hletter x]
    simp only [signDegree]
    exact Int.cast_natCast _
  have hDF (j : Index) (m : Index →₀ ℕ) :
      D j F m = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) m
        (fun w => C (w ++ [j])) := by
    have h := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [] j m
    dsimp only at h
    have hF : ∀ μ : Index →₀ ℕ,
        F μ = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
          (fun w => C (w ++ [])) := by
      intro μ
      simp only [F, hodd, List.append_nil]
      have hη : C = (fun w : List Index => C w) := by
        funext w
        rfl
      rw [hη]
    simpa only [D, valid, hF, hsd] using h
  have hDDF (j l : Index) (m : Index →₀ ℕ) :
      D l (D j F) m = descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) m
        (fun w => C (w ++ [l, j])) := by
    have h := bulk_derivative_suffix (letterDeg deg) C data.rel.symm [j] l m
    dsimp only at h
    simpa only [D, valid, hDF j, hsd] using h
  let τ : Loop := fun n a => if n = 0 then second t l0 (-1) a else 0
  have hτ_hom (j : Index) :
      ∃ m : ℤ, t (j.1 : ℤ) j.2 ∈ grading (m, letterDeg deg j) := by
    refine ⟨2 - (deg j.2 : ℤ) - 2 * (j.1 : ℤ), ?_⟩
    have hw := ht.2.1 (j.1 : ℤ) j.2
    have hpar : (0 : ZMod 2) - signDegree j.2 = (letterDeg deg j : ZMod 2) := by
      rw [zero_sub, ZMod.neg_eq_self_mod_two, hsd]
    simpa only [hpar] using hw
  have hτ_fin (U : Set R) (hU : U ∈ nhds (0 : R)) :
      {j : Index | t (j.1 : ℤ) j.2 ∉ U}.Finite := by
    let f0 : Index → ℤ × I := fun j => (((j.1 : ℕ) : ℤ), j.2)
    have hf0 : Function.Injective f0 := by
      intro x y hxy
      have h1 : x.1 = y.1 := by
        have hz : ((x.1 : ℕ) : ℤ) = ((y.1 : ℕ) : ℤ) := by
          simpa only [f0] using congrArg Prod.fst hxy
        exact_mod_cast hz
      have h2 : x.2 = y.2 := by
        simpa only [f0] using congrArg Prod.snd hxy
      exact Prod.ext h1 h2
    have hfin := (ht.1.1.1 U hU).preimage hf0.injOn
    simpa [f0, Set.preimage] using hfin
  have hsec_small : ∀ a : I, IsTopologicallyNilpotent (second t l0 (-1) a) := by
    intro a
    rw [IsTopologicallyNilpotent]
    intro U hU
    obtain ⟨J, hJtwo, hJhom, hJopen, hJsub⟩ := hadm.1 U hU
    haveI : J.IsTwoSided := hJtwo
    have hnilQ : IsNilpotent (Ideal.Quotient.mk J (second t l0 (-1) a)) := by
      classical
      let f := Ideal.Quotient.mk J
      letI : Algebra ℂ (R ⧸ J) := (f.comp (algebraMap ℂ R)).toAlgebra' fun c x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        change f (algebraMap ℂ R c) * f r = f r * f (algebraMap ℂ R c)
        rw [← map_mul, ← map_mul, Algebra.commutes]
      letI : Module ℚ (R ⧸ J) :=
        (((f.comp (algebraMap ℂ R)).comp (algebraMap ℚ ℂ)).toAlgebra' fun q x => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
          change f (algebraMap ℂ R (algebraMap ℚ ℂ q)) * f r =
            f r * f (algebraMap ℂ R (algebraMap ℚ ℂ q))
          rw [← map_mul, ← map_mul, Algebra.commutes]).toModule
      let Pq : ZMod 2 → AddSubgroup (R ⧸ J) :=
        fun q => (⨆ n : ℤ, grading (n, q)).map f.toAddMonoidHom
      have hPq : IsSuperParity Pq := superParity_image f
      let OddF : List Index → R ⧸ J := fun w => f (C w)
      have hrelQ : WordRelations one deg
          (fun i j => f (algebraMap ℂ R (g i j)))
          (fun i j => f (algebraMap ℂ R (dual (Pi.single i 1) j)))
          (fun w => f (C w)) :=
        data.rel.map f
          (fun w y => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [← map_mul, ← map_mul, even_weight_central (data.weight w) r])
          (fun i j y => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [← map_mul, ← map_mul, Algebra.commutes])
          (fun i j y => by
            obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
            rw [← map_mul, ← map_mul, Algebra.commutes])
      let DQ : I → I → R ⧸ J := fun a c => f (algebraMap ℂ R (dual (Pi.single a 1) c))
      let CQ : List Index → R ⧸ J := fun w => f (C w)
      let tQ : Index → R ⧸ J := fun x => f (t (x.1 : ℤ) x.2)
      let wt : Index → ℤ := fun j => 2 - (deg (ofLex j).2 : ℤ) - 2 * ((ofLex j).1 : ℤ)
      have hJ0 : (J : Set R) ∈ nhds (0 : R) := hJopen.mem_nhds J.zero_mem
      have hconstP (c : ℂ) : f (algebraMap ℂ R c) ∈ Pq 0 := by
        exact AddSubgroup.mem_map.mpr ⟨algebraMap ℂ R c,
          AddSubgroup.mem_iSup_of_mem (S := fun n => grading (n, (0 : ZMod 2))) 0 (hsc c), rfl⟩
      have hscalar (c : ℂ) (x : R ⧸ J) : c • x = f (algebraMap ℂ R c) * x := by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
        have h1 : c • (Ideal.Quotient.mk J r : R ⧸ J) =
            (Ideal.Quotient.mk J) (c • r) := by
          change c • (Submodule.Quotient.mk r : R ⧸ J) = _
          exact (Submodule.Quotient.mk_smul (p := (J : Submodule R R)) (r := c) (x := r)).symm
        rw [h1, Algebra.smul_def, map_mul]
      have hnil_of_topo : ∀ {x : R}, IsTopologicallyNilpotent x → IsNilpotent (f x) := by
        intro x hx
        rw [IsTopologicallyNilpotent] at hx
        obtain ⟨n, hn⟩ := (hx.eventually (p := fun y => y ∈ J) hJ0).exists
        exact ⟨n, by rw [← map_pow]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hn⟩
      have hmP (j : Index) : tQ j ∈ Pq (letterDeg deg j) := by
        obtain ⟨m, hm⟩ := hτ_hom j
        exact AddSubgroup.mem_map.mpr ⟨t (j.1 : ℤ) j.2,
          AddSubgroup.mem_iSup_of_mem (S := fun n => grading (n, letterDeg deg j)) m hm, rfl⟩
      have hnil_t (j : Index) : IsNilpotent (tQ j) :=
        hnil_of_topo (ht.2.2 (j.1 : ℤ) j.2)
      let s : Finset Index := (hτ_fin (J : Set R) hJ0).toFinset
      have hzero_out (j : Index) (hj : j ∉ s) : tQ j = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        by_contra he
        exact hj ((hτ_fin (J : Set R) hJ0).mem_toFinset.mpr he)
      obtain ⟨K, hK⟩ := long_product_zero hPq (letterDeg deg) tQ hmP hnil_t s
      have htQ : FinitePoint Pq deg s K tQ := by
        refine ⟨hzero_out, hmP, ?_⟩
        intro l hl
        by_cases h : ∀ j ∈ l, j ∈ s
        · exact hK l h hl
        · push Not at h
          obtain ⟨j, hj, hjs⟩ := h
          exact List.prod_eq_zero (List.mem_map.mpr ⟨j, hj, hzero_out j hjs⟩)
      have heval2 (l j : Index) :
          f (eval (D l (D j F)) t) = wordEval deg CQ s K tQ [l, j] := by
        have hfun : (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [l, j])) *
              ((μ.support.sort (· ≤ ·)).map fun x => t (x.1 : ℤ) x.2 ^ μ x).prod) =
            term (D l (D j F)) t := by
          funext μ
          simp only [term]
          rw [hDDF j l]
        have hx : HasSum (fun μ : Index →₀ ℕ =>
            descendantBulkCoefficient (fun x => decide (Odd (letterDeg deg x))) μ
              (fun w => C (w ++ [l, j])) *
              ((μ.support.sort (· ≤ ·)).map fun x => t (x.1 : ℤ) x.2 ^ μ x).prod)
            (eval (D l (D j F)) t) := by
          rw [hfun]
          simpa only [eval, term, D, F, valid, signDegree] using (hdd j l).hasSum
        exact bulk_suffix_mod_open hsc deg wt (6 - 2 * (N : ℤ)) C data.weight data.rel.symm
          (fun x : Index => t (x.1 : ℤ) x.2) [l, j] hx J hJopen hPq htQ
      have hsign (k : ℕ) (c : I) (x : R ⧸ J) :
          (-1 : R ⧸ J) ^ (k + (signDegree c).val) * x = ((-1 : ℤ) ^ (k + deg c)) • x := by
        rw [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
        congr 1
        rw [pow_add, pow_add]
        congr 1
        simp only [signDegree, ZMod.val_natCast]
        have hdiv : 2 * (deg c / 2) + deg c % 2 = deg c := Nat.div_add_mod (deg c) 2
        conv_rhs => rw [← hdiv, pow_add, pow_mul]
        simp only [neg_one_sq, one_pow, one_mul]
      have hsec_lead (a' : I) :
          f (second t l0 (-1) a') = lead deg DQ CQ s K tQ l0 a' := by
        have hneg : (-1 : ℤ) < 0 := by decide
        have hk : (-(-1 : ℤ) - 1).toNat = 0 := by decide
        have hL : f (second t l0 (-1) a') =
            ∑ c : I, DQ c a' *
              (((-1 : ℤ) ^ (0 + deg c)) • wordEval deg CQ s K tQ [l0, toLex (0, c)]) := by
          dsimp only [second, residue]
          rw [ite_eq_left hneg, map_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [hk, Nat.cast_zero]
          rw [map_mul, map_mul, map_pow, map_neg, map_one, mul_assoc,
            heval2 l0 (0, c), hsign]
          rfl
        rw [hL, lead_def]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [zero_add]
        have hsymmD (x y : I) :
            DQ x y = (if Odd (deg x) ∧ Odd (deg y) then (-1 : ℤ) else 1) • DQ y x :=
          hrelQ.symm_D x y
        by_cases hD : DQ c a' = 0
        · have hD' : DQ a' c = 0 := by
            have h := hsymmD a' c
            rw [hD, smul_zero] at h
            exact h
          simp [hD, hD']
        · have hpar := hrelQ.parity_D c a' hD
          by_cases hc : Odd (deg c)
          · have ha : Odd (deg a') := hpar.mp hc
            have hsym : DQ c a' = - DQ a' c := by
              rw [hsymmD c a']
              simp [hc, ha]
            have hpow : ((-1 : ℤ) ^ deg c) = -1 := Odd.neg_one_pow hc
            rw [hsym, hpow]
            simp only [neg_one_zsmul]
            rw [neg_mul_neg]
          · have ha : ¬ Odd (deg a') := fun ha => hc (hpar.mpr ha)
            have hsym : DQ c a' = DQ a' c := by
              rw [hsymmD c a']
              simp [hc, ha]
            have hpow : ((-1 : ℤ) ^ deg c) = 1 :=
              Even.neg_one_pow (Nat.not_odd_iff_even.mp hc)
            rw [hsym, hpow]
            simp
      have hDQ_mem (a' b : I) : DQ a' b ∈ Pq 0 := by
        exact hconstP (dual (Pi.single a' 1) b)
      have hCQ_mem (w : List Index) : CQ w ∈ Pq 0 := by
        have hmem : f (C w) ∈ Pq 0 :=
          AddSubgroup.mem_map.mpr ⟨C w,
            AddSubgroup.mem_iSup_of_mem (S := fun n => grading (n, (0 : ZMod 2)))
              (6 - 2 * (N : ℤ) - (w.map wt).sum) (data.weight w), rfl⟩
        simpa only [CQ] using hmem
      have hz2_neg : ∀ x : ZMod 2, -x = x := by decide
      have hsq_one : ∀ {x : R ⧸ J}, x ∈ Pq 1 → x * x = 0 := by
        intro x hx
        have hx1 : x ∈ Pq ((1 : ℤ) : ZMod 2) := by simpa using hx
        have hcomm := hPq.comm (1 : ℤ) (1 : ℤ) x x hx1 hx1
        have h := (superCommute_iff (1 : ℤ) (1 : ℤ) x x).mp hcomm
        have h2 : x * x = (-1 : ℤ) • (x * x) := by
          simpa using h
        have hneg : x * x = -(x * x) := by
          simpa only [neg_one_zsmul] using h2
        have hsum : x * x + x * x = 0 := (eq_neg_iff_add_eq_zero.mp hneg)
        have hzsmul : (2 : ℤ) • (x * x) = 0 := by
          rw [two_zsmul]; exact hsum
        haveI : HasUniqueDiv (R ⧸ J) := HasUniqueDiv.of_module_rat (R ⧸ J)
        have h2n : (2 : ℕ) • (x * x) = 0 := by
          rw [two_nsmul]
          exact hsum
        exact (HasUniqueDiv.nsmul_right_injective (M := R ⧸ J) (n := 2) (by decide))
          (by
            change (2 : ℕ) • (x * x) = (2 : ℕ) • (0 : R ⧸ J)
            rw [h2n]
            simp)
      have hcomm_zero : ∀ {b : ZMod 2} {x y : R ⧸ J},
          x ∈ Pq 0 → y ∈ Pq b → x * y = y * x := by
        intro b x y hx hy
        rcases ZMod.eq_zero_or_eq_one b with rfl | rfl
        · have hx' : x ∈ Pq ((0 : ℤ) : ZMod 2) := by simpa using hx
          have hy' : y ∈ Pq ((0 : ℤ) : ZMod 2) := by simpa using hy
          have h := (superCommute_iff (0 : ℤ) (0 : ℤ) x y).mp
            (hPq.comm (0 : ℤ) (0 : ℤ) x y hx' hy')
          simpa using h
        · have hx' : x ∈ Pq ((0 : ℤ) : ZMod 2) := by simpa using hx
          have hy' : y ∈ Pq ((1 : ℤ) : ZMod 2) := by simpa using hy
          have h := (superCommute_iff (0 : ℤ) (1 : ℤ) x y).mp
            (hPq.comm (0 : ℤ) (1 : ℤ) x y hx' hy')
          simpa using h
      have hsum_nil : ∀ {q : ZMod 2} {α : Type} (S0 : Finset α) (g0 : α → R ⧸ J),
          (∀ i ∈ S0, g0 i ∈ Pq q) → (∀ i ∈ S0, IsNilpotent (g0 i)) →
          IsNilpotent (S0.sum g0) := by
        intro q α S0 g0 hmem hnil
        by_cases hq : q = 0
        · subst hq
          classical
          induction S0 using Finset.induction_on with
          | empty => simp
          | insert a0 S1 ha1 ih =>
            have hga_mem : g0 a0 ∈ Pq 0 := hmem a0 (Finset.mem_insert_self _ _)
            have hga_nil : IsNilpotent (g0 a0) := hnil a0 (Finset.mem_insert_self _ _)
            have hsum_mem : (S1.sum g0) ∈ Pq 0 :=
              AddSubgroup.sum_mem (Pq 0) fun i hi => hmem i (Finset.mem_insert_of_mem hi)
            have hsum_nil_s : IsNilpotent (S1.sum g0) :=
              ih (fun i hi => hnil i (Finset.mem_insert_of_mem hi))
                 (fun i hi => hmem i (Finset.mem_insert_of_mem hi))
            have hcomm : Commute (g0 a0) (S1.sum g0) :=
              (commute_iff_eq _ _).mpr (hcomm_zero hga_mem hsum_mem)
            have hniladd := Commute.isNilpotent_add hcomm hga_nil hsum_nil_s
            simpa only [Finset.sum_insert ha1] using hniladd
        · have hq1 : q = 1 := by
            rcases ZMod.eq_zero_or_eq_one q with h | h
            · exact absurd h hq
            · exact h
          subst hq1
          have hmem_sum : (S0.sum g0) ∈ Pq 1 :=
            AddSubgroup.sum_mem (Pq 1) fun i hi => hmem i hi
          refine ⟨2, ?_⟩
          rw [pow_two]
          exact hsq_one hmem_sum
      have hmul_nil : ∀ {x y : R ⧸ J} {c d : ZMod 2},
          x ∈ Pq c → y ∈ Pq d → IsNilpotent x → IsNilpotent y →
          IsNilpotent (x * y) := by
        intro x y c d hx hy hnx hny
        rcases ZMod.eq_zero_or_eq_one c with rfl | rfl
        · have hcomm : Commute x y :=
            (commute_iff_eq _ _).mpr (hcomm_zero hx hy)
          exact Commute.isNilpotent_mul_right hcomm hnx
        · rcases ZMod.eq_zero_or_eq_one d with rfl | rfl
          · have hmem : x * y ∈ Pq 1 := by
              have hm := hPq.mul_mem _ _ _ _ hx hy
              simpa using hm
            refine ⟨2, ?_⟩
            rw [pow_two]
            exact hsq_one hmem
          · have hx2 := hsq_one hx
            have hy2 := hsq_one hy
            have hcomm : y * x = -(x * y) := by
              have hx' : x ∈ Pq ((1 : ℤ) : ZMod 2) := by simpa using hx
              have hy' : y ∈ Pq ((1 : ℤ) : ZMod 2) := by simpa using hy
              have h := (superCommute_iff (1 : ℤ) (1 : ℤ) y x).mp
                (hPq.comm (1 : ℤ) (1 : ℤ) y x hy' hx')
              simpa using h
            have hsq : (x * y) * (x * y) = 0 := by
              calc (x * y) * (x * y)
                  = x * (y * x) * y := by simp only [mul_assoc]
                _ = x * (-(x * y)) * y := by rw [hcomm]
                _ = -((x * x) * (y * y)) := by
                      rw [mul_neg, neg_mul]
                      congr 1
                      simp only [mul_assoc]
                _ = 0 := by rw [hx2, zero_mul, neg_zero]
            refine ⟨2, ?_⟩
            rw [pow_two]
            exact hsq
      have hzsmul_nil : ∀ (n : ℕ) {z : R ⧸ J}, IsNilpotent z →
          IsNilpotent (((-1 : ℤ) ^ n) • z) := by
        intro n z hz
        by_cases hn : Even n
        · rw [Even.neg_one_pow hn]
          simpa using hz
        · have ho : Odd n := Nat.not_even_iff_odd.mp (by simpa using hn)
          rw [Odd.neg_one_pow ho, neg_one_zsmul]
          exact hz.neg
      have hprod_nil_list : ∀ (l : List Index), (∀ j ∈ l, j ∈ s) → l ≠ [] →
          IsNilpotent ((l.map tQ).prod) := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd rfl h
        | cons j r ih =>
          intro hl hne
          cases r with
          | nil =>
            simpa using hnil_t j
          | cons k r' =>
            have htail : ∀ i ∈ k :: r', i ∈ s := fun i hi => hl i (by simp [hi])
            have hmemj : tQ j ∈ Pq (letterDeg deg j) := hmP j
            have hmemtail : (List.map tQ (k :: r')).prod ∈
                Pq ((List.map (letterDeg deg) (k :: r')).sum) :=
              list_prod_mem_parity hPq tQ (letterDeg deg) hmP (k :: r')
            have htailnil := ih htail (by simp)
            have := hmul_nil hmemj hmemtail (hnil_t j) htailnil
            simpa only [List.map_cons, List.prod_cons] using this
      let factsc : ℕ → R ⧸ J := fun m => f (algebraMap ℂ R ((m.factorial : ℂ)⁻¹))
      have hterm_facts : ∀ (b : I) (m : ℕ) (w : Fin m → ↥s),
          let word := List.ofFn (fun i : Fin m => (w i).1) ++ [l0, toLex (0, b)]
          let wp := wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
            ((fun x : ↥s => tQ x.1) ∘ w)
          let cc := CQ word
          (factsc m * (wp * cc) ∈ Pq (signDegree b) ∧
            IsNilpotent (factsc m * (wp * cc))) := by
        intro b m w
        dsimp only
        set word : List Index := List.ofFn (fun i : Fin m => (w i).1) ++ [l0, toLex (0, b)]
        set wp : R ⧸ J := wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
          ((fun x : ↥s => tQ x.1) ∘ w)
        set cc : R ⧸ J := CQ word
        have hwp_mem : wp ∈ Pq ((∑ i : Fin m, letterDeg deg (w i).1 : ℤ) : ZMod 2) := by
          have h := wordProd_mem hPq (fun i : Fin m => letterDeg deg (w i).1)
            (fun i : Fin m => tQ (w i).1) (fun i => hmP (w i).1)
          simpa only [wp, Function.comp_def] using h
        have hcc_mem : cc ∈ Pq 0 := hCQ_mem word
        have hmul_mem : wp * cc ∈ Pq (signDegree b) := by
          by_cases hc0 : cc = 0
          · rw [hc0, mul_zero]
            exact (Pq _).zero_mem
          · have hnotodd : ¬ Odd ((word.map (letterDeg deg)).sum) :=
              fun ho => hc0 (hrelQ.even word ho)
            have heven : Even ((word.map (letterDeg deg)).sum) :=
              Int.not_odd_iff_even.mp hnotodd
            have hz0 : (((word.map (letterDeg deg)).sum : ℤ) : ZMod 2) = 0 :=
              ZMod.intCast_eq_zero_iff_even.mpr heven
            have hword_sum : (word.map (letterDeg deg)).sum =
                (∑ i : Fin m, letterDeg deg (w i).1) + (deg b : ℤ) := by
              dsimp only [word]
              rw [List.map_append, List.sum_append]
              simp only [List.map_ofFn, List.sum_ofFn, List.map_cons, List.map_nil,
                List.sum_cons, List.sum_nil, Function.comp_def]
              have hl0 : letterDeg deg l0 = 0 := by
                simp [l0, letterDeg_toLex, hdeg1]
              have hb0 : letterDeg deg (toLex (0, b)) = (deg b : ℤ) := by
                simpa using letterDeg_toLex deg 0 b
              rw [hl0, hb0]
              simp only [add_zero, zero_add]
            have hzb : ((∑ i : Fin m, letterDeg deg (w i).1 : ℤ) : ZMod 2) =
                signDegree b := by
              have h := hz0
              rw [hword_sum] at h
              rw [Int.cast_add] at h
              have hdegcast : (((deg b : ℕ) : ℤ) : ZMod 2) = signDegree b := by
                simp only [signDegree, Int.cast_natCast]
              have hb : ((∑ i : Fin m, letterDeg deg (w i).1 : ℤ) : ZMod 2) +
                  signDegree b = 0 := by
                simpa only [hdegcast] using h
              calc ((∑ i : Fin m, letterDeg deg (w i).1 : ℤ) : ZMod 2)
                  = - signDegree b := eq_neg_of_add_eq_zero_left hb
                _ = signDegree b := hz2_neg _
            have hm := hPq.mul_mem _ _ _ _ hwp_mem hcc_mem
            simpa only [add_zero, hzb] using hm
        have hterm_mem : factsc m * (wp * cc) ∈ Pq (signDegree b) := by
          have hscP : factsc m ∈ Pq 0 := hconstP _
          have hm := hPq.mul_mem _ _ _ _ hscP hmul_mem
          simpa only [zero_add] using hm
        have hterm_nil : IsNilpotent (factsc m * (wp * cc)) := by
          have hwp_cc_nil : IsNilpotent (wp * cc) := by
            have hcomm_wp_cc : Commute wp cc :=
              (commute_iff_eq _ _).mpr (hrelQ.central word wp).symm
            by_cases hm0 : m = 0
            · subst hm0
              have hlist0 : List.ofFn (fun i : Fin 0 => (w i).1) = [] := by simp
              have hcc_nil : IsNilpotent cc := by
                have hsmall := data.small [l0, toLex (0, b)] (by simp)
                have hnil0 := hnil_of_topo hsmall
                simpa only [cc, word, hlist0, List.nil_append, CQ] using hnil0
              exact Commute.isNilpotent_mul_left hcomm_wp_cc hcc_nil
            · have hmpos : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
              have hwp_nil : IsNilpotent wp := by
                rw [show wp = wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                    ((fun x : ↥s => tQ x.1) ∘ w) from rfl, wordProd_def]
                simp only [Function.comp_def]
                have hlist : List.ofFn (fun i : Fin m => tQ (w i).1) =
                    (List.ofFn (fun i : Fin m => (w i).1)).map tQ := by
                  simp [List.ofFn_eq_map, List.map_map]
                rw [hlist]
                have hbase : IsNilpotent ((List.ofFn (fun i : Fin m => (w i).1)).map tQ).prod := by
                  refine hprod_nil_list _ ?_ ?_
                  · intro j hj
                    rw [List.mem_ofFn] at hj
                    obtain ⟨i, rfl⟩ := hj
                    exact (w i).2
                  · intro hnil
                    have hlen := congrArg List.length hnil
                    simp at hlen
                    omega
                refine hzsmul_nil _ ?_
                exact hbase
              exact Commute.isNilpotent_mul_right hcomm_wp_cc hwp_nil
          have hcomm_sc : Commute (factsc m) (wp * cc) :=
            (commute_iff_eq _ _).mpr (hcomm_zero (hconstP _) hmul_mem)
          exact Commute.isNilpotent_mul_left hcomm_sc hwp_cc_nil
        exact ⟨hterm_mem, hterm_nil⟩
      have hwe_eq (b : I) :
          wordEval deg CQ s K tQ [l0, toLex (0, b)] =
            ∑ m ∈ Finset.range (K + 1), ∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])) := by
        rw [wordEval_def, wordSeries_def]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [wordSum_def]
        change factsc m * (∑ w : Fin m → ↥s,
            wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
              ((fun x : ↥s => tQ x.1) ∘ w) *
            CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])) =
          ∑ w : Fin m → ↥s,
            factsc m *
              (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                ((fun x : ↥s => tQ x.1) ∘ w) *
              CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)]))
        simpa using (Finset.mul_sum (Finset.univ : Finset (Fin m → ↥s))
          (fun w : Fin m → ↥s =>
            wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                ((fun x : ↥s => tQ x.1) ∘ w) *
              CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)]))
          (factsc m))
      have hwe_nil_mem (b : I) :
          IsNilpotent (wordEval deg CQ s K tQ [l0, toLex (0, b)]) ∧
          wordEval deg CQ s K tQ [l0, toLex (0, b)] ∈ Pq (signDegree b) := by
        have hinner_mem : ∀ m : ℕ,
            (∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])))
            ∈ Pq (signDegree b) := by
          intro m
          exact AddSubgroup.sum_mem (Pq (signDegree b)) fun w _ => (hterm_facts b m w).1
        have hinner_nil : ∀ m : ℕ,
            IsNilpotent (∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)]))) := by
          intro m
          exact hsum_nil (q := signDegree b) (α := Fin m → ↥s)
            (S0 := Finset.univ)
            (g0 := fun w : Fin m → ↥s =>
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])))
            (fun w _ => (hterm_facts b m w).1)
            (fun w _ => (hterm_facts b m w).2)
        have houter_mem : (∑ m ∈ Finset.range (K + 1), ∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])))
            ∈ Pq (signDegree b) := by
          exact AddSubgroup.sum_mem (Pq (signDegree b)) fun m _ => hinner_mem m
        have houter_nil : IsNilpotent (∑ m ∈ Finset.range (K + 1), ∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)]))) := by
          exact hsum_nil (q := signDegree b) (α := ℕ)
            (S0 := Finset.range (K + 1))
            (g0 := fun m : ℕ => ∑ w : Fin m → ↥s,
              factsc m *
                (wordProd ((fun x : ↥s => letterDeg deg x.1) ∘ w)
                          ((fun x : ↥s => tQ x.1) ∘ w) *
                  CQ (List.ofFn (fun i => (w i).1) ++ [l0, toLex (0, b)])))
            (fun m _ => hinner_mem m)
            (fun m _ => hinner_nil m)
        rw [hwe_eq b]
        exact ⟨houter_nil, houter_mem⟩
      have hlead_nil (a' : I) : IsNilpotent (lead deg DQ CQ s K tQ l0 a') := by
        have hterm (b : I) :
            IsNilpotent (DQ a' b * wordEval deg CQ s K tQ [l0, toLex (0, b)]) ∧
            DQ a' b * wordEval deg CQ s K tQ [l0, toLex (0, b)] ∈ Pq (signDegree a') := by
          obtain ⟨hwnil, hwmem⟩ := hwe_nil_mem b
          have hDQmem := hDQ_mem a' b
          have hcom : Commute (DQ a' b) (wordEval deg CQ s K tQ [l0, toLex (0, b)]) :=
            (commute_iff_eq _ _).mpr
              (hrelQ.central_D a' b (wordEval deg CQ s K tQ [l0, toLex (0, b)]))
          have hnil := Commute.isNilpotent_mul_left hcom hwnil
          have hmem : DQ a' b * wordEval deg CQ s K tQ [l0, toLex (0, b)] ∈ Pq (signDegree a') := by
            by_cases hDQ0 : DQ a' b = 0
            · rw [hDQ0, zero_mul]
              exact (Pq _).zero_mem
            · have hpar : signDegree b = signDegree a' := by
                dsimp only [signDegree]
                by_cases ha0 : Odd (deg a')
                · have hb0 : Odd (deg b) := (hrelQ.parity_D a' b hDQ0).mp ha0
                  rw [ZMod.natCast_eq_one_iff_odd.mpr ha0,
                    ZMod.natCast_eq_one_iff_odd.mpr hb0]
                · have hb0 : ¬ Odd (deg b) :=
                    fun hb0 => ha0 ((hrelQ.parity_D a' b hDQ0).mpr hb0)
                  rw [ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp ha0),
                    ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hb0)]
              have hm := hPq.mul_mem _ _ _ _ hDQmem hwmem
              have hzero : (0 : ZMod 2) + signDegree b = signDegree a' := by
                rw [zero_add, hpar]
              simpa only [hzero] using hm
          exact ⟨hnil, hmem⟩
        rw [lead_def]
        have hsum := hsum_nil (q := signDegree a') (α := I) (S0 := Finset.univ)
          (g0 := fun b : I => DQ a' b * wordEval deg CQ s K tQ [l0, toLex (0, b)])
          (fun b _ => (hterm b).2) (fun b _ => (hterm b).1)
        simpa using hsum
      have hnil_second : IsNilpotent (f (second t l0 (-1) a)) := by
        rw [hsec_lead a]
        exact hlead_nil a
      exact hnil_second
    obtain ⟨N, hN⟩ := hnilQ
    have hpow_mem : ∀ m ≥ N, (second t l0 (-1) a) ^ m ∈ J := by
      intro m hm
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change Ideal.Quotient.mk J ((second t l0 (-1) a) ^ m) = 0
      rw [map_pow]
      have hsplit : (Ideal.Quotient.mk J (second t l0 (-1) a)) ^ m =
          (Ideal.Quotient.mk J (second t l0 (-1) a)) ^ N *
            (Ideal.Quotient.mk J (second t l0 (-1) a)) ^ (m - N) := by
        rw [← pow_add, Nat.add_sub_of_le hm]
      rw [hsplit, hN, zero_mul]
    exact Filter.eventually_atTop.mpr ⟨N, fun m hm => hJsub (hpow_mem m hm)⟩
  have hτ_wt : ofWeight (2, 0) τ := by
    intro n a
    dsimp only [τ]
    split_ifs with hn
    · subst n
      have hl0 : ofLex l0 = ((0 : ℕ), one) := by
        dsimp only [l0]
        rfl
      have hfst : l0.1 = 0 := by
        rw [show l0.1 = (ofLex l0).1 from rfl, hl0]
      have hsnd : l0.2 = one := by
        rw [show l0.2 = (ofLex l0).2 from rfl, hl0]
      have hw : ((deg l0.2 : ℤ) + 2 * (l0.1 : ℤ), signDegree l0.2) = (0, 0) := by
        apply Prod.ext
        · simp [hfst, hsnd, hdeg1]
        · simp [hfst, hsnd, signDegree, hdeg1]
      have hsec_wt0 : ofWeight (0, 0) (second t l0) := by
        have h := (hres l0).2
        rwa [hw] at h
      have h := hsec_wt0 (-1) a
      have h1 : (0 : ℤ) - (deg a : ℤ) - 2 * (-1) = (2 : ℤ) - (deg a : ℤ) - 2 * 0 := by omega
      rw [h1] at h
      exact h
    · exact zero_mem _
  have hτ_fin_bound : ∀ U ∈ nhds (0 : R), {j : ℤ × I | τ j.1 j.2 ∉ U}.Finite := by
    intro U hU
    have hU0 : (0 : R) ∈ U := mem_of_mem_nhds hU
    let Tset : Set I := {a | second t l0 (-1) a ∉ U}
    have hT : Tset.Finite := by
      refine ((hres l0).1.1 U hU).preimage (f := fun a : I => ((-1 : ℤ), a)) ?_
      intro x _ y _ h
      exact congrArg Prod.snd h
    refine (hT.image (fun a : I => ((0 : ℤ), a))).subset ?_
    intro j hj
    have hj0 : j.1 = 0 := by
      by_contra hne
      apply hj
      dsimp only [τ]
      rw [if_neg hne]
      exact hU0
    have hj' : second t l0 (-1) j.2 ∉ U := by
      simpa [τ, hj0] using hj
    exact ⟨j.2, hj', Prod.ext hj0.symm rfl⟩
  have hτ_wt_bound : ∃ W : Finset (ℤ × ZMod 2), ∀ n a, τ n a ∈
      ⨆ w ∈ W, grading (w.1 - deg a - 2 * n, w.2 - signDegree a) := by
    refine ⟨{((2 : ℤ), (0 : ZMod 2))}, fun n a => ?_⟩
    simp only [Finset.mem_singleton, iSup_iSup_eq_left]
    exact hτ_wt n a
  have hτ_comp : completed τ := ⟨hτ_fin_bound, hτ_wt_bound⟩
  have hτ_pos : pos τ = τ := by
    funext n a
    dsimp only [pos, τ]
    by_cases hn : n < 0
    · have hne : n ≠ 0 := by omega
      rw [if_pos hn, if_neg hne]
    · rw [if_neg hn]
  have hτ_small : small τ := by
    intro n a
    dsimp only [τ]
    by_cases hn : n = 0
    · subst n
      exact hsec_small a
    · rw [if_neg hn]
      exact IsTopologicallyNilpotent.zero
  change τ ∈ primaries
  refine ⟨⟨⟨hτ_comp, hτ_pos⟩, hτ_wt, hτ_small⟩, ?_⟩
  intro n hn a
  dsimp only [τ]
  rw [if_neg hn]

end HodgeAtoms.FormalRuling
