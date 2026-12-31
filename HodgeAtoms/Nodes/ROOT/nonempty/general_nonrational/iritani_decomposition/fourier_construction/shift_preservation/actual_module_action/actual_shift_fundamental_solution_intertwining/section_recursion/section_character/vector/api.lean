module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.space
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import all HodgeAtoms.Nodes.«def».iritani.seidel_space.space
import all HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability_public.padNonzero.api
import Mathlib.Data.Nat.Pairing

public noncomputable section

namespace HodgeAtoms
attribute [local instance high] SubMulAction.mulAction
open scoped ComplexConjugate
local notation "V[" n "]" => (Units.nonZeroSubMul ℂ (Fin ((n) + 1) → ℂ) : Type)

local instance (priority := high) seidelBulkVectorSMul (n : ℕ) : HSMul ℂˣ V[n] V[n] :=
  inferInstanceAs (HSMul ℂˣ V[n] V[n])

theorem seidelBulkDual :
    ∃ d : ∀ n : ℕ, C(V[n], V[n]),
      (∀ n (s : ℂˣ) (v : V[n]), d n (s • v) = s⁻¹ • d n v) ∧
      ∀ n m (h : n ≤ m) (v : V[n]), d m (padNonzero h v) = padNonzero h (d n v) := by
  have hn {n : ℕ} (x : V[n]) : (‖x.val‖ : ℂ) ≠ 0 := by
    exact_mod_cast norm_ne_zero_iff.mpr x.property
  let f (n : ℕ) (x : V[n]) (i : Fin (n+1)) : ℂ := conj (x.val i) / (‖x.val‖ : ℂ)^2
  have nz (n : ℕ) (x : V[n]) : f n x ≠ 0 := by
    intro he
    apply x.property
    funext i
    have h : conj (x.val i) / (‖x.val‖ : ℂ)^2 = 0 := congrFun he i
    simpa using (div_eq_zero_iff.mp h).resolve_right (pow_ne_zero _ (hn x))
  have ct (n : ℕ) : Continuous (f n) := by
    apply continuous_pi
    intro i
    exact ((continuous_apply i |>.comp continuous_subtypeVal).star).div
      ((Complex.continuous_ofReal.comp continuous_subtypeVal.norm).pow 2)
      (fun x => pow_ne_zero _ (hn x))
  refine ⟨fun n => ⟨fun x => ⟨f n x, nz n x⟩, (ct n).subtype_mk _⟩, ?_, ?_⟩
  · intro n s v
    apply Subtype.ext
    funext i
    change conj ((s : ℂ) * v.val i) / (‖(s : ℂ) • v.val‖ : ℂ)^2 =
      (↑(s⁻¹) : ℂ) * (conj (v.val i) / (‖v.val‖ : ℂ)^2)
    rw [norm_smul, Complex.ofReal_mul, mul_pow, ← Complex.mul_conj', map_mul,
      Units.val_inv_eq_inv_val]
    have hs := s.ne_zero
    have hc : conj (s : ℂ) ≠ 0 := by simp
    have hv := hn v
    field_simp
  · intro n m h v
    have hp : ‖(padNonzero h v).val‖ = ‖v.val‖ := by
      have he : (padNonzero h v).val =
          Function.extend (Fin.castLE (Nat.add_le_add_right h 1)) v.val 0 := by simp [padNonzero]
      rw [he]
      exact Function.FactorsThrough.norm_extend_zero
        (fun _ _ e => congrArg v.val (Fin.castLE_injective _ e))
    apply Subtype.ext
    funext i
    change f m (padNonzero h v) i =
      (padNonzero h (⟨f n v, nz n v⟩ : V[n])).val i
    rw [padNonzero_apply]
    unfold f
    rw [hp, padNonzero_apply]
    split <;> simp

theorem seidelBulkTensor :
    ∃ (p : ℕ → ℕ → ℕ) (f : ∀ n m, C(V[n] × V[m], V[p n m])),
      p 0 (p 0 1) = 1 ∧ (∀ n m, n ≤ p n m) ∧
      (∀ n m (s t : ℂˣ) (x : V[n]) (y : V[m]),
        f n m (s • x, t • y) = (s*t) • f n m (x,y)) ∧
      ∀ n m n' m' (hn : n ≤ n') (hm : m ≤ m'),
        ∃ h : p n m ≤ p n' m', ∀ (x : V[n]) (y : V[m]),
          f n' m' (padNonzero hn x, padNonzero hm y) = padNonzero h (f n m (x,y)) := by
  have mono {n m n' m' : ℕ} (h : n ≤ n') (k : m ≤ m') :
      Nat.pair n m ≤ Nat.pair n' m' := by
    apply le_trans (b := Nat.pair n' m)
    · rcases h.eq_or_lt with rfl|h
      · exact le_rfl
      exact (Nat.pair_lt_pair_left _ h).le
    · rcases k.eq_or_lt with rfl|k
      · exact le_rfl
      exact (Nat.pair_lt_pair_right _ k).le
  let a (n : ℕ) (x : V[n]) (i : ℕ) := if h : i < n+1 then x.val ⟨i,h⟩ else 0
  have ct (n i : ℕ) : Continuous (fun x : V[n] => a n x i) := by
    unfold a
    split
    · exact (continuous_apply _).comp continuous_subtypeVal
    exact continuous_const
  let b (n m : ℕ) (z : V[n] × V[m]) (i : ℕ) :=
    a n z.1 (Nat.unpair i).1 * a m z.2 (Nat.unpair i).2
  have nz (n m : ℕ) (z : V[n] × V[m]) :
      (fun i : Fin (Nat.pair n m + 1) => b n m z i.val) ≠ 0 := by
    intro he
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (show z.1.val ≠ 0 from z.1.property)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (show z.2.val ≠ 0 from z.2.property)
    have hz := congrFun he ⟨Nat.pair i.val j.val, Nat.lt_succ_of_le
      (mono (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt))⟩
    exact mul_ne_zero hi hj (by simpa [b,a,Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt] using hz)
  let f (n m : ℕ) : C(V[n] × V[m], V[Nat.pair n m]) :=
    ⟨fun z => ⟨_, nz n m z⟩, (continuous_pi fun (i : Fin (Nat.pair n m + 1)) =>
      ((ct n (Nat.unpair i.val).1).comp continuous_fst).mul
        ((ct m (Nat.unpair i.val).2).comp continuous_snd)).subtype_mk _⟩
  refine ⟨Nat.pair, f, by decide, Nat.left_le_pair, ?_, ?_⟩
  · have hs (n : ℕ) (x : V[n]) (s : ℂˣ) (i : ℕ) :
        a n (s • x) i = (s : ℂ) * a n x i := by
      unfold a
      split
      · rfl
      · simp
    intro n m s t x y
    apply Subtype.ext
    funext i
    change b n m (s • x, t • y) i.val = (s : ℂ) * (t : ℂ) * b n m (x,y) i.val
    simp only [b, hs, mul_mul_mul_comm (s : ℂ) _ (t : ℂ)]
  · have hp {n m : ℕ} (h : n ≤ m) (x : V[n]) (i : ℕ) :
        a m (padNonzero h x) i = a n x i := by
      unfold a
      split
      · rw [padNonzero_apply]
      · rw [dite_eq_right (by omega)]
    intro n m n' m' hn hm
    refine ⟨mono hn hm, fun x y => ?_⟩
    apply Subtype.ext
    funext i
    rw [padNonzero_apply]
    change b n' m' (padNonzero hn x, padNonzero hm y) i.val = _
    simp only [b, hp]
    split
    · rfl
    · by_cases h : (Nat.unpair i.val).1 < n+1
      · have k : ¬ (Nat.unpair i.val).2 < m+1 := by
          intro k
          have he := mono (Nat.le_of_lt_succ h) (Nat.le_of_lt_succ k)
          rw [Nat.pair_unpair] at he
          omega
        simp only [a, dite_eq_right k, mul_zero]
      simp only [a,dite_eq_right h,zero_mul]

theorem seidelBulkPair :
    ∃ f : ∀ n, C(V[n] × SeidelVector, V[n+1]),
      (∀ n (s b : ℂˣ) (x : V[n]) (v : SeidelVector),
        f n (b • x, s • scaleSecondCoordinate b v) = (s*b) • f n (x,v)) ∧
      ∀ n m (h : n ≤ m) (x : V[n]) (v : SeidelVector),
        f m (padNonzero h x,v) = padNonzero (Nat.succ_le_succ h) (f n (x,v)) := by
  let w (n : ℕ) (z : V[n] × SeidelVector) : Fin (n+1+1) → ℂ :=
    Fin.cons (z.2.val 1) (fun i => z.2.val 0 * z.1.val i)
  have nz (n : ℕ) (z : V[n] × SeidelVector) : w n z ≠ 0 := by
    intro e
    apply z.2.property
    funext i
    fin_cases i
    · obtain ⟨j,hj⟩ := Function.ne_iff.mp (show z.1.val ≠ 0 from z.1.property)
      have h : z.2.val 0 * z.1.val j = 0 := by simpa [w] using congrFun e j.succ
      exact (mul_eq_zero.mp h).resolve_right hj
    · simpa [w] using congrFun e 0
  have ct (n : ℕ) : Continuous (w n) := by
    apply continuous_pi
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [w, Fin.cons_zero]
      exact (continuous_apply _).comp (continuous_subtypeVal.comp continuous_snd)
    · simp only [w, Fin.cons_succ]
      exact ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_snd)).mul
        ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst))
  let f (n : ℕ) : C(V[n] × SeidelVector, V[n+1]) :=
    ⟨fun z => ⟨_,nz n z⟩, (ct n).subtype_mk _⟩
  refine ⟨f, ?_, ?_⟩
  · intro n s b x v
    apply Subtype.ext
    funext i
    change w n (b • x, s • scaleSecondCoordinate b v) i =
      (s : ℂ) * (b : ℂ) * w n (x,v) i
    refine Fin.cases ?_ (fun j => ?_) i
    · change (s : ℂ) * ((b : ℂ) * v.val 1) = (s : ℂ) * (b : ℂ) * v.val 1
      rw [mul_assoc]
    · simp only [w, Fin.cons_succ]
      change (s : ℂ) * v.val 0 * ((b : ℂ) * x.val j) = _
      ring
  · intro n m h x v
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [padNonzero_apply, dite_eq_left (by simp)]
      rfl
    · rw [padNonzero_apply]
      change w m (padNonzero h x,v) j.succ = _
      simp only [w, Fin.cons_succ, padNonzero_apply, Fin.val_succ]
      split_ifs with h₁ h₂ h₃
      · change v.val 0 * x.val ⟨j.val,h₁⟩ = w n (x,v) (Fin.succ ⟨j.val,h₁⟩)
        unfold w
        rw [Fin.cons_succ]
      · omega
      · omega
      · simp

/-- Compatible nonzero vectors for the classifying map on the finite
loop torus approximations. The scalar acting on the Seidel vector and the
two external torus coordinates give the combined character s^k times t. -/
theorem seidelBulkVectorFamily (k : ℤ) (hk : k = -1 ∨ k = 1) :
    ∃ (m : ℕ → ℕ) (w : ∀ n, C(TorusVectors Bool n × SeidelVector, V[m n])),
      m 0 = 2 ∧ (∀ n, n ≤ m n) ∧
      (∀ n (s : ℂˣ) (t : Bool → ℂˣ) (u : TorusVectors Bool n) (v : SeidelVector),
        w n (t • u, s • scaleSecondCoordinate (t false) v) =
          (t true * s ^ k) • w n (u,v)) ∧
      ∀ n n' (h : n ≤ n'), ∃ h' : m n ≤ m n',
        ∀ (u : TorusVectors Bool n) (v : SeidelVector),
          w n' ((fun i => padNonzero h (u i)),v) = padNonzero h' (w n (u,v)) := by
  obtain ⟨d,ds,dp⟩ := seidelBulkDual
  obtain ⟨p,f,p0,pl,fs,fp⟩ := seidelBulkTensor
  obtain ⟨a,as',ap⟩ := seidelBulkPair
  let r n := p n (p n (n+1))
  let m n := r n + 1
  have padct (n : ℕ) : Continuous (fun x : V[r n] => padNonzero (Nat.le_succ (r n)) x) :=
    ((Function.ExtendByZero.continuousLinearMap ℂ ℂ (Fin.castLE
      (Nat.add_le_add_right (Nat.le_succ (r n)) 1))).continuous.comp continuous_subtypeVal).subtype_mk _
  have ps {n m : ℕ} (h : n ≤ m) (s : ℂˣ) (v : V[n]) :
      padNonzero h (s • v) = s • padNonzero h v := by
    apply Subtype.ext
    exact map_smul (Function.ExtendByZero.continuousLinearMap ℂ ℂ
      (Fin.castLE (Nat.add_le_add_right h 1))) (s : ℂ) v.val
  have pp {n m l : ℕ} (h : n ≤ m) (i : m ≤ l) (v : V[n]) :
      padNonzero i (padNonzero h v) = padNonzero (h.trans i) v := by
    apply Subtype.ext
    funext j
    simp only [padNonzero_apply]
    split
    · rfl
    · rw [dite_eq_right (by omega)]
  let q (n : ℕ) (z : TorusVectors Bool n × SeidelVector) :=
    a n (z.1 false, z.2)
  have cq (n : ℕ) : Continuous (q n) :=
    (a n).continuous.comp (((continuous_apply false).comp continuous_fst).prodMk continuous_snd)
  let g (n : ℕ) (z : TorusVectors Bool n × SeidelVector) :=
    if k = 1 then f n (n+1) (d n (z.1 false), q n z)
    else f n (n+1) (z.1 false, d (n+1) (q n z))
  have cg (n : ℕ) : Continuous (g n) := by
    unfold g
    split
    · exact (f n _).continuous.comp (((d n).continuous.comp
        ((continuous_apply false).comp continuous_fst)).prodMk (cq n))
    · exact (f n _).continuous.comp (((continuous_apply false).comp continuous_fst).prodMk
        ((d _).continuous.comp (cq n)))
  let w (n : ℕ) : C(TorusVectors Bool n × SeidelVector, V[m n]) :=
    ⟨fun z => padNonzero (Nat.le_succ (r n)) (f n _ (z.1 true,g n z)),
      (padct n).comp ((f n _).continuous.comp
        (((continuous_apply true).comp continuous_fst).prodMk (cg n)))⟩
  refine ⟨m,w,by simp [m,r,p0],fun n => (pl n _).trans (Nat.le_succ _),?_,?_⟩
  · intro n s t u v
    have hg : g n (t • u, s • scaleSecondCoordinate (t false) v) = s ^ k • g n (u,v) := by
      rcases hk with h|h
      · simp only [g,q,h,show (-1:ℤ) ≠ 1 by decide, ite_false, torusVectors_smul_apply,
          as', ds, fs, zpow_neg_one]
        rw [show t false * (s * t false)⁻¹ = s⁻¹ by group]
      · simp only [g,q,h,ite_true,torusVectors_smul_apply,as',ds,fs,zpow_one]
        rw [show (t false)⁻¹ * (s * t false) = s by rw [mul_comm s, inv_mul_cancel_left]]
    change padNonzero (Nat.le_succ (r n)) (f n _ ((t • u) true,
      g n (t • u, s • scaleSecondCoordinate (t false) v))) = _
    rw [torusVectors_smul_apply, hg, fs, ps]
    rfl
  · intro n n' h
    obtain ⟨i,hi⟩ := fp _ _ _ _ h (Nat.succ_le_succ h)
    obtain ⟨j,hj⟩ := fp _ _ _ _ h i
    refine ⟨Nat.succ_le_succ j, fun u v => ?_⟩
    have hg : g n' ((fun a => padNonzero h (u a)),v) = padNonzero i (g n (u,v)) := by
      simp only [g,q,ap,dp]
      split <;> rw [hi]
    change padNonzero (Nat.le_succ (r n')) (f n' _ (padNonzero h (u true),
      g n' ((fun a => padNonzero h (u a)),v))) =
      padNonzero (Nat.succ_le_succ j) (padNonzero (Nat.le_succ (r n)) (f n _ (u true,g n (u,v))))
    rw [hg,hj,pp,pp]

end HodgeAtoms
