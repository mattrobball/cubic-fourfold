module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_ring
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.family_value
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.exponent_cone
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_data
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.solution_degree
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.gaussian_moments
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.glue.setup
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.variable_change
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Laurent
public import HodgeAtoms.Nodes.«def».iritani.divisor_transform.taylor_seed
import HodgeAtoms.Nodes.«def».iritani.divisor_chamber.extend_pair
import Mathlib.Tactic
import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.masterCenterGaussian_finite.heat_setup
import HodgeAtoms.Nodes.«def».iritani.ordinary_fourier_solution_bulk_derivative.koszul.api
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Ring

public noncomputable section

open scoped Classical
open PowerSeries

namespace HodgeAtoms

/-- The marked inverse-degree cone carries the Taylor recurrence of the
divisor transform with a factored initial face. -/
theorem divisor_marked_seed
    {N_grp B U' H : Type} [AddCommGroup N_grp] [LinearOrder B] [LinearOrder U']
    [Ring H] [Algebra ℂ H]
    (D : AddSubmonoid N_grp)
    (U : Finset B)
    (weight lambdaPower : B → ℤ)
    (s ε : U') (hsε : s ≠ ε) (ι : ↥U ↪o U')
    (hs_not_range : s ∉ Set.range ι) (hε_not_range : ε ∉ Set.range ι)
    (hrange_U' : ∀ a : U', a ∉ Set.range ι → a = s ∨ a = ε)
    (θ' : U' → ℤ) (hθ'_ι : ∀ u : ↥U, θ' (ι u) = weight u.1)
    (hθ'_s : θ' s = 2) (hθ'_ε : θ' ε = 2)
    (hA₀ : ∀ x ∈ glueCone D U, {fs : List ((N_grp × ℤ) × (↥U →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ glueCone D U ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (A' : AddSubmonoid ((N_grp × ℤ) × (U' →₀ ℕ)))
    (hcone : ∀ g, g ∈ A' ↔ g.1.1 ∈ D ∧ (g.2 s : ℤ) + 2 * (g.2 ε : ℤ) ≤ g.1.2)
    (hA' : ∀ x ∈ A', {fs : List ((N_grp × ℤ) × (U' →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ A' ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (ν ρHom : N_grp →+ ℤ) (hν_even : ∀ d : N_grp, Even (ν d))
    (wtL : (N_grp × ℤ) →+ ℤ) (hwtL_apply : ∀ l : N_grp × ℤ, wtL l = ν l.1 - 2 * l.2)
    (wt' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hwt'_apply : ∀ (l : N_grp × ℤ) (m : U' →₀ ℕ),
      wt' (l, m) = wtL l + m.sum (fun a e => (e : ℤ) * θ' a))
    {N_b : ℕ} (b : Module.Basis (Fin N_b) ℂ H) (deg : Fin N_b → ℕ)
    (u₀ r₀ : Fin N_b) (hbu : b u₀ = 1) (hdu : deg u₀ = 0) (hdr_ev : Even (deg r₀))
    (Hc : ℤ → Submodule ℂ H)
    (S : Fin N_b → ↥D × (Fin N_b →₀ ℕ) → ℕ → H) (wD : ↥D → ℤ)
    (hSu : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P u₀ : ℂ) + 1) • S t (d, P + Finsupp.single u₀ 1) k =
        if k = 0 then 0 else S t (d, P) (k - 1))
    (δ : ↥D → ℂ) (N_op : H →ₗ[ℂ] H) (ηr_coeff : ℂ)
    (hSr : ∀ t d (P : Fin N_b →₀ ℕ) k,
      ((P r₀ : ℂ) + 1) • S t (d, P + Finsupp.single r₀ 1) k =
        δ d • S t (d, P) k + if k = 0 then 0 else N_op (S t (d, P) (k - 1)))
    (hηr_deg : ηr_coeff ≠ 0 → deg r₀ = 2)
    (hδ_eq : ∀ d : ↥D, -(ρHom d.val : ℂ) = δ d * ηr_coeff)
    (rk' : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ)
    (hSD' : SolutionData (familyTwist θ' A' hA') Hc wt' rk'
      (novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
      S b (fun i => (deg i : ℤ)) wD)
    (rk₀ : ((N_grp × ℤ) × (↥U →₀ ℕ)) →+ ℤ)
    (hSD₀ : SolutionData (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
      Hc (glueWeight ν weight U) rk₀
      (novikovSeries (fun u : ↥U => weight u.1) (glueCone D U) hA₀
        (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
      S b (fun i => (deg i : ℤ)) wD)

    {R : Type} [CommRing R] [Algebra ℚ R] [Algebra ℂ R]
    (inc : LaurentPolynomial R →+* LaurentPolynomial H)
    (hC : ∀ a : ℂ, inc (algebraMap ℂ (LaurentPolynomial R) a) =
      LaurentPolynomial.C (algebraMap ℂ H a))
    (ht : ∀ j : ℤ, inc (LaurentPolynomial.T j) = LaurentPolynomial.T j)
    (e : LaurentPolynomial R) (A : H) (he : inc e = LaurentPolynomial.C A)
    (hN : ∀ (j : ℕ) x, ηr_coeff^j • (N_op^j) x = A^j * x)
    (V : ↥D → (↥U →₀ ℕ) → LaurentSeries (LaurentPolynomial H))
    (off : N_grp → (↥U →₀ ℕ) → ℤ)
    (hoff : ∀ d m, off d m = ρHom d - m.sum (fun u n => (n : ℤ) * lambdaPower u.1))
    (hV : ∀ (d : ↥D) m j, j < off d.val m → (V d m).coeff j = 0)
    (τ₀ : (N_grp × ℤ) × (↥U →₀ ℕ) → H)
    (v₀ : (N_grp × ℤ) × (↥U →₀ ℕ) → Polynomial H)
    (hFP₀ : FactorPair (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
      Hc (glueWeight ν weight U) 1 τ₀ v₀)
    (hMV₀ : ∀ (d : ↥D) (L : ℤ) (m : ↥U →₀ ℕ) (p : ℤ),
      familyValue (familyTwist (fun u : ↥U => weight u.1) (glueCone D U) hA₀)
        (novikovSeries (fun u : ↥U => weight u.1) (glueCone D U) hA₀
          (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
        S b τ₀ v₀ ((d.val, L), m) p =

        ((V d m).coeff (L + off d.val m)).coeff p) :
    let T := familyTwist θ' A' hA'
    ∃ W : (N_grp × ℤ) × (U' →₀ ℕ) → ℤ → H,
      (∀ g, ¬(g ∈ T.K ∧ T.good g) → ∀ z, W g z = 0) ∧
      (∀ g z, ((g.2 ε : ℂ) + 1) • W (g + (0,Finsupp.single ε 1)) (z-1) =
        ∑ k ∈ Finset.Icc (2 : ℕ) g.1.2.toNat, (((g.2 s+k).choose k : ℕ) : ℂ) •
          W (g + (0,Finsupp.single s k)) (z-k)) ∧
      (∃ τ v, FactorPair T Hc wt' 1 τ v ∧ ∀ g, g.2 ε = 0 → ∀ z,
        familyValue T (novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1))
          S b τ v g z = W g z) ∧
      ∀ (d : ↥D) (n : ℤ) (m : ↥U →₀ ℕ), (∀ u, Odd (weight u.1) → m u ≤ 1) → ∀ z,
        ((divisorTransform (inc e) ((scalarDelSeries e).map inc * V d m)).coeff
          (n + off d.val m)).coeff z =
          ∑ j ∈ Finset.range (n.toNat+1),
            W ((d.val,n+j),m.embDomain ι.toEmbedding + Finsupp.single ε j) z := by
  intro T
  let y (d : ↥D) m (L : ℤ) := (V d m).coeff (L + off d.val m)
  obtain ⟨τ,v,hp,hv⟩ := divisor_ext_push D U weight s ε ι hs_not_range hε_not_range
    hrange_U' θ' hθ'_ι hθ'_s hθ'_ε hA₀ A' hcone hA' ν wtL hwtL_apply wt' hwt'_apply
    b deg Hc rk₀ S wD hSD₀ y τ₀ v₀ hFP₀ hMV₀
  let E_χ' := novikovSeries θ' A' hA' (fun d : ↥D => (d.val, (0 : ℤ))) (fun _ => 1)
  have hs_even : ¬ Odd (θ' s) := by rw [hθ'_s]; decide
  have hε_even : ¬ Odd (θ' ε) := by rw [hθ'_ε]; decide
  have heven_not_range : ∀ a : U', a ∉ Set.range ι → ¬ Odd (θ' a) := fun a ha => by
    rcases hrange_U' a ha with rfl | rfl
    · exact hs_even
    · exact hε_even
  have hwtL_even : ∀ l : N_grp × ℤ, Even (wtL l) := fun l => by
    rw [hwtL_apply]
    exact (hν_even l.1).sub (even_two_mul l.2)
  let gs : (N_grp × ℤ) × (U' →₀ ℕ) := ((0, 1), Finsupp.single s 1)
  let σ : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℕ :=
    (Finsupp.applyAddHom s).comp (AddMonoidHom.snd (N_grp × ℤ) (U' →₀ ℕ))
  have hσ_gs : σ gs = 1 := Finsupp.single_eq_same
  have hgs_sgnl : ∀ p, (familyTwist θ' A' hA').sgn gs p = 1 := fun p => by
    rw [familyTwist_sgn, bulkCrossExp_def]
    have hz : (Finsupp.single s 1 : U' →₀ ℕ).sum (fun j n => n *
        p.2.sum (fun k nk => if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then nk else 0)) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjs : j = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hj)
      rw [hjs]
      have hz2 : (∑ x ∈ p.2.support,
          if Odd (θ' s) ∧ Odd (θ' x) ∧ x < s then p.2 x else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => ite_eq_right fun h => hs_even h.1
      rw [hz2, mul_zero]
    rw [hz, pow_zero]
  have hgs_sgnr : ∀ p, (familyTwist θ' A' hA').sgn p gs = 1 := fun p => by
    rw [familyTwist_sgn, bulkCrossExp_def]
    have hz : p.2.sum (fun j n => n * (Finsupp.single s 1 : U' →₀ ℕ).sum (fun k nk =>
        if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then nk else 0)) = 0 := by
      simp only [Finsupp.sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hz2 : (∑ k ∈ (Finsupp.single s 1 : U' →₀ ℕ).support,
          if Odd (θ' j) ∧ Odd (θ' k) ∧ k < j then (Finsupp.single s 1 : U' →₀ ℕ) k else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hks : k = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
        rw [hks]
        exact ite_eq_right fun h => hs_even h.2.1
      rw [hz2, mul_zero]
    rw [hz, pow_zero]
  let P := N_grp × (↥U →₀ ℕ)
  let a (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : P := (g.1.1,restrictBulk ι g.2)
  let ok (p : P) := p.1 ∈ D ∧ ∀ u, Odd (weight u.1) → p.2 u ≤ 1
  let lo (p : P) := off p.1 p.2
  let F (p : P) := if hd : p.1 ∈ D then V ⟨p.1,hd⟩ p.2 else 0
  let x : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ := (AddMonoidHom.snd N_grp ℤ).comp (AddMonoidHom.fst _ _)
  have hx' (g : (N_grp × ℤ) × (U' →₀ ℕ)) : x g = g.1.2 := rfl
  let t (j : ℕ) : ((N_grp × ℤ) × (U' →₀ ℕ)) := ((0,j),0)
  let κ : ((N_grp × ℤ) × (U' →₀ ℕ)) →+ ℤ := {
    toFun := fun g => -(g.1.2 + lo (a g))
    map_zero' := by simp [lo,a,hoff]
    map_add' := by
      intro p q
      simp only [a,lo,hoff,Prod.fst_add,Prod.snd_add,map_add]
      rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]
      ring }
  have had (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : (g ∈ T.K ∧ T.good g) ↔
      ok (a g) ∧ (σ g : ℤ) + 2 * (g.2 ε : ℤ) ≤ x g := by
    rw [familyTwist_mem_K,hcone,familyTwist_good,
      ← good_restrict_iff ι (fun u => weight u.1) θ' hθ'_ι heven_not_range]
    exact and_right_comm
  have hgs (i : ℕ) : i • gs = (((0,i), Finsupp.single s i) : ((N_grp × ℤ) × (U' →₀ ℕ))) := by
    simp [gs,Prod.smul_mk]
  have hgk (i : ℕ) : i • gs ∈ T.K ∧ T.good (i • gs) := by
    rw [hgs,had]
    simp [ok,a,σ,hx',restrictBulk_single_of_notMem ι s hs_not_range,
      Finsupp.single_eq_of_ne hsε.symm]
  have hgs1 : gs ∈ T.K := by simpa using (hgk 1).1
  have hgsw : wt' gs = 0 := by
    unfold gs
    rw [hwt'_apply,hwtL_apply,Finsupp.sum_single_index (by simp),hθ'_s]
    simp
  have hgr (i : ℕ) (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : T.sgn g (i • gs) = 1 := by
    induction i with
    | zero => rw [zero_smul,T.sgn_zero_right]
    | succ i ih => rw [succ_nsmul,T.sgn_add_right,ih,hgs_sgnr,one_mul]
  have hE (d : ↥D) : ∃ p ∈ T.K, ∃ c : ℂ, (κ p : ℂ) = δ d * ηr_coeff ∧
      ∀ g, (E_χ' d).coeff g = @ite ℂ (g = p) (Classical.propDecidable _) c 0 := by
    have hmem : ((d.val, (0 : ℤ)), (0 : U' →₀ ℕ)) ∈ T.K :=
      (familyTwist_mem_K _ _ _ _).mpr ((hcone _).mpr ⟨d.2,by simp⟩)
    refine ⟨_,hmem,1,?_,?_⟩
    · simp [κ,lo,a,hoff,hδ_eq]
    · intro g
      unfold E_χ'
      rw [novikovSeries_def,familySeries_coeff]
      by_cases heq : g = ((d.val,0),0)
      · subst g
        rw [ite_eq_left ⟨hmem,(familyTwist_good _ _ _ _).mpr fun _ _ => Nat.zero_le _⟩,ite_eq_left rfl,ite_eq_left rfl]
      · rw [ite_eq_right heq,ite_self,ite_eq_right heq]
  have hv' (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (hg : g ∈ T.K ∧ T.good g) (z : ℤ) :
      familyValue T E_χ' S b τ v g z =
        if σ g = 0 ∧ g.2 ε = 0 then ((F (a g)).coeff (x g + lo (a g))).coeff z else 0 := by
    have hd := ((had g).mp hg).1.1
    unfold F
    rw [dite_eq_left hd]
    exact hv ⟨_,hd⟩ g.1.2 g.2 ((familyTwist_mem_K _ _ _ _).mp hg.1)
      ((familyTwist_good _ _ _ _).mp hg.2) z
  have hF (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (hn : σ g ≠ 0) (z : ℤ) : familyValue T E_χ' S b τ v g z = 0 := by
    by_cases hg : g ∈ T.K ∧ T.good g
    · rw [hv' g hg,ite_eq_right fun h => hn h.1]
    exact familyValue_eq_zero _ _ _ _ _ _ hg _
  have htK (j : ℕ) : t j ∈ T.K ∧ T.good (t j) := by
    rw [had]
    simp [ok,a,t,σ,hx']
  have htl (j : ℕ) (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : T.sgn (t j) g = 1 := by
    rw [familyTwist_sgn,bulkCrossExp_def]
    simp [t]
  have htr (j : ℕ) (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : T.sgn g (t j) = 1 := by
    rw [familyTwist_sgn,bulkCrossExp_def]
    simp [t,Finsupp.sum]
  have htw (j : ℕ) : wt' (t j) = -2 * j := by
    unfold t
    rw [hwt'_apply,hwtL_apply]
    simp
  have hx (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (hg : g ∈ T.K) : 0 ≤ x g := by
    have := ((hcone g).mp ((familyTwist_mem_K _ _ _ _).mp hg)).2
    change 0 ≤ g.1.2
    omega
  let U₁ (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (k : ℕ) := g + (0,Finsupp.single s k)
  let D₁ (g : ((N_grp × ℤ) × (U' →₀ ℕ))) := g + (0,Finsupp.single ε 1)
  have hU (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (k : ℕ) : a (U₁ g k) = a g ∧ x (U₁ g k) = x g ∧
      σ (U₁ g k) = σ g + k ∧ (U₁ g k).2 ε = g.2 ε := by
    simp [a,U₁,hx',σ,restrictBulk_single_of_notMem ι s hs_not_range,
      Finsupp.single_eq_of_ne hsε.symm]
  have hD (g : ((N_grp × ℤ) × (U' →₀ ℕ))) : a (D₁ g) = a g ∧ x (D₁ g) = x g ∧ σ (D₁ g) = σ g ∧
      (D₁ g).2 ε = g.2 ε + 1 := by
    simp [a,D₁,hx',σ,restrictBulk_single_of_notMem ι ε hε_not_range,
      Finsupp.single_eq_of_ne hsε]
  have hsplit (g : ((N_grp × ℤ) × (U' →₀ ℕ))) (hg : g ∈ T.K ∧ T.good g) (hgε : g.2 ε = 0) :
      ∃ p, p + σ g • gs = g ∧ σ p = 0 ∧ p ∈ T.K ∧ x p = x g - σ g ∧
        κ p = -(x p + lo (a g)) ∧
        ∀ j : ℕ, (j : ℤ) ≤ x p → ∃ q, q + t j = p ∧ a q = a g ∧ σ q = 0 ∧ q.2 ε = 0 := by
    let p : ((N_grp × ℤ) × (U' →₀ ℕ)) := ((g.1.1,g.1.2 - σ g),g.2.erase s)
    have heq : p + σ g • gs = g := by
      rw [hgs]
      exact Prod.ext (Prod.ext (add_zero _) (sub_add_cancel _ _)) (Finsupp.erase_add_single _ _)
    have ha : a p = a g := by
      have h1 := congrArg a heq
      rw [hgs] at h1
      simpa [a,restrictBulk_single_of_notMem ι s hs_not_range] using h1
    have hp0 : σ p = 0 := Finsupp.erase_same
    have hpε : p.2 ε = 0 := by simp [p,Finsupp.erase_ne hsε.symm,hgε]
    have hxp : x p = x g - σ g := rfl
    refine ⟨p,heq,hp0,?_,hxp,?_,?_⟩
    · refine And.left (b := T.good p) ?_
      rw [had,ha,hp0,hpε,hxp]
      obtain ⟨hok,hle⟩ := (had g).mp hg
      exact ⟨hok,by omega⟩
    · change -(x p + lo (a p)) = _
      rw [ha]
    · intro j _
      refine ⟨((p.1.1,p.1.2-j),p.2),?_,ha,hp0,hpε⟩
      exact Prod.ext (Prod.ext (add_zero _) (sub_add_cancel _ _)) (add_zero _)
  have hin (q : ((N_grp × ℤ) × (U' →₀ ℕ))) (hok : ok (a q)) (h0 : σ q = 0) (h1 : q.2 ε = 0) (hn : 0 ≤ x q) (z : ℤ) :
      familyValue T E_χ' S b τ v q z = ((F (a q)).coeff (x q + lo (a q))).coeff z := by
    rw [hv' q ((had q).mpr ⟨hok,by omega⟩),ite_eq_left ⟨h0,h1⟩]
  let : AddCancelCommMonoid (U' →₀ ℕ) :=
    { (inferInstance : AddCommMonoid (U' →₀ ℕ)) with
      add_left_cancel := fun _ _ _ h => by
        ext j
        exact Nat.add_left_cancel (by simpa only [Finsupp.add_apply] using DFunLike.congr_fun h j) }
  obtain ⟨W,hw,hstep,hbase,hdiag⟩ := exists_divisorTaylorSeed hSD' u₀ r₀ hbu
    (by exact_mod_cast hdu) (by exact_mod_cast hdr_ev) hSu δ N_op hSr
    (familyTwist_comm_of_even_weight θ' A' hA' wtL hwtL_even wt' hwt'_apply)
    gs σ hσ_gs hgk hgs_sgnl hgr hgsw (hSD'.rk_pos gs hgs1 (by simp [gs]))
    κ ηr_coeff (fun h => by exact_mod_cast hηr_deg h) hE inc hC (ht _) e A he hN hp hF
    t (by simp [t]) htK htl htr htw x hx (fun _ => rfl) (fun _ => rfl)
    (fun j => ht j) F lo ok (by
      intro p hok j hj
      unfold F
      rw [dite_eq_left hok.1]
      exact hV _ _ _ hj) a (fun g => g.2 ε) U₁ D₁ hU hD had hsplit hin
  refine ⟨W,hw,hstep,hbase,?_⟩
  intro d n m hm z
  have hd := hdiag (d.val,m) ⟨d.2,hm⟩ n
    (fun j => ((d.val,n+j),m.embDomain ι.toEmbedding + Finsupp.single ε j))
    (by
      intro j
      simp [a,hx',σ,restrictBulk_embDomain,restrictBulk_single_of_notMem ι ε hε_not_range,
        Finsupp.embDomain_of_notMem_range _ _ _ hs_not_range,
        Finsupp.embDomain_of_notMem_range _ _ _ hε_not_range,Finsupp.single_eq_of_ne hsε]) z
  simpa only [F,dite_eq_left d.2,lo] using hd
end HodgeAtoms
