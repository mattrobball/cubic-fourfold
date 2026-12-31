module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.novikov_super_substitution
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.inverse
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.operator
import HodgeAtoms.Nodes.«def».iritani.novikov_super_inverse.graded
public noncomputable section

open TauCeti

namespace HodgeAtoms

local notation "𝒮(" p "," e "," A ")" => NovikovSeries
  (SuperMvPowerSeries p (AlgHom.id A A)) _ e

/-- The parity projection commutes with substitution by an even family.
Injectivity therefore lets us read the parity of an inverse coordinate from its image. -/
theorem novikovSuperSubstitution_reflect_parity
    {D K L : Type} [AddCommMonoid D] [LinearOrder K] [Fintype K] [CommRing L]
    (par : K → ZMod 2) (e : D →+ ℝ)
    (hp : ∀ d, d ≠ 0 → 0 < e d) (hfin : ∀ c : ℝ, {d | e d < c}.Finite)
    (T : K → 𝒮(par,e,L)) (hT : ∀ i, ((T i).coeff 0).coeff 0 = 0)
    (hTp : ∀ i d m, ((T i).coeff d).coeff m ≠ 0 → (oddDegree par m : ZMod 2) = par i)
    (hinj : ∀ x y out, NovikovSuperSubstitution par e T x out →
      NovikovSuperSubstitution par e T y out → x = y)
    (x y : 𝒮(par,e,L)) (hs : NovikovSuperSubstitution par e T x y)
    (δ : ZMod 2) (hy : ∀ d m, (y.coeff d).coeff m ≠ 0 → (oddDegree par m : ZMod 2) = δ) :
    ∀ d m, (x.coeff d).coeff m ≠ 0 → (oddDegree par m : ZMod 2) = δ := by
  classical
  let G : ZMod 2 → AddSubgroup L := fun q => if q = 0 then ⊤ else ⊥
  let deg : D × (K →₀ ℕ) →+ ZMod 2 :=
    ((Nat.castAddMonoidHom (ZMod 2)).comp (oddDegree par)).comp (AddMonoidHom.snd D (K →₀ ℕ))
  have hG (i j : ZMod 2) (a b : L) (ha : a ∈ G i) (hb : b ∈ G j) : a * b ∈ G (i + j) := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · rw [hi, hj, add_zero]
        show _ ∈ (if (0 : ZMod 2) = 0 then ⊤ else ⊥ : AddSubgroup L)
        rw [ite_eq_left rfl]
        exact AddSubgroup.mem_top _
      · have h : b = 0 := AddSubgroup.mem_bot.mp ((ite_eq_right hj).subst (motive := (b ∈ ·)) hb)
        rw [h, mul_zero]
        exact AddSubgroup.zero_mem _
    · have h : a = 0 := AddSubgroup.mem_bot.mp ((ite_eq_right hi).subst (motive := (a ∈ ·)) ha)
      rw [h, zero_mul]
      exact AddSubgroup.zero_mem _
  have h1 : (1 : L) ∈ G 0 := by
    show _ ∈ (if (0 : ZMod 2) = 0 then ⊤ else ⊥ : AddSubgroup L)
    rw [ite_eq_left rfl]
    exact AddSubgroup.mem_top _
  have hdeg (a : K) : deg (0, Finsupp.single a 1) = par a := by
    show ((oddDegree par (Finsupp.single a 1) : ℕ) : ZMod 2) = par a
    rw [oddDegree_single]
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h2 (par a) with h | h <;> simp [h]
  have hTG (a : K) (d : D) (n : K →₀ ℕ) :
      ((T a).coeff d).coeff n ∈ G (deg (0, Finsupp.single a 1) - deg (d, n)) := by
    rw [hdeg]
    exact (novikovSuper_parity_iff (T a) (par a)).mp (hTp a) d n
  let X : 𝒮(par,e,L) :=
    { coeff := fun d =>
        { coeff := fun m => if deg (d,m) = δ then (x.coeff d).coeff m else 0
          coeff_eq_zero_of_not_oddSquarefree := fun hm => by
            rw [SuperMvPowerSeries.coeff_eq_zero_of_not_oddSquarefree _ hm, ite_self] }
      finite_lt := fun c => (hfin c).subset fun _ h => h.2 }
  obtain ⟨Y, hY⟩ := novikovSuperSubstitution_exists hp hfin T hT X
  have he : Y = y := by
    refine NovikovSeries.ext fun d => SuperMvPowerSeries.ext (funext fun m => ?_)
    let N := (novikovSuper_monomials_finite hp hfin T hT d m).toFinset
    let w (t : D × (K →₀ ℕ)) := ((NovikovSeries.single t.1 1 *
      (List.map (fun i => T i ^ t.2 i) t.2.support.sort).prod).coeff d).coeff m
    have hN : ∀ t, w t ≠ 0 → t ∈ N := fun _ ht => (Set.Finite.mem_toFinset _).mpr ht
    have hw (t) (ht : deg t ≠ deg (d,m)) : w t = 0 := by
      have h := novikovSuper_homogeneous_monomial hG deg h1 hTG t d m
      unfold G at h
      rw [ite_eq_right (sub_ne_zero.mpr ht)] at h
      exact AddSubgroup.mem_bot.mp h
    rw [novikovSuperSubstitution_coeff_eq_sum hY d m N hN]
    by_cases hm : deg (d,m) = δ
    · rw [novikovSuperSubstitution_coeff_eq_sum hs d m N hN]
      refine Finset.sum_congr rfl fun t _ => ?_
      change (if deg t = δ then (x.coeff t.1).coeff t.2 else 0) * w t = _ * w t
      split
      · rfl
      · rename_i ht
        rw [hw t (by rwa [hm]), mul_zero, mul_zero]
    · rw [show (y.coeff d).coeff m = 0 from Classical.byContradiction fun hn => hm (hy d m hn)]
      refine Finset.sum_eq_zero fun t _ => ?_
      change (if deg t = δ then (x.coeff t.1).coeff t.2 else 0) * w t = 0
      split
      · rename_i ht
        rw [hw t (fun ht' => hm (ht'.symm.trans ht)), mul_zero]
      · rw [zero_mul]
  rw [he] at hY
  have hX := hinj x X y hs hY
  intro d m hn
  by_contra h
  apply hn
  rw [hX]
  exact ite_eq_right (show deg (d,m) ≠ δ from h)

end HodgeAtoms
