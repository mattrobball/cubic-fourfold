module

public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.center_qrr_stage_coordinate
public import HodgeAtoms.Nodes.«def».iritani.stationary_factorization.poly_family_evaluation.api

public noncomputable section

open scoped Classical

namespace HodgeAtoms.QRR

variable {Γ J Lam : Type} [AddCommMonoid Γ] [LinearOrder J] [Fintype J] [AddCommGroup Lam]
    (w : J → ℤ) (Eff : AddSubmonoid Lam)
    (hEff : ∀ x ∈ effMonomialCone (BW := J) Eff, {fs : List (Lam × (J →₀ ℕ)) |
      (∀ y ∈ fs, y ∈ effMonomialCone (BW := J) Eff ∧ y ≠ 0) ∧ fs.sum = x}.Finite)
    (coord : (ℕ × Γ) →+ Lam) (hcoord : ∀ d, coord d ∈ Eff) (hinj : Function.Injective coord)
    (F : Poly Γ w →ₐ[ℂ] TwistSeries (familyTwist w (effMonomialCone (BW := J) Eff) hEff))
    (hF : ∀ (n : ℕ) (d : Γ) (m : J →₀ ℕ) (a : {u // Even (w u)} →₀ ℕ)
      (s : Finset {u // Odd (w u)}), (∀ u h, a ⟨u,h⟩ = m u) →
      (∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0) →
      F (polyBasis Γ w ((n,d),(a,s))) =
        familySeries w (effMonomialCone Eff) hEff fun t => if t = (coord (n,d),m) then 1 else 0)

include hcoord hinj hF

/-- An injectively labelled basis of delta series reads back as the original
polynomial coordinates, with zero coefficients off its image. -/
theorem polyFamilyEvaluation_repr (t : Lam × (J →₀ ℕ)) :
    (∀ (i : PolyIndex Γ w), t.1 = coord i.1 →
      (∀ u h, i.2.1 ⟨u,h⟩ = t.2 u) →
      (∀ u h, t.2 u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ i.2.2 then 1 else 0) →
      ∀ f, (F f).coeff t = (polyBasis Γ w).repr f i) ∧
    ((∀ f, (F f).coeff t = 0) ∨ ∃ i : PolyIndex Γ w, t.1 = coord i.1 ∧
      (∀ u h, i.2.1 ⟨u,h⟩ = t.2 u) ∧
      (∀ u h, t.2 u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ i.2.2 then 1 else 0)) := by
  let A : Poly Γ w →ₗ[ℂ] ℂ :=
    { toFun := fun f => (F f).coeff t
      map_add' := fun f g => by rw [map_add, TwistSeries.coeff_add]
      map_smul' := fun c f => by rw [map_smul, TwistSeries.coeff_smul]; rfl }
  let P (i : PolyIndex Γ w) := t.1 = coord i.1 ∧
      (∀ u h, i.2.1 ⟨u,h⟩ = t.2 u) ∧
      (∀ u h, t.2 u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ i.2.2 then 1 else 0)
  have uniq {i j} (hi : P i) (hj : P j) : i = j := by
    refine Prod.ext (hinj (hi.1.symm.trans hj.1)) (Prod.ext ?_ ?_)
    · exact Finsupp.ext fun u => (hi.2.1 u.1 u.2).trans (hj.2.1 u.1 u.2).symm
    · ext u
      have he := (hi.2.2 u.1 u.2).symm.trans (hj.2.2 u.1 u.2)
      simpa using congrArg (· = (1 : ℕ)) he |>.to_iff
  have delta (i : PolyIndex Γ w) : A (polyBasis Γ w i) = if P i then 1 else 0 := by
    rcases i with ⟨⟨n,d⟩,a,s⟩
    let m : J →₀ ℕ := Finsupp.equivFunOnFinite.symm fun u =>
      if h : Even (w u) then a ⟨u,h⟩ else
        if (⟨u,Int.not_even_iff_odd.mp h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0
    have ha : ∀ u h, a ⟨u,h⟩ = m u := by intro u h; simp [m,h]
    have hs : ∀ u h, m u = if (⟨u,h⟩ : {u // Odd (w u)}) ∈ s then 1 else 0 := by
      intro u h
      simp [m, Int.not_even_iff_odd.mpr h]
    change (F _).coeff t = _
    rw [hF n d m a s ha hs, familySeries_coeff, familyTwist_mem_K, mem_effMonomialCone,
      familyTwist_good]
    by_cases he : t = (coord (n,d),m)
    · subst t
      have hg : ∀ u, Odd (w u) → m u ≤ 1 := by
        intro u h
        rw [hs u h]
        split <;> decide
      rw [ite_eq_left ⟨hcoord _,hg⟩, ite_eq_left rfl, ite_eq_left ⟨rfl,ha,hs⟩]
    · have hp : ¬ P ((n,d),(a,s)) := by
        intro h
        refine he (Prod.ext h.1 (Finsupp.ext fun u => ?_))
        rcases Int.even_or_odd (w u) with hu|hu
        · exact (h.2.1 u hu).symm.trans (ha u hu)
        · exact (h.2.2 u hu).trans (hs u hu).symm
      rw [ite_eq_right he, ite_self, ite_eq_right hp]
  constructor
  · intro i hi ha hs f
    have hp : P i := ⟨hi,ha,hs⟩
    have eq : A = (polyBasis Γ w).coord i := by
      apply (polyBasis Γ w).ext
      intro j
      rw [delta, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      exact if_congr ⟨fun h => uniq h hp, fun h => h.symm ▸ hp⟩ rfl rfl
    exact DFunLike.congr_fun eq f
  · by_cases h : ∃ i, P i
    · exact Or.inr h
    · have eq : A = 0 := (polyBasis Γ w).ext fun i =>
        (delta i).trans (ite_eq_right (fun hi => h ⟨i,hi⟩))
      exact Or.inl fun f => DFunLike.congr_fun eq f

/-- Every signed coefficient factors through a single sufficiently high stage. -/
theorem polyFamilyEvaluation_cutoff (ω : Γ → ℝ) (pos : J → ℕ)
    (hω : ∀ d e, ω (d + e) = ω d + ω e) (hω0 : ∀ d, 0 ≤ ω d)
    (t : Lam × (J →₀ ℕ)) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ f g : Poly Γ w, Ideal.Quotient.mk (filtration ω w pos n) f =
      Ideal.Quotient.mk (filtration ω w pos n) g → (F f).coeff t = (F g).coeff t := by
  obtain ⟨h, hz|⟨i,hi,ha,hs⟩⟩ := polyFamilyEvaluation_repr w Eff hEff coord hcoord hinj F hF t
  · exact ⟨0, fun n hn f g _ => (hz f).trans (hz g).symm⟩
  obtain ⟨N,hN⟩ := polyBasis_repr_eq_of_eventually_mk_eq ω w pos hω hω0 i
  exact ⟨N, fun n hn f g e => (h i hi ha hs f).trans
    ((hN n hn f g e).trans (h i hi ha hs g).symm)⟩

end HodgeAtoms.QRR
