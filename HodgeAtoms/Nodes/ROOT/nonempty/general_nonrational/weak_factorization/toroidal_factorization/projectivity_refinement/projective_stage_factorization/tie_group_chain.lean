module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.projective_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective

/-!
# A projective chain through groups of tied circuits

Given cuts `Γ 0, …, Γ m` of a circuit ordering and, for each circuit `i`, a common smooth star
refinement `Γ'' i` of `Γ i` and `Γ (i+1)` that changes only the cells of an up-closed set `V i`,
together with slopes `s` such that circuits of equal slope have disjoint sets `V i`, and with
every cut at a slope gap projective, we produce a chain from `Γ 0` to `Γ m` of smooth star
subdivisions and their inverses through projective subdivisions only. Inside a group of tied
circuits the chain applies the refinements one at a time, starting from the projective cut on
either side of the group.
-/

public section

namespace HodgeAtoms

universe u

/-- One step of a projective chain: both ends are regular and projective, and one is a smooth
star subdivision of the other. -/
private abbrev ConeComplex.Subdivision.ProjStarRel {K : ConeComplex.{u}} (X Y : K.Subdivision) :
    Prop :=
  (∀ c, (X.fan c).IsRegular) ∧ (∀ c, (Y.fan c).IsRegular) ∧ X.IsProjective ∧ Y.IsProjective ∧
    ((∃ h, Y.IsSmoothStarSubdivision X h) ∨ ∃ h, X.IsSmoothStarSubdivision Y h)

private theorem ConeComplex.Subdivision.chain_of_reflTransGen {K : ConeComplex.{u}}
    {X Y : K.Subdivision} (hXY : Relation.ReflTransGen ConeComplex.Subdivision.ProjStarRel X Y)
    (hX : ∀ c, (X.fan c).IsRegular) (hXp : X.IsProjective) :
    ∃ (ℓ : ℕ) (G : Fin (ℓ + 1) → K.Subdivision) (hG : ∀ j c, ((G j).fan c).IsRegular),
      G 0 = X ∧ G (Fin.last ℓ) = Y ∧
      (∀ j : Fin ℓ, (∃ h, (G j.succ).IsSmoothStarSubdivision (G j.castSucc) h) ∨
        ∃ h, (G j.castSucc).IsSmoothStarSubdivision (G j.succ) h) ∧
      ∀ j, (G j).IsProjective := by
  induction hXY with
  | refl => exact ⟨0, fun _ => X, fun _ => hX, rfl, rfl, fun j => j.elim0, fun _ => hXp⟩
  | @tail b c _ hbc ih =>
    obtain ⟨ℓ, G, hG, h0, hl, hst, hpr⟩ := ih
    obtain ⟨-, hc, -, pc, hbc'⟩ := hbc
    have hmove : ∀ X Y X' Y' : K.Subdivision, X = X' → Y = Y' →
        ((∃ h, Y.IsSmoothStarSubdivision X h) ∨ ∃ h, X.IsSmoothStarSubdivision Y h) →
        ((∃ h, Y'.IsSmoothStarSubdivision X' h) ∨ ∃ h, X'.IsSmoothStarSubdivision Y' h) := by
      rintro X Y _ _ rfl rfl h
      exact h
    refine ⟨ℓ + 1, Fin.snoc (α := fun _ => K.Subdivision) G c, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact hc
      | cast j => simp only [Fin.snoc_castSucc]; exact hG j
    · show Fin.snoc (α := fun _ => K.Subdivision) G c (Fin.castSucc 0) = _
      rw [Fin.snoc_castSucc, h0]
    · simp only [Fin.snoc_last]
    · intro j
      induction j using Fin.lastCases with
      | last =>
        exact hmove _ _ _ _ (by rw [Fin.snoc_castSucc, hl]) (by rw [Fin.succ_last, Fin.snoc_last])
          hbc'
      | cast j =>
        exact hmove _ _ _ _ (by rw [Fin.snoc_castSucc])
          (by rw [Fin.succ_castSucc, Fin.snoc_castSucc]) (hst j)
    · intro j
      induction j using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact pc
      | cast j => simp only [Fin.snoc_castSucc]; exact hpr j

/-- Glue two subdivisions along an up-closed set of cells, when they agree on the faces
outside the set of cells inside it. -/
private theorem ConeComplex.Subdivision.exists_glue' {K : ConeComplex.{u}}
    (Δ₁ Δ₂ : K.Subdivision)
    (U : Set K.Cell) (hU : ∀ d c, K.faceLE d c → d ∈ U → c ∈ U)
    (hagree : ∀ d c, K.faceLE d c → c ∈ U → d ∉ U → Δ₁.fan d = Δ₂.fan d) :
    ∃ Δ : K.Subdivision, (∀ c ∈ U, Δ.fan c = Δ₁.fan c) ∧ (∀ c ∉ U, Δ.fan c = Δ₂.fan c) := by
  classical
  refine ⟨⟨fun c => if c ∈ U then Δ₁.fan c else Δ₂.fan c, ?_, ?_⟩, ?_, ?_⟩
  · intro c
    by_cases hc : c ∈ U
    · simp only [if_pos hc]; exact Δ₁.support_eq c
    · simp only [if_neg hc]; exact Δ₂.support_eq c
  · intro c d h hdc
    by_cases hc : c ∈ U
    · by_cases hd : d ∈ U
      · simp only [if_pos hc, if_pos hd]; exact Δ₁.face_compat c d h hdc
      · simp only [if_pos hc, if_neg hd]
        rw [← hagree d c hdc hc hd]
        exact Δ₁.face_compat c d h hdc
    · have hd : d ∉ U := fun hd => hc (hU d c hdc hd)
      simp only [if_neg hc, if_neg hd]
      exact Δ₂.face_compat c d h hdc
  · intro c hc; exact if_pos hc
  · intro c hc; exact if_neg hc

/-- A smooth star subdivision at `(c₀, τ)` transfers to any pair of subdivisions that agree
with the given pair on the cells above `c₀` and agree with each other elsewhere. -/
private theorem ConeComplex.Subdivision.isSmoothStarSubdivision_transfer {K : ConeComplex.{u}}
    {Γ Γ'' S S' : K.Subdivision} (hΓ : ∀ c, (Γ.fan c).IsRegular)
    (hS : ∀ c, (S.fan c).IsRegular) {c₀ : K.Cell} {τ : PointedCone ℝ (K.rays c₀ → ℝ)}
    {hτ : τ ∈ (Γ.fan c₀).cones} {hne : τ ≠ ⊥} {hpos : ∃ v ∈ τ, ∀ r, 0 < v r}
    (hAt : Γ''.IsSmoothStarSubdivisionAt Γ hΓ c₀ τ hτ hne hpos)
    (hrefl : K.faceLE c₀ c₀)
    (hin : ∀ c, K.faceLE c₀ c → S.fan c = Γ.fan c ∧ S'.fan c = Γ''.fan c)
    (hout : ∀ c, ¬ K.faceLE c₀ c → S'.fan c = S.fan c) :
    S'.IsSmoothStarSubdivision S hS := by
  have hτ' : τ ∈ (S.fan c₀).cones := by rw [(hin c₀ hrefl).1]; exact hτ
  refine (ConeComplex.Subdivision.isSmoothStarSubdivision_iff hS).2
    ⟨c₀, τ, hτ', hne, hpos, ?_⟩
  rw [ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff]
  intro c
  have hc := (ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff hΓ c₀ τ hτ hne hpos).1 hAt c
  by_cases hf : K.faceLE c₀ c
  · obtain ⟨e1, e2⟩ := hin c hf
    refine ⟨?_, ?_⟩
    · intro h hf' σ hσ hv hmap
      have hσ' : σ ∈ (Γ.fan c).cones := by rw [← e1]; exact hσ
      rw [e2, hc.1 h hf' σ hσ' hv hmap]
      have key : ∀ Φ, Φ = Γ.fan c → ∀ (hΦ : Φ.IsRegular) (hσΦ : σ ∈ Φ.cones)
          (h' : σ ∈ (Γ.fan c).cones),
          (Γ.fan c).starSubdivisionAlong (hΓ c) h' = Φ.starSubdivisionAlong hΦ hσΦ := by
        rintro Φ rfl hΦ hσΦ h'
        rfl
      exact key _ e1 _ _ _
    · intro hnot
      rw [e2, hc.2, e1]
      rintro ⟨h, hf', σ, hσ, hv, hmap⟩
      exact hnot ⟨h, hf', σ, by rw [e1]; exact hσ, hv, hmap⟩
  · exact ⟨fun _ hf' => absurd hf' hf, fun _ => hout c hf⟩

/-- The stage of a tie group: the refinements `Γ'' i`, `lo ≤ i < hi`, applied on their cells,
and `Γ lo` on the other cells. -/
private abbrev ConeComplex.Subdivision.TieStage {K : ConeComplex.{u}}
    (Γ Γ'' : ℕ → K.Subdivision) (V : ℕ → Set K.Cell) (lo hi : ℕ) (S : K.Subdivision) : Prop :=
  (∀ i c, lo ≤ i → i < hi → c ∈ V i → S.fan c = (Γ'' i).fan c) ∧
    (∀ c, (∀ i, lo ≤ i → i < hi → c ∉ V i) → S.fan c = (Γ lo).fan c)

/-- A chain through one group of tied circuits `a ≤ i < b`. -/
private theorem ConeComplex.Subdivision.tieGroup_chain {K : ConeComplex.{u}} (m : ℕ)
    (Γ Γ'' : ℕ → K.Subdivision) (V : ℕ → Set K.Cell)
    (hΓ : ∀ k c, ((Γ k).fan c).IsRegular) (hΓ'' : ∀ i c, ((Γ'' i).fan c).IsRegular)
    (h1 : ∀ i < m, ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
      (hτ : τ ∈ ((Γ i).fan c₀).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ'' i).IsSmoothStarSubdivisionAt (Γ i) (hΓ i) c₀ τ hτ hne hpos ∧
        ∀ c, c ∈ V i ↔ K.faceLE c₀ c)
    (h2 : ∀ i < m, ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
      (hτ : τ ∈ ((Γ (i + 1)).fan c₀).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ'' i).IsSmoothStarSubdivisionAt (Γ (i + 1)) (hΓ (i + 1)) c₀ τ hτ hne hpos ∧
        ∀ c, c ∈ V i ↔ K.faceLE c₀ c)
    (hrefl : ∀ c, K.faceLE c c)
    (hup : ∀ i < m, ∀ d c, K.faceLE d c → d ∈ V i → c ∈ V i)
    (hoff1 : ∀ i < m, ∀ c, c ∉ V i → (Γ'' i).fan c = (Γ i).fan c)
    (hoff2 : ∀ i < m, ∀ c, c ∉ V i → (Γ'' i).fan c = (Γ (i + 1)).fan c)
    (hloc : ∀ c k n, k + n ≤ m → (∀ i, k ≤ i → i < k + n → c ∉ V i) →
      (Γ k).fan c = (Γ (k + n)).fan c)
    (a b : ℕ) (hab : a ≤ b) (hbm : b ≤ m) (hpa : (Γ a).IsProjective)
    (hpb : (Γ b).IsProjective)
    (hsep : ∀ i j, a ≤ i → i < b → a ≤ j → j < b → i ≠ j → ∀ c, c ∈ V i → c ∉ V j) :
    Relation.ReflTransGen ConeComplex.Subdivision.ProjStarRel (Γ a) (Γ b) := by
  classical
  -- Every stage is regular.
  have hreg : ∀ lo hi S, ConeComplex.Subdivision.TieStage Γ Γ'' V lo hi S →
      ∀ c, (S.fan c).IsRegular := by
    intro lo hi S hS c
    by_cases hex : ∃ i, lo ≤ i ∧ i < hi ∧ c ∈ V i
    · obtain ⟨i, hi1, hi2, hci⟩ := hex
      rw [hS.1 i c hi1 hi2 hci]
      exact hΓ'' i c
    · rw [hS.2 c fun i hi1 hi2 hci => hex ⟨i, hi1, hi2, hci⟩]
      exact hΓ lo c
  -- Stages are unique.
  have huniq : ∀ lo hi S S', ConeComplex.Subdivision.TieStage Γ Γ'' V lo hi S →
      ConeComplex.Subdivision.TieStage Γ Γ'' V lo hi S' → S = S' := by
    intro lo hi S S' hS hS'
    have hfan : ∀ c, S.fan c = S'.fan c := by
      intro c
      by_cases hex : ∃ i, lo ≤ i ∧ i < hi ∧ c ∈ V i
      · obtain ⟨i, hi1, hi2, hci⟩ := hex
        rw [hS.1 i c hi1 hi2 hci, hS'.1 i c hi1 hi2 hci]
      · have h' : ∀ i, lo ≤ i → i < hi → c ∉ V i := fun i hi1 hi2 hci => hex ⟨i, hi1, hi2, hci⟩
        rw [hS.2 c h', hS'.2 c h']
    cases S
    cases S'
    congr 1
    funext c
    exact hfan c
  -- Forward: apply the refinements `a, a+1, …` starting from `Γ a`.
  have hfwd : ∀ n, a + n ≤ b → ∃ S, ConeComplex.Subdivision.TieStage Γ Γ'' V a (a + n) S ∧
      S.IsProjective ∧ Relation.ReflTransGen ConeComplex.Subdivision.ProjStarRel (Γ a) S := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨Γ a, ⟨fun i c h1' h2' _ => absurd h2' (by omega), fun c _ => rfl⟩, hpa,
        Relation.ReflTransGen.refl⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, hS, hSp, hSr⟩ := ih (by omega)
      have hhi : a + n < m := by omega
      -- cells below a cell of `V (a+n)` lie in no earlier `V i`
      have hdisj : ∀ c, c ∈ V (a + n) → ∀ i, a ≤ i → i < a + n → c ∉ V i := by
        intro c hc i hi1 hi2 hci
        exact hsep i (a + n) hi1 (by omega) (by omega) (by omega) (by omega) c hci hc
      have hSV : ∀ c, c ∈ V (a + n) → S.fan c = (Γ (a + n)).fan c := by
        intro c hc
        rw [hS.2 c (hdisj c hc)]
        exact hloc c a n (by omega) (hdisj c hc)
      obtain ⟨S', hS'in, hS'out⟩ := ConeComplex.Subdivision.exists_glue' (Γ'' (a + n)) S
        (V (a + n)) (hup (a + n) hhi) (by
          intro d c hdc hc hd
          have hdn : ∀ i, a ≤ i → i < a + n → d ∉ V i := fun i hi1 hi2 hdi =>
            hdisj c hc i hi1 hi2 (hup i (by omega) d c hdc hdi)
          rw [hoff1 (a + n) hhi d hd, hS.2 d hdn]
          exact (hloc d a n (by omega) hdn).symm)
      have hS'stage : ConeComplex.Subdivision.TieStage Γ Γ'' V a (a + (n + 1)) S' := by
        refine ⟨?_, ?_⟩
        · intro i c hi1 hi2 hci
          by_cases hie : i = a + n
          · subst hie
            exact hS'in c hci
          · have hcn : c ∉ V (a + n) := hsep i (a + n) hi1 (by omega) (by omega) (by omega)
              hie c hci
            rw [hS'out c hcn]
            exact hS.1 i c hi1 (by omega) hci
        · intro c hc
          rw [hS'out c (hc (a + n) (by omega) (by omega))]
          exact hS.2 c fun i hi1 hi2 => hc i hi1 (by omega)
      obtain ⟨c₀, τ, hτ, hne, hpos, hAt, hV⟩ := h1 (a + n) hhi
      have hstar : S'.IsSmoothStarSubdivision S (hreg _ _ _ hS) :=
        ConeComplex.Subdivision.isSmoothStarSubdivision_transfer (hΓ (a + n)) (hreg _ _ _ hS)
          hAt (hrefl c₀)
          (fun c hc => ⟨hSV c ((hV c).2 hc), hS'in c ((hV c).2 hc)⟩)
          (fun c hc => hS'out c fun h => hc ((hV c).1 h))
      have hS'p : S'.IsProjective :=
        ConeComplex.Subdivision.IsProjective.of_isSmoothStarSubdivision (hreg _ _ _ hS) hSp hstar
      exact ⟨S', hS'stage, hS'p, hSr.tail ⟨hreg _ _ _ hS, hreg _ _ _ hS'stage, hSp, hS'p,
        Or.inl ⟨_, hstar⟩⟩⟩
  -- Backward: apply the refinements `b-1, b-2, …` starting from `Γ b`.
  have hbwd : ∀ n, a + n ≤ b → ∃ S, ConeComplex.Subdivision.TieStage Γ Γ'' V (b - n) b S ∧
      S.IsProjective ∧ Relation.ReflTransGen ConeComplex.Subdivision.ProjStarRel S (Γ b) := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨Γ b, ⟨fun i c h1' h2' _ => absurd h2' (by omega), fun c _ => by simp⟩, hpb,
        Relation.ReflTransGen.refl⟩
    | succ n ih =>
      intro hn
      obtain ⟨S, hS, hSp, hSr⟩ := ih (by omega)
      set l := b - (n + 1) with hl
      have hl1 : b - n = l + 1 := by omega
      rw [hl1] at hS
      have hlm : l < m := by omega
      have hdisj : ∀ c, c ∈ V l → ∀ i, l + 1 ≤ i → i < b → c ∉ V i := by
        intro c hc i hi1 hi2 hci
        exact hsep i l (by omega) hi2 (by omega) (by omega) (by omega) c hci hc
      have hSV : ∀ c, c ∈ V l → S.fan c = (Γ (l + 1)).fan c := fun c hc =>
        hS.2 c (hdisj c hc)
      obtain ⟨S', hS'in, hS'out⟩ := ConeComplex.Subdivision.exists_glue' (Γ'' l) S
        (V l) (hup l hlm) (by
          intro d c hdc hc hd
          have hdn : ∀ i, l + 1 ≤ i → i < b → d ∉ V i := fun i hi1 hi2 hdi =>
            hdisj c hc i hi1 hi2 (hup i (by omega) d c hdc hdi)
          rw [hoff2 l hlm d hd, hS.2 d hdn])
      have hS'stage : ConeComplex.Subdivision.TieStage Γ Γ'' V l b S' := by
        refine ⟨?_, ?_⟩
        · intro i c hi1 hi2 hci
          by_cases hie : i = l
          · subst hie
            exact hS'in c hci
          · have hcn : c ∉ V l := hsep i l (by omega) hi2 (by omega) (by omega) hie c hci
            rw [hS'out c hcn]
            exact hS.1 i c (by omega) hi2 hci
        · intro c hc
          have hcl : c ∉ V l := hc l le_rfl (by omega)
          rw [hS'out c hcl, hS.2 c fun i hi1 hi2 => hc i (by omega) hi2]
          exact (hloc c l 1 (by omega) fun i hi1 hi2 => by
            have : i = l := by omega
            subst this; exact hcl).symm
      obtain ⟨c₀, τ, hτ, hne, hpos, hAt, hV⟩ := h2 l hlm
      have hstar : S'.IsSmoothStarSubdivision S (hreg _ _ _ hS) :=
        ConeComplex.Subdivision.isSmoothStarSubdivision_transfer (hΓ (l + 1)) (hreg _ _ _ hS)
          hAt (hrefl c₀)
          (fun c hc => ⟨hSV c ((hV c).2 hc), hS'in c ((hV c).2 hc)⟩)
          (fun c hc => hS'out c fun h => hc ((hV c).1 h))
      have hS'p : S'.IsProjective :=
        ConeComplex.Subdivision.IsProjective.of_isSmoothStarSubdivision (hreg _ _ _ hS) hSp hstar
      exact ⟨S', hS'stage, hS'p, Relation.ReflTransGen.head ⟨hreg _ _ _ hS'stage,
        hreg _ _ _ hS, hS'p, hSp, Or.inr ⟨_, hstar⟩⟩ hSr⟩
  obtain ⟨S₁, hS₁, -, hr₁⟩ := hfwd (b - a) (by omega)
  obtain ⟨S₂, hS₂, -, hr₂⟩ := hbwd (b - a) (by omega)
  have e1 : a + (b - a) = b := by omega
  have e2 : b - (b - a) = a := by omega
  rw [e1] at hS₁
  rw [e2] at hS₂
  rw [huniq a b S₁ S₂ hS₁ hS₂] at hr₁
  exact hr₁.trans hr₂

/-- A projective chain through groups of tied circuits. The cuts `Γ k` (`k ≤ m`) and the
refinements `Γ'' i` (`i < m`) are given as sequences; `Γ'' i` is a smooth star subdivision of
both `Γ i` and `Γ (i+1)` at a cell `c₀` whose up-set is `V i`; the slopes `s` are monotone,
circuits of equal slope have disjoint sets `V i`, and every cut at a slope gap is projective.
Then a chain of smooth star subdivisions and their inverses through regular projective
subdivisions joins `Γ 0` to `Γ m`. -/
theorem ConeComplex.Subdivision.exists_chain_of_tieGroups {K : ConeComplex.{u}} (m : ℕ)
    (Γ Γ'' : ℕ → K.Subdivision) (V : ℕ → Set K.Cell) (s : ℕ → ℝ)
    (hΓ : ∀ k c, ((Γ k).fan c).IsRegular) (hΓ'' : ∀ i c, ((Γ'' i).fan c).IsRegular)
    (h1 : ∀ i < m, ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
      (hτ : τ ∈ ((Γ i).fan c₀).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ'' i).IsSmoothStarSubdivisionAt (Γ i) (hΓ i) c₀ τ hτ hne hpos ∧
        ∀ c, c ∈ V i ↔ K.faceLE c₀ c)
    (h2 : ∀ i < m, ∃ (c₀ : K.Cell) (τ : PointedCone ℝ (K.rays c₀ → ℝ))
      (hτ : τ ∈ ((Γ (i + 1)).fan c₀).cones) (hne : τ ≠ ⊥) (hpos : ∃ v ∈ τ, ∀ r, 0 < v r),
      (Γ'' i).IsSmoothStarSubdivisionAt (Γ (i + 1)) (hΓ (i + 1)) c₀ τ hτ hne hpos ∧
        ∀ c, c ∈ V i ↔ K.faceLE c₀ c)
    (hmono : ∀ i j, i ≤ j → j < m → s i ≤ s j)
    (hsep : ∀ i j, i < m → j < m → i ≠ j → s i = s j → ∀ c, c ∈ V i → c ∉ V j)
    (hproj : ∀ k ≤ m, (∀ i j, i < k → k ≤ j → j < m → s i < s j) → (Γ k).IsProjective) :
    ∃ (ℓ : ℕ) (G : Fin (ℓ + 1) → K.Subdivision) (hG : ∀ j c, ((G j).fan c).IsRegular),
      G 0 = Γ 0 ∧ G (Fin.last ℓ) = Γ m ∧
      (∀ j : Fin ℓ, (G j.succ).IsSmoothStarSubdivision (G j.castSucc) (hG j.castSucc) ∨
        (G j.castSucc).IsSmoothStarSubdivision (G j.succ) (hG j.succ)) ∧
      ∀ j, (G j).IsProjective := by
  classical
  obtain ⟨-, -, hrefl, htrans, -, -, -, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hup : ∀ i < m, ∀ d c, K.faceLE d c → d ∈ V i → c ∈ V i := by
    intro i hi d c hdc hd
    obtain ⟨c₀, -, -, -, -, -, hV⟩ := h1 i hi
    exact (hV c).2 (htrans _ _ _ ((hV d).1 hd) hdc)
  have hoff1 : ∀ i < m, ∀ c, c ∉ V i → (Γ'' i).fan c = (Γ i).fan c := by
    intro i hi c hc
    obtain ⟨c₀, τ, hτ, hne, hpos, hAt, hV⟩ := h1 i hi
    exact ((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff _ _ _ _ _ _).1 hAt c).2
      fun ⟨_, hf, _⟩ => hc ((hV c).2 hf)
  have hoff2 : ∀ i < m, ∀ c, c ∉ V i → (Γ'' i).fan c = (Γ (i + 1)).fan c := by
    intro i hi c hc
    obtain ⟨c₀, τ, hτ, hne, hpos, hAt, hV⟩ := h2 i hi
    exact ((ConeComplex.Subdivision.isSmoothStarSubdivisionAt_iff _ _ _ _ _ _).1 hAt c).2
      fun ⟨_, hf, _⟩ => hc ((hV c).2 hf)
  have hloc : ∀ c k n, k + n ≤ m → (∀ i, k ≤ i → i < k + n → c ∉ V i) →
      (Γ k).fan c = (Γ (k + n)).fan c := by
    intro c k n
    induction n with
    | zero => intro _ _; rfl
    | succ n ih =>
      intro hn hc
      rw [ih (by omega) fun i hi1 hi2 => hc i hi1 (by omega)]
      exact (hoff1 (k + n) (by omega) c (hc (k + n) (by omega) (by omega))).symm.trans
        (hoff2 (k + n) (by omega) c (hc (k + n) (by omega) (by omega)))
  -- Induction over the slope gaps.
  have hgap : ∀ k, k ≤ m → (∀ i j, i < k → k ≤ j → j < m → s i < s j) →
      Relation.ReflTransGen ConeComplex.Subdivision.ProjStarRel (Γ 0) (Γ k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hkm hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact Relation.ReflTransGen.refl
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hP : ∃ a, a ≤ k' ∧ ∀ i, a ≤ i → i ≤ k' → s i = s k' :=
        ⟨k', le_rfl, fun i h1' h2' => by rw [show i = k' by omega]⟩
      set a := Nat.find hP with ha
      obtain ⟨hak, haeq⟩ := Nat.find_spec hP
      have hgapa : ∀ i j, i < a → a ≤ j → j < m → s i < s j := by
        intro i j hi hj hjm
        rcases lt_or_ge k' j with hjk | hjk
        · exact hk i j (by omega) (by omega) hjm
        · rw [haeq j hj hjk]
          rcases (hmono i k' (by omega) (by omega)).lt_or_eq with hlt | heq
          · exact hlt
          · exfalso
            refine Nat.find_min hP hi ⟨by omega, fun i' hi1 hi2 => ?_⟩
            refine le_antisymm (hmono i' k' hi2 (by omega)) ?_
            rw [← heq]
            exact hmono i i' hi1 (by omega)
      have h0a := ih a (by omega) (by omega) hgapa
      refine h0a.trans ?_
      exact ConeComplex.Subdivision.tieGroup_chain m Γ Γ'' V hΓ hΓ'' h1 h2 hrefl hup hoff1
        hoff2 hloc a (k' + 1) (by omega) hkm (hproj a (by omega) hgapa) (hproj _ hkm hk)
        (fun i j hi1 hi2 hj1 hj2 hij c hci hcj =>
          hsep i j (by omega) (by omega) hij
            ((haeq i hi1 (by omega)).trans (haeq j hj1 (by omega)).symm) c hci hcj)
  have hpath := hgap m le_rfl fun i j _ hj hjm => absurd hjm (by omega)
  obtain ⟨ℓ, G, hG, h0, hl, hst, hpr⟩ := ConeComplex.Subdivision.chain_of_reflTransGen hpath
    (hΓ 0) (hproj 0 (Nat.zero_le _) fun i _ hi => absurd hi (Nat.not_lt_zero _))
  refine ⟨ℓ, G, hG, h0, hl, fun j => ?_, hpr⟩
  rcases hst j with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

end HodgeAtoms
