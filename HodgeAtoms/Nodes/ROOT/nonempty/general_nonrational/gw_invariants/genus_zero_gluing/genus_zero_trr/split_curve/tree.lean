module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_split_normalization.node_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.finite_projective_line_aut»
import TauCeti.AlgebraicGeometry.Curves.Node.FiniteEtale

/-! # A genus-zero prestable curve as a tree of projective lines -/

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
universe u
namespace HodgeAtoms.Stack

/-- **A genus-zero curve is a tree of projective lines.** Over an algebraically closed field `K`, a genus-zero
prestable curve `X` is the quotient of finitely many projective lines by the identification, for each non-smooth
point `n` of `X`, of the `K`-points `p n` of the line `a n` and `q n` of the line `b n`. These points are all
different, and the graph with the lines as vertices and the non-smooth points as edges is a tree. Every `K`-point
of `X` comes from a `K`-point of one of the lines. -/
theorem exists_tree_of_genusZero {K : Type u} [Field K] [IsAlgClosed K] (X : Scheme.{u})
    [X.Over (Spec (.of K))] [PrestableFamily (X ↘ Spec (.of K))] (hX : GenusZero (X ↘ Spec (.of K))) :
    ∃ (m : ℕ) (ν : Fin m → (projectiveLine K ⟶ X))
      (a b : {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus} → Fin m)
      (p q : {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus} → (Spec (.of K) ⟶ projectiveLine K)),
      (∀ i, ν i ≫ (X ↘ Spec (.of K)) = projectiveLine K ↘ Spec (.of K)) ∧
      (∀ n, p n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) ∧
      (∀ n, q n ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) ∧
      (∀ n t, (p n ≫ ν (a n)) t = n.1) ∧
      (∀ n, p n ≫ ν (a n) = q n ≫ ν (b n)) ∧
      (∀ (Z : Scheme.{u}) (f g : X ⟶ Z), (∀ i, ν i ≫ f = ν i ≫ g) → f = g) ∧
      (∀ (Z : Scheme.{u}) (f : Fin m → (projectiveLine K ⟶ Z)),
        (∀ n, p n ≫ f (a n) = q n ≫ f (b n)) → ∃ φ : X ⟶ Z, ∀ i, ν i ≫ φ = f i) ∧
      (∀ i j : Fin m, Relation.ReflTransGen (fun c d => ∃ n, (a n = c ∧ b n = d) ∨ (a n = d ∧ b n = c)) i j) ∧
      (∀ (κ : Type u) [Field κ] (v : {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus} → κ),
        ∃ c : Fin m → κ, ∀ n, c (a n) - c (b n) = v n) ∧
      ∀ σ : Spec (.of K) ⟶ X, σ ≫ (X ↘ Spec (.of K)) = 𝟙 _ → ∃ (i : Fin m) (τ : Spec (.of K) ⟶ projectiveLine K),
        τ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧ τ ≫ ν i = σ := by
  classical
  obtain ⟨m, ν, hν, hfin, hsurj, hinj, hopen, hbranch⟩ := exists_projectiveLines_of_genusZero X hX
  have hbr : ∀ n : {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus},
      ∃ (i₁ i₂ : Fin m) (q₁ q₂ : Spec (.of K) ⟶ projectiveLine K),
        q₁ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧
        q₂ ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ ∧
        ν i₁ (q₁ (IsLocalRing.closedPoint K)) = n.1 ∧
        ν i₂ (q₂ (IsLocalRing.closedPoint K)) = n.1 ∧
        ¬ (i₁ = i₂ ∧ q₁ = q₂) ∧
        (∀ (i : Fin m) (q : Spec (.of K) ⟶ projectiveLine K),
          q ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _ →
          ν i (q (IsLocalRing.closedPoint K)) = n.1 →
          (i = i₁ ∧ q = q₁) ∨ (i = i₂ ∧ q = q₂)) := by
    intro n
    obtain ⟨-, -, -, -, i₁, i₂, q₁, q₂, h1, h2, h3, h4, h5, h6, -⟩ :=
      exists_two_branches_at_node (X ↘ Spec (.of K)) ν hν hsurj hinj hopen hbranch n.1 n.2 ⊤ trivial
    exact ⟨i₁, i₂, q₁, q₂, h1, h2, h3, h4, h5, h6⟩
  choose a b p q hp hq hpn hqn hne hall using hbr
  have hpt : ∀ {Y : Scheme.{u}} (f : Spec (.of K) ⟶ Y) (t : Spec (.of K)), f t = f (IsLocalRing.closedPoint K) :=
    fun f t => congrArg f (Subsingleton.elim _ _)
  have hid : ∀ n, p n ≫ ν (a n) = q n ≫ ν (b n) := fun n =>
    eq_of_apply_closedPoint_eq_of_comp_eq_id (p := X ↘ Spec (.of K)) (f := p n ≫ ν (a n)) (g := q n ≫ ν (b n))
      (by rw [Category.assoc, hν, hp]) (by rw [Category.assoc, hν, hq])
      ((hpn n).trans (hqn n).symm)
  have hsub : ∀ (i : Fin m) (r : Spec (.of K) ⟶ projectiveLine K),
      ¬ Set.range (r ≫ ν i) ⊆ (X ↘ Spec (.of K)).smoothLocus →
        ν i (r (IsLocalRing.closedPoint K)) ∉ (X ↘ Spec (.of K)).smoothLocus := by
    intro i r h hm
    refine h ?_
    rintro _ ⟨t, rfl⟩
    rw [hpt]
    exact hm
  have hpair : ∀ (i j : Fin m) (r r' : Spec (.of K) ⟶ projectiveLine K)
      (_ : r ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _) (_ : r' ≫ (projectiveLine K ↘ Spec (.of K)) = 𝟙 _)
      (_ : r ≫ ν i = r' ≫ ν j) (_ : ¬ Set.range (r ≫ ν i) ⊆ (X ↘ Spec (.of K)).smoothLocus),
      ∃ n, ((i = a n ∧ r = p n) ∨ (i = b n ∧ r = q n)) ∧ ((j = a n ∧ r' = p n) ∨ (j = b n ∧ r' = q n)) := by
    intro i j r r' hr hr' h hn
    refine ⟨⟨_, hsub i r hn⟩, hall _ i r hr rfl, hall _ j r' hr' ?_⟩
    exact (congrArg (fun f => f (IsLocalRing.closedPoint K)) h).symm
  have hpat := splitNormalizationPattern (n := 0)
    ({ total := X, toBase := X ↘ Spec (.of K), marking := fun i => i.elim0
       marking_comp_toBase := fun i => i.elim0
       pairwise_disjoint_range := fun i => i.elim0
       range_marking_subset_smoothLocus := fun i => i.elim0 } : PointedPrestableFamily (Spec (.of K)) 0)
    hX ν hν hfin hsurj hinj hopen hbranch
  obtain ⟨hu, hd, hc, ht⟩ := hpat
  refine ⟨m, ν, a, b, p, q, hν, hp, hq, fun n t => (hpt _ t).trans (hpn n), hid, hu, ?_, ?_, ?_, ?_⟩
  · intro Z f hf
    refine hd Z f fun i j r r' hr hr' h hn _ => ?_
    obtain ⟨n, h₁, h₂⟩ := hpair i j r r' hr hr' h hn
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hf n
    · exact (hf n).symm
    · rfl
  · intro i j
    refine Relation.ReflTransGen.trans_induction_on (hc i j) (fun _ => .refl) ?_ (fun _ _ h h' => h.trans h')
    rintro c d ⟨r, r', hr, hr', h, hn, -⟩
    obtain ⟨n, h₁, h₂⟩ := hpair c d r r' hr hr' h hn
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
    · rw [h₂]
    · exact .single ⟨n, Or.inl ⟨rfl, h₂.symm⟩⟩
    · exact .single ⟨n, Or.inr ⟨h₂.symm, rfl⟩⟩
    · rw [h₂]
  · intro κ _ v
    let w : Fin m → (Spec (.of K) ⟶ projectiveLine K) → κ := fun i r =>
      if h : ν i (r (IsLocalRing.closedPoint K)) ∉ (X ↘ Spec (.of K)).smoothLocus then
        (if i = a ⟨_, h⟩ ∧ r = p ⟨_, h⟩ then v ⟨_, h⟩ else -v ⟨_, h⟩) else 0
    have hwa : ∀ n, w (a n) (p n) = v n := by
      intro n
      have hn : (⟨ν (a n) (p n (IsLocalRing.closedPoint K)), by rw [hpn n]; exact n.2⟩ :
        {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus}) = n := Subtype.ext (hpn n)
      have h : ν (a n) (p n (IsLocalRing.closedPoint K)) ∉ (X ↘ Spec (.of K)).smoothLocus := by
        rw [hpn n]; exact n.2
      simp only [w, dite_eq_left h, hn, and_self, ite_true]
    have hwb : ∀ n, w (b n) (q n) = -v n := by
      intro n
      have hn : (⟨ν (b n) (q n (IsLocalRing.closedPoint K)), by rw [hqn n]; exact n.2⟩ :
        {x : X // x ∉ (X ↘ Spec (.of K)).smoothLocus}) = n := Subtype.ext (hqn n)
      have h : ν (b n) (q n (IsLocalRing.closedPoint K)) ∉ (X ↘ Spec (.of K)).smoothLocus := by
        rw [hqn n]; exact n.2
      simp only [w, dite_eq_left h, hn]
      rw [ite_eq_right fun h' => hne n ⟨h'.1.symm, h'.2.symm⟩]
    obtain ⟨c, hc'⟩ := ht κ (fun i _ r _ _ _ _ _ _ _ => w i r) (by
      intro i j r r' hr hr' h hn hn' hd
      obtain ⟨n, h₁, h₂⟩ := hpair i j r r' hr hr' h hn
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
      · exact absurd ⟨h₂.symm, rfl⟩ hd
      · subst h₂
        rw [hwa, hwb, neg_neg]
      · subst h₂
        rw [hwa, hwb]
      · exact absurd ⟨h₂.symm, rfl⟩ hd)
    refine ⟨c, fun n => ?_⟩
    have hna : ¬ Set.range (p n ≫ ν (a n)) ⊆ (X ↘ Spec (.of K)).smoothLocus := fun h =>
      n.2 ((hpn n) ▸ h ⟨IsLocalRing.closedPoint K, rfl⟩)
    have hnb : ¬ Set.range (q n ≫ ν (b n)) ⊆ (X ↘ Spec (.of K)).smoothLocus := fun h =>
      n.2 ((hqn n) ▸ h ⟨IsLocalRing.closedPoint K, rfl⟩)
    exact (hc' (a n) (b n) (p n) (q n) (hp n) (hq n) (hid n) hna hnb (hne n)).trans (hwa n)
  · intro σ hσ
    have := hfin
    have hcl : IsClosedImmersion σ := AlgebraicGeometry.isClosedImmersion_of_comp_eq_id (X ↘ Spec (.of K)) σ hσ
    obtain ⟨i, y, hy⟩ := hsurj (σ (IsLocalRing.closedPoint K))
    have hc : IsClosed ({ν i y} : Set X) := by
      rw [hy]
      let z : Spec (.of K) := IsLocalRing.closedPoint K
      have hz : IsClosed ({z} : Set (Spec (.of K))) := by
        rw [Set.eq_univ_of_forall (s := ({z} : Set (Spec (.of K)))) fun _ => Subsingleton.elim _ _]
        exact isClosed_univ
      have h : IsClosed (σ '' {z}) := σ.isClosedEmbedding.isClosedMap _ hz
      rwa [Set.image_singleton] at h
    obtain ⟨τ, hτ, t, ht⟩ := exists_section_of_isFinite_of_isClosed (projectiveLine K ↘ Spec (.of K)) (ν i) y hc
    refine ⟨i, τ, hτ, ?_⟩
    refine eq_of_apply_closedPoint_eq_of_comp_eq_id (p := X ↘ Spec (.of K)) (f := τ ≫ ν i) (g := σ)
      (by rw [Category.assoc, hν, hτ]) hσ ?_
    exact (congrArg (ν i) ((hpt τ t).symm.trans ht)).trans hy

end HodgeAtoms.Stack
