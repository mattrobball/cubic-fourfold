module

public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.split_curve.split
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_exists

/-! # Splitting a stable map over an algebraically closed field at a node -/

public section
open AlgebraicGeometry CategoryTheory Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- **The two pieces of a stable map.** Let the curve of a genus-zero stable map `F` over a field be glued from two
genus-zero prestable curves `C` and `D` at smooth points `s` and `t`, with glued point not smooth. Let the marks of
`F` numbered by the marks of the first piece (other than `i₁`) come from smooth points of `C`, and the others from
smooth points of `D`. Then `F` is glued from two stable maps, on `C` and `D`, with these marks. -/
theorem exists_stable_pieces {K : Type} [Field K] {V : Scheme.{0}} {q : V ⟶ Spec (.of K)} [LocallyOfFiniteType q]
    {k n₁ n₂ : ℕ} (F : PrestableMap q k) (hF : F.IsStableMap) {C D : Scheme.{0}} (πC : C ⟶ Spec (.of K))
    (πD : D ⟶ Spec (.of K)) [PrestableFamily πC] [PrestableFamily πD] (hC : Stack.GenusZero πC)
    (hD : Stack.GenusZero πD) (s : Spec (.of K) ⟶ C) (t : Spec (.of K) ⟶ D) (l : C ⟶ F.curve.total)
    (r : D ⟶ F.curve.total) (hs : s ≫ πC = 𝟙 _) (ht : t ≫ πD = 𝟙 _) (hs' : Set.range s ⊆ πC.smoothLocus)
    (ht' : Set.range t ⊆ πD.smoothLocus) (hl : l ≫ F.curve.toBase = πC) (hr : r ≫ F.curve.toBase = πD)
    (hpush : IsPushout s t l r) (hn : ∀ z, (s ≫ l) z ∉ F.curve.toBase.smoothLocus)
    (i₁ : Fin n₁) (i₂ : Fin n₂) (e : OneNodeMarks i₁ i₂ ≃ Fin k)
    (h₁ : ∀ j, ∃ τ : Spec (.of K) ⟶ C, τ ≫ πC = 𝟙 _ ∧ Set.range τ ⊆ πC.smoothLocus ∧
      τ ≫ l = F.curve.marking (e (.inl j)))
    (h₂ : ∀ j, ∃ τ : Spec (.of K) ⟶ D, τ ≫ πD = 𝟙 _ ∧ Set.range τ ⊆ πD.smoothLocus ∧
      τ ≫ r = F.curve.marking (e (.inr j))) :
    ∃ (A : PrestableMap q n₁) (B : PrestableMap q n₂),
      Stack.GenusZero A.curve.toBase ∧ Stack.GenusZero B.curve.toBase ∧ A.IsStableMap ∧ B.IsStableMap ∧
      ∃ (a : A.curve.total ⟶ F.curve.total) (b : B.curve.total ⟶ F.curve.total),
        IsPushout (A.curve.marking i₁) (B.curve.marking i₂) a b ∧
        (a ≫ F.curve.toBase = A.curve.toBase ∧ b ≫ F.curve.toBase = B.curve.toBase) ∧
        (a ≫ F.map = A.map ∧ b ≫ F.map = B.map) ∧
        (∀ j : {j // j ≠ i₁}, A.curve.marking j.1 ≫ a = F.curve.marking (e (.inl j))) ∧
        (∀ j : {j // j ≠ i₂}, B.curve.marking j.1 ≫ b = F.curve.marking (e (.inr j))) ∧
        A.curve.marking i₁ ≫ a = s ≫ l := by
  classical
  have key : ∀ {n : ℕ} (i : Fin n) {E : Scheme.{0}} (π : E ⟶ Spec (.of K)) [PrestableFamily π]
      (w : Spec (.of K) ⟶ E) (f : E ⟶ F.curve.total) (_ : w ≫ π = 𝟙 _) (_ : Set.range w ⊆ π.smoothLocus)
      (_ : ∀ z, (w ≫ f) z ∉ F.curve.toBase.smoothLocus) (_ : f ≫ F.curve.toBase = π)
      (c : {j // j ≠ i} → Fin k) (_ : Function.Injective c)
      (_ : ∀ j, ∃ τ : Spec (.of K) ⟶ E, τ ≫ π = 𝟙 _ ∧ Set.range τ ⊆ π.smoothLocus ∧ τ ≫ f = F.curve.marking (c j)),
      ∃ (A : PrestableMap q n) (o : A.curve.total = E), eqToHom o ≫ π = A.curve.toBase ∧
        A.curve.marking i ≫ eqToHom o = w ∧ A.map = eqToHom o ≫ f ≫ F.map ∧
        ∀ j : {j // j ≠ i}, A.curve.marking j.1 ≫ eqToHom o ≫ f = F.curve.marking (c j) := by
    intro n i E π _ w f hw hw' hwf hf c hc hτ
    choose τ hτ₁ hτ₂ hτ₃ using hτ
    let μ : Fin n → (Spec (.of K) ⟶ E) := fun j => if h : j = i then w else τ ⟨j, h⟩
    have hμi : μ i = w := dite_eq_left rfl
    have hμj : ∀ j (h : j ≠ i), μ j = τ ⟨j, h⟩ := fun j h => dite_eq_right h
    have hsm : ∀ j z, (τ j ≫ f) z ∈ F.curve.toBase.smoothLocus := fun j z => by
      rw [hτ₃]
      exact F.curve.range_marking_subset_smoothLocus _ ⟨z, rfl⟩
    have hdis : ∀ j, Disjoint (Set.range w) (Set.range (τ j)) := by
      intro j
      rw [Set.disjoint_left]
      rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
      refine hwf z ?_
      rw [Scheme.Hom.comp_apply, ← hz, ← Scheme.Hom.comp_apply]
      exact hsm j z'
    refine ⟨⟨⟨E, π, μ, ?_, ?_, ?_⟩, f ≫ F.map, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
    · intro j
      by_cases h : j = i
      · subst h; rw [hμi, hw]
      · rw [hμj j h, hτ₁]
    · intro j j' hjj
      by_cases h : j = i
      · subst h
        rw [hμi, hμj j' hjj.symm]
        exact hdis _
      · by_cases h' : j' = i
        · subst h'
          rw [hμi, hμj j h]
          exact (hdis _).symm
        · rw [hμj j h, hμj j' h', Set.disjoint_left]
          rintro _ ⟨z, rfl⟩ ⟨z', hz⟩
          have hd : Disjoint (Set.range (F.curve.marking (c ⟨j, h⟩))) (Set.range (F.curve.marking (c ⟨j', h'⟩))) :=
            F.curve.pairwise_disjoint_range
              (fun hh => hjj (congrArg Subtype.val (hc hh)))
          rw [Set.disjoint_left] at hd
          refine @hd ((τ ⟨j, h⟩ ≫ f) z) ⟨z, by rw [hτ₃]⟩ ⟨z', ?_⟩
          rw [← hτ₃, Scheme.Hom.comp_apply, hz, Scheme.Hom.comp_apply]
    · intro j
      by_cases h : j = i
      · subst h; rw [hμi]; exact hw'
      · rw [hμj j h]; exact hτ₂ _
    · rw [Category.assoc, F.w, hf]
    · simp
    · simpa using hμi
    · simp
    · intro j
      simpa [hμj j.1 j.2] using hτ₃ j
  obtain ⟨A, oA, hAb, hAi, hAm, hAj⟩ := key i₁ πC s l hs hs' hn hl (fun j => e (.inl j))
    (fun j j' h => Sum.inl_injective (e.injective h)) h₁
  obtain ⟨B, oB, hBb, hBi, hBm, hBj⟩ := key i₂ πD t r ht ht' (by rw [← hpush.w]; exact hn) hr (fun j => e (.inr j))
    (fun j j' h => Sum.inr_injective (e.injective h)) h₂
  subst oA
  subst oB
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hAb hAi hAm hAj hBb hBi hBm hBj
  subst hAb hBb hAi hBi
  obtain ⟨G, -, hG, a, b, hab, ⟨hab₁, hab₂⟩, ⟨hab₃, hab₄⟩, hab₅, hab₆⟩ := oneNodeGluing_exists i₁ i₂ e A B hC hD (by
    rw [← PrestableMap.marking_comp_map, ← PrestableMap.marking_comp_map, hAm, hBm, ← Category.assoc, hpush.w, Category.assoc])
  let φ : F.curve.total ≅ G.curve.total := hpush.isoIsPushout _ _ hab
  have hφl : l ≫ φ.hom = a := hpush.inl_isoIsPushout_hom _ _ hab
  have hφr : r ≫ φ.hom = b := hpush.inr_isoIsPushout_hom _ _ hab
  have hst := hG.mp ((PrestableMap.isStableMap_iff_of_iso (PrestableMap.isoMk (F := F) (G := G)
    (PointedPrestableFamily.isoMk φ
      (hpush.hom_ext (by rw [← Category.assoc, hφl, hab₁, hl]) (by rw [← Category.assoc, hφr, hab₂, hr]))
      (fun j => by
        obtain ⟨j, rfl⟩ := e.surjective j
        rcases j with j | j
        · rw [← hAj, Category.assoc, hφl, hab₅]
        · rw [← hBj, Category.assoc, hφr, hab₆]))
    (hpush.hom_ext (by
      rw [PointedPrestableFamily.isoMk_hom_hom, ← Category.assoc, hφl, hab₃, hAm]) (by
      rw [PointedPrestableFamily.isoMk_hom_hom, ← Category.assoc, hφr, hab₄, hBm])))).mp hF)
  exact ⟨A, B, hC, hD, hst.1, hst.2, l, r, hpush, ⟨hl, hr⟩, ⟨hAm.symm, hBm.symm⟩, hAj, hBj, rfl⟩

/-- **Splitting a stable map at a node.** Over an algebraically closed field, a genus-zero stable map `F` with a
non-smooth point `x` of its curve is glued at `x` from two stable maps. The marks of `F` are distributed over the two
pieces by a set `J`; the two pieces can be taken in either order and their marks numbered in any way. -/
theorem exists_split_of_stable {K : Type} [Field K] [IsAlgClosed K] {V : Scheme.{0}} {q : V ⟶ Spec (.of K)}
    [LocallyOfFiniteType q] {k : ℕ} (F : PrestableMap q k) (hF : F.IsStableMap)
    (hg : Stack.GenusZero F.curve.toBase) (x : F.curve.total) (hx : x ∉ F.curve.toBase.smoothLocus) :
    ∃ J : Set (Fin k), ∀ J' : Set (Fin k), J' = J ∨ J' = Jᶜ → ∀ {n₁ n₂ : ℕ} (i₁ : Fin n₁) (i₂ : Fin n₂)
      (e : OneNodeMarks i₁ i₂ ≃ Fin k), (∀ j, e (.inl j) ∈ J') → (∀ j, e (.inr j) ∉ J') →
      ∃ (A : PrestableMap q n₁) (B : PrestableMap q n₂),
        Stack.GenusZero A.curve.toBase ∧ Stack.GenusZero B.curve.toBase ∧ A.IsStableMap ∧ B.IsStableMap ∧
        ∃ (a : A.curve.total ⟶ F.curve.total) (b : B.curve.total ⟶ F.curve.total),
          IsPushout (A.curve.marking i₁) (B.curve.marking i₂) a b ∧
          (a ≫ F.curve.toBase = A.curve.toBase ∧ b ≫ F.curve.toBase = B.curve.toBase) ∧
          (a ≫ F.map = A.map ∧ b ≫ F.map = B.map) ∧
          (∀ j : {j // j ≠ i₁}, A.curve.marking j.1 ≫ a = F.curve.marking (e (.inl j))) ∧
          (∀ j : {j // j ≠ i₂}, B.curve.marking j.1 ≫ b = F.curve.marking (e (.inr j))) ∧
          ∀ z, (A.curve.marking i₁ ≫ a) z = x := by
  classical
  have hF' : PrestableFamily (F.curve.total ↘ Spec (.of K)) := F.curve.prestableFamily
  obtain ⟨C, D, πC, πD, _, _, s, t, l, r, hC, hD, hs, ht, hs', ht', hl, hr, hp, hx', hσ⟩ :=
    Stack.exists_split_of_genusZero F.curve.total hg x hx
  let QC : Fin k → Prop := fun j => ∃ τ : Spec (.of K) ⟶ C, τ ≫ πC = 𝟙 _ ∧ Set.range τ ⊆ πC.smoothLocus ∧
    τ ≫ l = F.curve.marking j
  let QD : Fin k → Prop := fun j => ∃ τ : Spec (.of K) ⟶ D, τ ≫ πD = 𝟙 _ ∧ Set.range τ ⊆ πD.smoothLocus ∧
    τ ≫ r = F.curve.marking j
  have hor : ∀ j, QC j ∨ QD j := fun j =>
    hσ (F.curve.marking j) (F.curve.marking_comp_toBase j) (F.curve.range_marking_subset_smoothLocus j)
  refine ⟨{j | QC j}, ?_⟩
  rintro J' (rfl | rfl) n₁ n₂ i₁ i₂ e h₁ h₂
  · obtain ⟨A, B, hA, hB, sA, sB, a, b, h1, h2, h3, h4, h5, h6⟩ := exists_stable_pieces F hF πC πD hC hD s t l r
      hs ht hs' ht' hl hr hp (fun z => by rw [hx' z]; exact hx) i₁ i₂ e h₁ (fun j => (hor _).resolve_left (h₂ j))
    exact ⟨A, B, hA, hB, sA, sB, a, b, h1, h2, h3, h4, h5, fun z => by rw [h6]; exact hx' z⟩
  · have hx₂ : ∀ z, (t ≫ r) z = x := by rw [← hp.w]; exact hx'
    obtain ⟨A, B, hA, hB, sA, sB, a, b, h1, h2, h3, h4, h5, h6⟩ := exists_stable_pieces F hF πD πC hD hC t s r l
      ht hs ht' hs' hr hl hp.flip (fun z => by rw [hx₂ z]; exact hx) i₁ i₂ e (fun j => (hor _).resolve_left (h₁ j))
      (fun j => not_not.mp (h₂ j))
    exact ⟨A, B, hA, hB, sA, sB, a, b, h1, h2, h3, h4, h5, fun z => by rw [h6]; exact hx₂ z⟩

end HodgeAtoms
