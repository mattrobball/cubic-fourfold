module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_spectator
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Two moving paths compose when the operator at the end of the first is
the operator at the start of the second. -/
theorem bigJFixed_path_append {B D : C} {a : B ⟶ B} {v : D ⟶ D} {d : B ⟶ D} {L : List C}
    (h : BigJFixedMovingPath L d a v) :
    ∀ {Y : C} {d' : D ⟶ Y} {t : Y ⟶ Y} {L' : List C},
      BigJFixedMovingPath L' d' v t → BigJFixedMovingPath (L ++ L') (d ≫ d') a t := by
  induction h with
  | nil e h =>
    intro Y d' t L' h'
    exact bigJFixed_path_precomp h' e _ h
  | cons W N hk hd hj lp lr il tail ih =>
    intro Y d' t L' h'
    rw [Category.assoc]
    exact BigJFixedMovingPath.cons W N hk hd hj lp lr il (ih h')

/-- An equivariant chain may be restarted from an isomorphic marked arrow
with the corresponding loop. -/
theorem bigJFixed_domainChain_restart {good : C → Prop} {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {G G' B B' Y : C} {tB : G ⟶ B} {l : G ⟶ G} {tB' : G' ⟶ B'} {l' : G' ⟶ G'}
    {L : List C} {d : B' ⟶ Y} {𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB' l' L d 𝒯)
    (g : G ≅ G') (i : B ≅ B') (ht : tB ≫ i.hom = g.hom ≫ tB')
    (hl : l ≫ g.hom = g.hom ≫ l') :
    BigJFixedDomainChain good s tB l L (i.hom ≫ d) 𝒯 := by
  obtain ⟨can, h⟩ := (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mp h
  refine (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mpr ⟨fun X hX f hf => can X hX f ?_, fun E hE A hA => ?_⟩
  · rw [← cancel_epi i.hom, comp_zero, ← Category.assoc, hf]
  · obtain ⟨Φ, hΦ⟩ : ∃ Φ : B ⊞ E ≅ B' ⊞ E, Φ = biprod.mapIso i (Iso.refl E) := ⟨_, rfl⟩
    have Φl : (biprod.inl : B ⟶ B ⊞ E) ≫ Φ.hom = i.hom ≫ biprod.inl := by
      rw [hΦ]; exact biprod.inl_map _ _
    have Φr : (biprod.inr : E ⟶ B ⊞ E) ≫ Φ.hom = biprod.inr := by
      rw [hΦ]; exact (biprod.inr_map _ _).trans (Category.id_comp _)
    have Φl' : (biprod.inl : B' ⟶ B' ⊞ E) ≫ Φ.inv = i.inv ≫ biprod.inl := by
      rw [Iso.comp_inv_eq, Category.assoc, Φl, Iso.inv_hom_id_assoc]
    have Φr' : (biprod.inr : E ⟶ B' ⊞ E) ≫ Φ.inv = biprod.inr := by
      rw [Iso.comp_inv_eq, Φr]
    have hm : biprod.map (i.hom ≫ d) (𝟙 E) = Φ.hom ≫ biprod.map d (𝟙 E) := by
      apply biprod.hom_ext'
      · rw [biprod.inl_map, reassoc_of% Φl, biprod.inl_map, Category.assoc]
      · rw [biprod.inr_map, reassoc_of% Φr, biprod.inr_map]
    have hA' : tB' ≫ biprod.inl ≫ Φ.inv ≫ A ≫ Φ.hom = l' ≫ tB' ≫ biprod.inl := by
      rw [← cancel_epi g.hom, reassoc_of% Φl', ← reassoc_of% ht, Iso.hom_inv_id_assoc,
        reassoc_of% hA, Φl, reassoc_of% ht, reassoc_of% hl]
    obtain ⟨t, p, c, z⟩ := h E hE (Φ.inv ≫ A ≫ Φ.hom) hA'
    refine ⟨t, ?_, c, fun X x l'' hx => z X x l'' ?_⟩
    · rw [hm]
      refine bigJFixed_path_precomp p Φ _ ?_
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hs Φ.hom, Iso.hom_inv_id_assoc]
    · rw [reassoc_of% Φr', reassoc_of% hx, Φr]

/-- The end of an equivariant chain may be replaced by an isomorphic
object; the tracked arrows are transported. -/
theorem bigJFixed_domainChain_postcomp {good : C → Prop} {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {G B Y Y' : C} {tB : G ⟶ B} {l : G ⟶ G}
    {L : List C} {d : B ⟶ Y} {𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯) (e : Y ≅ Y') :
    BigJFixedDomainChain good s tB l L (d ≫ e.hom)
      (fun X τ l' => 𝒯 X (τ ≫ e.inv) l') := by
  obtain ⟨can, h⟩ := (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mp h
  refine (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mpr ⟨fun X hX f hf => ?_, fun E hE A hA => ?_⟩
  · have h₀ := can X hX (e.hom ≫ f) (by rw [← Category.assoc, hf])
    rw [← cancel_epi e.hom, h₀, comp_zero]
  · obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Y ⊞ E ≅ Y' ⊞ E, Ψ = biprod.mapIso e (Iso.refl E) := ⟨_, rfl⟩
    have Ψl : (biprod.inl : Y ⟶ Y ⊞ E) ≫ Ψ.hom = e.hom ≫ biprod.inl := by
      rw [hΨ]; exact biprod.inl_map _ _
    have Ψr : (biprod.inr : E ⟶ Y ⊞ E) ≫ Ψ.hom = biprod.inr := by
      rw [hΨ]; exact (biprod.inr_map _ _).trans (Category.id_comp _)
    have Ψl' : (biprod.inl : Y' ⟶ Y' ⊞ E) ≫ Ψ.inv = e.inv ≫ biprod.inl := by
      rw [Iso.comp_inv_eq, Category.assoc, Ψl, Iso.inv_hom_id_assoc]
    have Ψr' : (biprod.inr : E ⟶ Y' ⊞ E) ≫ Ψ.inv = biprod.inr := by
      rw [Iso.comp_inv_eq, Ψr]
    have hm : biprod.map (d ≫ e.hom) (𝟙 E) = biprod.map d (𝟙 E) ≫ Ψ.hom := by
      apply biprod.hom_ext'
      · rw [biprod.inl_map, biprod.inl_map_assoc, Ψl, Category.assoc]
      · rw [biprod.inr_map, biprod.inr_map_assoc, Ψr]
    obtain ⟨t, p, c, z⟩ := h E hE A hA
    refine ⟨Ψ.inv ≫ t ≫ Ψ.hom, ?_, fun X τ l' hτ => ?_, fun X x l' hx => ?_⟩
    · rw [hm]
      refine bigJFixed_path_postcomp p Ψ _ ?_
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hs Ψ.hom, Iso.hom_inv_id_assoc]
    · have h₁ := c X (τ ≫ e.inv) l' hτ
      rw [Category.assoc] at h₁
      rw [reassoc_of% Ψl', reassoc_of% h₁, Ψl, Iso.inv_hom_id_assoc]
    · rw [reassoc_of% Ψr', reassoc_of% (z X x l' hx), Ψr]

/-- Continue an equivariant chain on the first summand of its end. If the
marked arrow of a second chain, followed by the inclusion of the first
summand, is tracked by the first chain with the loop of the second, then
the two chains compose; the second summand is carried along. -/
theorem bigJFixed_domainChain_continue {good : C → Prop} {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    (hsum : ∀ X Y : C, good X → good Y → good (X ⊞ Y))
    {G B D₁ S G₂ Y₂ : C} {tB : G ⟶ B} {l : G ⟶ G}
    {L : List C} {d : B ⟶ D₁ ⊞ S} {𝒯 : ∀ X : C, (X ⟶ D₁ ⊞ S) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯) (hS : good S)
    {t₂ : G₂ ⟶ D₁} {l₂ : G₂ ⟶ G₂} {L₂ : List C} {d₂ : D₁ ⟶ Y₂}
    {𝒯₂ : ∀ X : C, (X ⟶ Y₂) → (X ⟶ X) → Prop}
    (h₂ : BigJFixedDomainChain good s t₂ l₂ L₂ d₂ 𝒯₂)
    (htr : 𝒯 G₂ (t₂ ≫ biprod.inl) l₂) :
    BigJFixedDomainChain good s tB l (L ++ L₂) (d ≫ biprod.map d₂ (𝟙 S))
      (fun X τ l' => (∃ τ₂ : X ⟶ Y₂, 𝒯₂ X τ₂ l' ∧ τ = τ₂ ≫ biprod.inl) ∨
        ∃ τ₁ : X ⟶ S, 𝒯 X (τ₁ ≫ biprod.inr) l' ∧ τ = τ₁ ≫ biprod.inr) := by
  obtain ⟨can, h⟩ := (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mp h
  obtain ⟨can₂, h₂⟩ := (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mp h₂
  have conj : ∀ {P P' X : C} (φ : P ≅ P') (t : P ⟶ P) (x : X ⟶ P) (x' : X ⟶ P')
      (l' : X ⟶ X), x ≫ φ.hom = x' → x ≫ t = l' ≫ x → x' ≫ φ.inv ≫ t ≫ φ.hom = l' ≫ x' := by
    intro P P' X φ t x x' l' hx hxt
    rw [← hx, Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hxt]
  refine (bigJFixed_domainChain_iff _ _ _ _ _ _ _).mpr ⟨fun X hX f hf => ?_, fun E hE A hA => ?_⟩
  · have h₁ : biprod.map d₂ (𝟙 S) ≫ f = 0 :=
      can X hX _ (by simpa only [Category.assoc] using hf)
    apply biprod.hom_ext'
    · rw [comp_zero]
      refine can₂ X hX _ ?_
      rw [← biprod.inl_map_assoc d₂ (𝟙 S), h₁, comp_zero]
    · have h₃ := biprod.inr_map_assoc d₂ (𝟙 S) f
      rw [h₁, comp_zero, Category.id_comp] at h₃
      rw [comp_zero]
      exact h₃.symm
  · obtain ⟨t, p, c, z⟩ := h E hE A hA
    obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := bigJFixed_biprod_assoc D₁ S E
    obtain ⟨⟨a₁', a₂', a₃'⟩, b₁', b₂', b₃'⟩ := bigJFixed_biprod_assoc Y₂ S E
    obtain ⟨α, hα⟩ : ∃ α : (D₁ ⊞ S) ⊞ E ≅ D₁ ⊞ (S ⊞ E), α = biprod.associator D₁ S E :=
      ⟨_, rfl⟩
    obtain ⟨β, hβ⟩ : ∃ β : Y₂ ⊞ (S ⊞ E) ≅ (Y₂ ⊞ S) ⊞ E,
      β = (biprod.associator Y₂ S E).symm := ⟨_, rfl⟩
    rw [← hα] at a₁ a₂ a₃ b₁ b₂ b₃
    have β₁ : (biprod.inl : Y₂ ⟶ Y₂ ⊞ (S ⊞ E)) ≫ β.hom = biprod.inl ≫ biprod.inl := by
      rw [hβ]; exact b₁'
    have β₂ : biprod.inl ≫ (biprod.inr : S ⊞ E ⟶ Y₂ ⊞ (S ⊞ E)) ≫ β.hom =
        biprod.inr ≫ biprod.inl := by
      rw [hβ]; exact b₂'
    have β₃ : biprod.inr ≫ (biprod.inr : S ⊞ E ⟶ Y₂ ⊞ (S ⊞ E)) ≫ β.hom = biprod.inr := by
      rw [hβ]; exact b₃'
    have hA₂ : t₂ ≫ biprod.inl ≫ α.inv ≫ t ≫ α.hom = l₂ ≫ t₂ ≫ biprod.inl := by
      have h' := conj α t ((t₂ ≫ biprod.inl) ≫ biprod.inl) (t₂ ≫ biprod.inl) l₂
        (by simp only [Category.assoc]; rw [a₁])
        (by simpa only [Category.assoc] using c G₂ (t₂ ≫ biprod.inl) l₂ htr)
      simpa only [Category.assoc] using h'
    obtain ⟨t', p', c', z'⟩ := h₂ (S ⊞ E) (hsum _ _ hS hE) (α.inv ≫ t ≫ α.hom) hA₂
    have hm : biprod.map (d ≫ biprod.map d₂ (𝟙 S)) (𝟙 E) =
        ((biprod.map d (𝟙 E) ≫ α.hom) ≫ biprod.map d₂ (𝟙 (S ⊞ E))) ≫ β.hom := by
      have hn : α.hom ≫ biprod.map d₂ (𝟙 (S ⊞ E)) ≫ β.hom =
          biprod.map (biprod.map d₂ (𝟙 S)) (𝟙 E) := by
        apply biprod.hom_ext'
        · apply biprod.hom_ext'
          · rw [reassoc_of% a₁, biprod.inl_map_assoc, β₁, biprod.inl_map,
              biprod.inl_map_assoc]
          · rw [reassoc_of% a₂, biprod.inr_map_assoc, Category.id_comp, β₂, biprod.inl_map,
              biprod.inr_map_assoc, Category.id_comp]
        · rw [reassoc_of% a₃, biprod.inr_map_assoc, Category.id_comp, β₃, biprod.inr_map,
            Category.id_comp]
      simp only [Category.assoc]
      rw [hn]
      apply biprod.hom_ext'
      · rw [biprod.inl_map, biprod.inl_map_assoc, biprod.inl_map, Category.assoc]
      · rw [biprod.inr_map, biprod.inr_map_assoc, biprod.inr_map, Category.id_comp,
          Category.id_comp]
    refine ⟨β.inv ≫ t' ≫ β.hom, ?_, ?_, ?_⟩
    · rw [hm]
      refine bigJFixed_path_postcomp
        (bigJFixed_path_append (bigJFixed_path_postcomp p α _ ?_) p') β _ ?_
      · rw [Preadditive.sub_comp, Preadditive.comp_sub, hs α.hom, Iso.hom_inv_id_assoc]
      · rw [Preadditive.sub_comp, Preadditive.comp_sub, hs β.hom, Iso.hom_inv_id_assoc]
    · rintro X τ l' (⟨τ₂, hτ, rfl⟩ | ⟨τ₁, hτ, rfl⟩)
      · have h' := conj β t' (τ₂ ≫ biprod.inl) ((τ₂ ≫ biprod.inl) ≫ biprod.inl) l'
          (by simp only [Category.assoc]; rw [β₁])
          (by simpa only [Category.assoc] using c' X τ₂ l' hτ)
        simpa only [Category.assoc] using h'
      · have h₀ := conj α t ((τ₁ ≫ biprod.inr) ≫ biprod.inl) ((τ₁ ≫ biprod.inl) ≫ biprod.inr) l'
          (by simp only [Category.assoc]; rw [a₂])
          (by simpa only [Category.assoc] using c X (τ₁ ≫ biprod.inr) l' hτ)
        have h₁ := z' X (τ₁ ≫ biprod.inl) l' (by simpa only [Category.assoc] using h₀)
        have h' := conj β t' ((τ₁ ≫ biprod.inl) ≫ biprod.inr) ((τ₁ ≫ biprod.inr) ≫ biprod.inl) l'
          (by simp only [Category.assoc]; rw [β₂])
          (by simpa only [Category.assoc] using h₁)
        simpa only [Category.assoc] using h'
    · intro X x l' hx
      have h₀ := conj α t (x ≫ biprod.inr) ((x ≫ biprod.inr) ≫ biprod.inr) l'
        (by simp only [Category.assoc]; rw [a₃])
        (by simpa only [Category.assoc] using z X x l' hx)
      have h₁ := z' X (x ≫ biprod.inr) l' (by simpa only [Category.assoc] using h₀)
      have h' := conj β t' ((x ≫ biprod.inr) ≫ biprod.inr) (x ≫ biprod.inr) l'
        (by simp only [Category.assoc]; rw [β₃])
        (by simpa only [Category.assoc] using h₁)
      simpa only [Category.assoc] using h'

end HodgeAtoms.Stack
