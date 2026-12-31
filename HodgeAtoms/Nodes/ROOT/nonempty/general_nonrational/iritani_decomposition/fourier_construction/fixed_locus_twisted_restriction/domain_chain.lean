module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.moving_path
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_spectator
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- An equivariant chain from one object with a marked arrow into it. For
every admissible extra summand and every operator on the sum that
intertwines the marked arrow with its loop, there is an operator at the
end, a chain of triangles between the two differences from the scalar,
and the end operator intertwines every tracked arrow with its loop. Maps
out of the end are detected on the start. -/
def BigJFixedDomainChain (good : C → Prop) (s : ∀ X : C, X ⟶ X) {G B Y : C} (tB : G ⟶ B)
    (l : G ⟶ G) (L : List C) (d : B ⟶ Y) (𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop) : Prop :=
  (∀ X : C, good X → ∀ f : Y ⟶ X, d ≫ f = 0 → f = 0) ∧
  ∀ E : C, good E → ∀ A : B ⊞ E ⟶ B ⊞ E, tB ≫ biprod.inl ≫ A = l ≫ tB ≫ biprod.inl →
    ∃ t : Y ⊞ E ⟶ Y ⊞ E,
      BigJFixedMovingPath L (biprod.map d (𝟙 E)) (A - s (B ⊞ E)) (t - s (Y ⊞ E)) ∧
      (∀ (X : C) (τ : X ⟶ Y) (l' : X ⟶ X), 𝒯 X τ l' →
        τ ≫ biprod.inl ≫ t = l' ≫ τ ≫ biprod.inl) ∧
      ∀ (X : C) (z : X ⟶ E) (l' : X ⟶ X), z ≫ biprod.inr ≫ A = l' ≫ z ≫ biprod.inr →
        z ≫ biprod.inr ≫ t = l' ≫ z ≫ biprod.inr

/-- The defining conditions of an equivariant chain. -/
theorem bigJFixed_domainChain_iff (good : C → Prop) (s : ∀ X : C, X ⟶ X) {G B Y : C}
    (tB : G ⟶ B) (l : G ⟶ G) (L : List C) (d : B ⟶ Y)
    (𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop) :
    BigJFixedDomainChain good s tB l L d 𝒯 ↔
    ((∀ X : C, good X → ∀ f : Y ⟶ X, d ≫ f = 0 → f = 0) ∧
    ∀ E : C, good E → ∀ A : B ⊞ E ⟶ B ⊞ E, tB ≫ biprod.inl ≫ A = l ≫ tB ≫ biprod.inl →
      ∃ t : Y ⊞ E ⟶ Y ⊞ E,
        BigJFixedMovingPath L (biprod.map d (𝟙 E)) (A - s (B ⊞ E)) (t - s (Y ⊞ E)) ∧
        (∀ (X : C) (τ : X ⟶ Y) (l' : X ⟶ X), 𝒯 X τ l' →
          τ ≫ biprod.inl ≫ t = l' ≫ τ ≫ biprod.inl) ∧
        ∀ (X : C) (z : X ⟶ E) (l' : X ⟶ X), z ≫ biprod.inr ≫ A = l' ≫ z ≫ biprod.inr →
          z ≫ biprod.inr ≫ t = l' ≫ z ≫ biprod.inr) := Iff.rfl

/-- A chain tracks every smaller family of arrows. -/
theorem bigJFixed_domainChain_mono {good : C → Prop} {s : ∀ X : C, X ⟶ X} {G B Y : C}
    {tB : G ⟶ B} {l : G ⟶ G} {L : List C} {d : B ⟶ Y}
    {𝒯 𝒯' : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯)
    (hT : ∀ (X : C) (τ : X ⟶ Y) (l' : X ⟶ X), 𝒯' X τ l' → 𝒯 X τ l') :
    BigJFixedDomainChain good s tB l L d 𝒯' := by
  obtain ⟨can, h⟩ := h
  refine ⟨can, fun E hE A hA => ?_⟩
  obtain ⟨t, p, c, z⟩ := h E hE A hA
  exact ⟨t, p, fun X τ l' hτ => c X τ l' (hT X τ l' hτ), z⟩

/-- For a scalar commuting with all maps, a chain between the differences
from the scalar intertwines the two operators themselves. -/
theorem bigJFixed_path_scalar_comm (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) {B D : C} {a : B ⟶ B} {v : D ⟶ D}
    {d : B ⟶ D} {L : List C} (h : BigJFixedMovingPath L d (a - s B) (v - s D)) :
    a ≫ d = d ≫ v := by
  have h₀ := bigJFixed_path_comm h
  rw [Preadditive.sub_comp, Preadditive.comp_sub, hs d] at h₀
  exact sub_left_injective h₀

/-- The summands of a reassociated biproduct. -/
theorem bigJFixed_biprod_assoc (P Q S : C) :
    (biprod.inl ≫ biprod.inl ≫ (biprod.associator P Q S).hom = biprod.inl ∧
    biprod.inr ≫ biprod.inl ≫ (biprod.associator P Q S).hom = biprod.inl ≫ biprod.inr ∧
    biprod.inr ≫ (biprod.associator P Q S).hom = biprod.inr ≫ biprod.inr) ∧
    (biprod.inl ≫ (biprod.associator P Q S).inv = biprod.inl ≫ biprod.inl ∧
    biprod.inl ≫ biprod.inr ≫ (biprod.associator P Q S).inv = biprod.inr ≫ biprod.inl ∧
    biprod.inr ≫ biprod.inr ≫ (biprod.associator P Q S).inv = biprod.inr) := by
  have a₁ : (biprod.inl : P ⟶ P ⊞ Q) ≫ biprod.inl ≫ (biprod.associator P Q S).hom =
      biprod.inl := by
    ext <;> simp
  have a₂ : (biprod.inr : Q ⟶ P ⊞ Q) ≫ biprod.inl ≫ (biprod.associator P Q S).hom =
      biprod.inl ≫ biprod.inr := by
    ext <;> simp
  have a₃ : (biprod.inr : S ⟶ (P ⊞ Q) ⊞ S) ≫ (biprod.associator P Q S).hom =
      biprod.inr ≫ biprod.inr := by
    ext <;> simp
  refine ⟨⟨a₁, a₂, a₃⟩, ?_, ?_, ?_⟩
  · rw [Iso.comp_inv_eq, Category.assoc, a₁]
  · rw [← Category.assoc, Iso.comp_inv_eq, Category.assoc, a₂]
  · rw [← Category.assoc, Iso.comp_inv_eq, a₃]

/-- Move an extra summand past a splitting of the first summand. -/
theorem bigJFixed_chain_reassoc {B₁ B₂ D : C} (j : B₁ ⊞ B₂ ≅ D) (E : C) :
    ∃ Φ : D ⊞ E ≅ B₁ ⊞ (B₂ ⊞ E),
      biprod.inl ≫ Φ.inv = biprod.inl ≫ j.hom ≫ biprod.inl ∧
      biprod.inl ≫ biprod.inr ≫ Φ.inv = biprod.inr ≫ j.hom ≫ biprod.inl ∧
      biprod.inr ≫ biprod.inr ≫ Φ.inv = biprod.inr ∧
      biprod.inl ≫ Φ.hom = j.inv ≫ biprod.map (𝟙 B₁) biprod.inl ∧
      biprod.inr ≫ Φ.hom = biprod.inr ≫ biprod.inr := by
  obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := bigJFixed_biprod_assoc B₁ B₂ E
  refine ⟨biprod.mapIso j.symm (Iso.refl E) ≪≫ biprod.associator B₁ B₂ E, ?_, ?_, ?_, ?_, ?_⟩
  · change biprod.inl ≫ (biprod.associator B₁ B₂ E).inv ≫ biprod.map j.hom (𝟙 E) = _
    rw [← Category.assoc, b₁, Category.assoc, biprod.inl_map]
  · change biprod.inl ≫ biprod.inr ≫ (biprod.associator B₁ B₂ E).inv ≫
      biprod.map j.hom (𝟙 E) = _
    have h := b₂ =≫ biprod.map j.hom (𝟙 E)
    simpa only [Category.assoc, biprod.inl_map] using h
  · change biprod.inr ≫ biprod.inr ≫ (biprod.associator B₁ B₂ E).inv ≫
      biprod.map j.hom (𝟙 E) = _
    have h := b₃ =≫ biprod.map j.hom (𝟙 E)
    simpa only [Category.assoc, biprod.inr_map, Category.id_comp] using h
  · change biprod.inl ≫ biprod.map j.inv (𝟙 E) ≫ (biprod.associator B₁ B₂ E).hom = _
    rw [biprod.inl_map_assoc]
    congr 1
    apply biprod.hom_ext'
    · rw [a₁, biprod.inl_map, Category.id_comp]
    · rw [a₂, biprod.inr_map]
  · change biprod.inr ≫ biprod.map j.inv (𝟙 E) ≫ (biprod.associator B₁ B₂ E).hom = _
    rw [biprod.inr_map_assoc, Category.id_comp, a₃]

/-- A comparison isomorphism that respects the marked arrows is a chain
with no triangle. -/
theorem bigJFixed_domainChain_seed (good : C → Prop) (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {G B Y : C} (tB : G ⟶ B) (l : G ⟶ G) (i : B ≅ Y) :
    BigJFixedDomainChain good s tB l [] i.hom
      (fun X τ l' => ∃ c : G ⟶ X, IsIso c ∧ tB ≫ i.hom = c ≫ τ ∧ l ≫ c = c ≫ l') := by
  refine ⟨fun X _ f hf => ?_, fun E _ A hA => ?_⟩
  · rw [← cancel_epi i.hom, hf, comp_zero]
  · obtain ⟨e, he, he'⟩ : ∃ e : B ⊞ E ≅ Y ⊞ E, e.hom = biprod.map i.hom (𝟙 E) ∧
        e.inv = biprod.map i.inv (𝟙 E) := ⟨biprod.mapIso i (Iso.refl E), rfl, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = e.inv ≫ A ≫ e.hom := ⟨_, rfl⟩
    have het : e.hom ≫ t = A ≫ e.hom := by rw [ht, e.hom_inv_id_assoc]
    refine ⟨t, ?_, ?_, ?_⟩
    · have p := BigJFixedMovingPath.nil (a := A - s (B ⊞ E)) (v := t - s (Y ⊞ E)) e (by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, het, hs e.hom])
      rwa [he] at p
    · rintro X τ l' ⟨c, hc, h₁, h₂⟩
      rw [← cancel_epi c]
      have e₁ : c ≫ τ ≫ biprod.inl ≫ t = (tB ≫ biprod.inl) ≫ e.hom ≫ t := by
        rw [he, Category.assoc, biprod.inl_map_assoc, ← Category.assoc tB, h₁, Category.assoc]
      rw [e₁, het, ← Category.assoc, Category.assoc tB, hA, Category.assoc, Category.assoc, he,
        biprod.inl_map, ← Category.assoc tB, h₁, Category.assoc, ← Category.assoc l, h₂,
        Category.assoc]
    · intro X z l' hz
      have e₁ : z ≫ biprod.inr ≫ t = (z ≫ biprod.inr ≫ A) ≫ e.hom := by
        rw [ht, he', biprod.inr_map_assoc, Category.id_comp, Category.assoc, Category.assoc]
      rw [e₁, hz, Category.assoc, Category.assoc, he, biprod.inr_map, Category.id_comp]

/-- One cut extends an equivariant chain. The cut triangle starts at the
fibre, the operator on the fibre is intertwined with the loop through the
marked arrow, and the third term splits into the start of the given chain
and one more summand, which becomes part of the extra summand. -/
theorem bigJFixed_domainChain_step (good : C → Prop) (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    (hsh : ∀ X : C, (s X)⟦(1 : ℤ)⟧' = s (X⟦(1 : ℤ)⟧))
    (hsum : ∀ X Y : C, good X → good Y → good (X ⊞ Y))
    {G R K B D B₁ B₂ G₁ Y₁ Z : C}
    {k₀ : K ⟶ G} {tB : G ⟶ B} {r : B ⟶ D} {δ : D ⟶ K⟦(1 : ℤ)⟧}
    (W : Triangle.mk (k₀ ≫ tB) r δ ∈ distTriang C)
    (w : K ⟶ K) {l : G ⟶ G} (hw : w ≫ k₀ ≫ tB = k₀ ≫ l ≫ tB)
    (N : Retract Z K) (lp : N.i ≫ (w - s K) = 0) (lr : (w - s K) ≫ N.r = 0)
    (il : IsIso ((w - s K) + N.r ≫ N.i))
    (hz : ∀ X : C, good X → ∀ φ : K⟦(1 : ℤ)⟧ ⟶ X, φ = 0)
    (hD : good D) (hB₂ : good B₂)
    {tW : R ⟶ K⟦(1 : ℤ)⟧} {m : K⟦(1 : ℤ)⟧ ⟶ G⟦(1 : ℤ)⟧} {cb : G ⟶ R}
    (T : Triangle.mk tW m (-cb⟦(1 : ℤ)⟧') ∈ distTriang C)
    {tD : R ⟶ D} (hr : tB ≫ r = cb ≫ tD)
    {lR : R ⟶ R} (hl : l ≫ cb = cb ≫ lR)
    (j : B₁ ⊞ B₂ ≅ D) {t₁ : G₁ ⟶ B₁} {c₁ : G₁ ⟶ R}
    (h₁ : t₁ ≫ biprod.inl ≫ j.hom = c₁ ≫ tD)
    {l₁ : G₁ ⟶ G₁} (hl₁ : l₁ ≫ c₁ = c₁ ≫ lR)
    {L : List C} {d₁ : B₁ ⟶ Y₁} {𝒯 : ∀ X : C, (X ⟶ Y₁) → (X ⟶ X) → Prop}
    (ih : BigJFixedDomainChain good s t₁ l₁ L d₁ 𝒯) :
    BigJFixedDomainChain good s tB l (Z :: L) (r ≫ j.inv ≫ biprod.map d₁ (𝟙 B₂))
      (fun X τ l' => (∃ τ₁ : X ⟶ Y₁, 𝒯 X τ₁ l' ∧ τ = τ₁ ≫ biprod.inl) ∨
        ∃ (τ₂ : X ⟶ B₂) (c₂ : X ⟶ R), τ = τ₂ ≫ biprod.inr ∧
          τ₂ ≫ biprod.inr ≫ j.hom = c₂ ≫ tD ∧ l' ≫ c₂ = c₂ ≫ lR) := by
  obtain ⟨can₁, ih⟩ := ih
  refine ⟨?_, ?_⟩
  · intro X hX f hf
    have h₀ : j.inv ≫ biprod.map d₁ (𝟙 B₂) ≫ f = 0 :=
      bigJFixed_cut_cancel W (hz X hX) _ (by simpa only [Category.assoc] using hf)
    have h₁' : biprod.map d₁ (𝟙 B₂) ≫ f = 0 := by
      rw [← cancel_epi j.inv, h₀, comp_zero]
    apply biprod.hom_ext'
    · rw [comp_zero]
      refine can₁ X hX _ ?_
      rw [← biprod.inl_map_assoc d₁ (𝟙 B₂), h₁', comp_zero]
    · have h₂ := biprod.inr_map_assoc d₁ (𝟙 B₂) f
      rw [h₁', comp_zero, Category.id_comp] at h₂
      rw [comp_zero]
      exact h₂.symm
  · intro E hE A hA
    have W' := bigJFixed_spectator_triangle W E
    have hk : w ≫ (k₀ ≫ tB) ≫ (biprod.inl : B ⟶ B ⊞ E) = ((k₀ ≫ tB) ≫ biprod.inl) ≫ A := by
      calc w ≫ (k₀ ≫ tB) ≫ (biprod.inl : B ⟶ B ⊞ E)
          = (w ≫ k₀ ≫ tB) ≫ biprod.inl := by simp only [Category.assoc]
        _ = (k₀ ≫ l ≫ tB) ≫ biprod.inl := by rw [hw]
        _ = k₀ ≫ (l ≫ tB ≫ biprod.inl) := by simp only [Category.assoc]
        _ = k₀ ≫ (tB ≫ biprod.inl ≫ A) := by rw [hA]
        _ = ((k₀ ≫ tB) ≫ biprod.inl) ≫ A := by simp only [Category.assoc]
    obtain ⟨v, hd, hj⟩ := bigJFixed_path_fill W' w A hk
    have hv : (tD ≫ biprod.inl) ≫ v = lR ≫ tD ≫ (biprod.inl : D ⟶ D ⊞ E) :=
      bigJFixed_path_transfer T (hz _ (hsum _ _ hD hE)) (tB := tB ≫ biprod.inl)
        (by rw [Category.assoc, biprod.inl_map, ← Category.assoc, hr, Category.assoc]) hd hl
        (by rw [Category.assoc]; exact hA)
    obtain ⟨Φ, Φ₁, Φ₂, Φ₃, Φ₄, Φ₅⟩ := bigJFixed_chain_reassoc j E
    obtain ⟨⟨a₁, a₂, a₃⟩, b₁, b₂, b₃⟩ := bigJFixed_biprod_assoc Y₁ B₂ E
    obtain ⟨A', hA'⟩ : ∃ A', A' = Φ.inv ≫ v ≫ Φ.hom := ⟨_, rfl⟩
    have key : ∀ {X : C} (x : X ⟶ B₁ ⊞ (B₂ ⊞ E)) (y : X ⟶ R) (l' : X ⟶ X),
        x ≫ Φ.inv = y ≫ tD ≫ biprod.inl → l' ≫ y = y ≫ lR → x ≫ A' = l' ≫ x := by
      intro X x y l' hx hy
      have e₁ : x ≫ A' = (x ≫ Φ.inv) ≫ v ≫ Φ.hom := by rw [hA', Category.assoc]
      have e₂ : (y ≫ tD ≫ biprod.inl) ≫ v ≫ Φ.hom = y ≫ ((tD ≫ biprod.inl) ≫ v) ≫ Φ.hom := by
        simp only [Category.assoc]
      have e₃ : y ≫ (lR ≫ tD ≫ biprod.inl) ≫ Φ.hom = (y ≫ lR) ≫ (tD ≫ biprod.inl) ≫ Φ.hom := by
        simp only [Category.assoc]
      have e₄ : (l' ≫ y) ≫ (tD ≫ biprod.inl) ≫ Φ.hom = l' ≫ (y ≫ tD ≫ biprod.inl) ≫ Φ.hom := by
        simp only [Category.assoc]
      rw [e₁, hx, e₂, hv, e₃, ← hy, e₄, ← hx, Category.assoc, Φ.inv_hom_id, Category.comp_id]
    have hA₁ : t₁ ≫ biprod.inl ≫ A' = l₁ ≫ t₁ ≫ biprod.inl := by
      have h := key (t₁ ≫ biprod.inl) c₁ l₁ (by
        rw [Category.assoc, Φ₁, ← Category.assoc, ← Category.assoc, Category.assoc t₁, h₁,
          Category.assoc]) hl₁
      simpa only [Category.assoc] using h
    obtain ⟨t', path', comp', spec'⟩ := ih (B₂ ⊞ E) (hsum _ _ hB₂ hE) A' hA₁
    obtain ⟨t, ht⟩ : ∃ t, t = (biprod.associator Y₁ B₂ E).hom ≫ t' ≫
        (biprod.associator Y₁ B₂ E).inv := ⟨_, rfl⟩
    have ht' : t' ≫ (biprod.associator Y₁ B₂ E).inv = (biprod.associator Y₁ B₂ E).inv ≫ t := by
      rw [ht, Iso.inv_hom_id_assoc]
    refine ⟨t, ?_, ?_, ?_⟩
    · have hΦ : (v - s (D ⊞ E)) ≫ Φ.hom = Φ.hom ≫ (A' - s (B₁ ⊞ (B₂ ⊞ E))) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, hs Φ.hom, hA', Φ.hom_inv_id_assoc]
      have hΨ : (t' - s (Y₁ ⊞ (B₂ ⊞ E))) ≫ (biprod.associator Y₁ B₂ E).inv =
          (biprod.associator Y₁ B₂ E).inv ≫ (t - s ((Y₁ ⊞ B₂) ⊞ E)) := by
        rw [Preadditive.sub_comp, Preadditive.comp_sub, ht', hs]
      have tail := bigJFixed_path_postcomp (bigJFixed_path_precomp path' Φ _ hΦ)
        (biprod.associator Y₁ B₂ E).symm _ hΨ
      have p := BigJFixedMovingPath.cons W' N
        (w := w - s K) (a := A - s (B ⊞ E)) (v := v - s (D ⊞ E))
        (by rw [Preadditive.sub_comp, Preadditive.comp_sub, hk, hs])
        (by rw [Preadditive.sub_comp, Preadditive.comp_sub, hd, hs])
        (by rw [Preadditive.sub_comp, Functor.map_sub, Preadditive.comp_sub, hj, hsh, hs])
        lp lr il tail
      have em : biprod.map r (𝟙 E) ≫ (Φ.hom ≫ biprod.map d₁ (𝟙 (B₂ ⊞ E))) ≫
          (biprod.associator Y₁ B₂ E).symm.hom =
          biprod.map (r ≫ j.inv ≫ biprod.map d₁ (𝟙 B₂)) (𝟙 E) := by
        change biprod.map r (𝟙 E) ≫ (Φ.hom ≫ biprod.map d₁ (𝟙 (B₂ ⊞ E))) ≫
          (biprod.associator Y₁ B₂ E).inv = _
        apply biprod.hom_ext'
        · rw [biprod.inl_map_assoc, biprod.inl_map, Category.assoc, reassoc_of% Φ₄]
          simp only [Category.assoc]
          congr 2
          apply biprod.hom_ext'
          · rw [biprod.inl_map_assoc, Category.id_comp, biprod.inl_map_assoc, b₁,
              biprod.inl_map_assoc]
          · rw [biprod.inr_map_assoc, biprod.inr_map_assoc, Category.id_comp, b₂,
              biprod.inr_map_assoc, Category.id_comp]
        · rw [biprod.inr_map_assoc, Category.id_comp, biprod.inr_map, Category.id_comp,
            Category.assoc, reassoc_of% Φ₅, biprod.inr_map_assoc, Category.id_comp, b₃]
      rwa [em] at p
    · rintro X τ l' (⟨τ₁, hτ, rfl⟩ | ⟨τ₂, c₂, rfl, hc, hl₂⟩)
      · have h := comp' X τ₁ l' hτ
        have e₁ : (τ₁ ≫ biprod.inl) ≫ biprod.inl ≫ t =
            (τ₁ ≫ biprod.inl ≫ t') ≫ (biprod.associator Y₁ B₂ E).inv := by
          rw [ht]
          simp only [Category.assoc]
          rw [reassoc_of% a₁]
        rw [e₁, h, Category.assoc, Category.assoc, b₁, Category.assoc]
      · have h := spec' X (τ₂ ≫ biprod.inl) l' (by
          have h' := key ((τ₂ ≫ biprod.inl) ≫ biprod.inr) c₂ l' (by
            rw [Category.assoc, Category.assoc, Φ₂, ← Category.assoc, ← Category.assoc,
              Category.assoc τ₂, hc, Category.assoc]) hl₂
          simpa only [Category.assoc] using h')
        have e₁ : (τ₂ ≫ biprod.inr) ≫ biprod.inl ≫ t =
            ((τ₂ ≫ biprod.inl) ≫ biprod.inr ≫ t') ≫ (biprod.associator Y₁ B₂ E).inv := by
          rw [ht]
          simp only [Category.assoc]
          rw [reassoc_of% a₂]
        rw [e₁, h]
        simp only [Category.assoc]
        rw [b₂]
    · intro X z l' hz
      have hzv : z ≫ biprod.inr ≫ v = l' ≫ z ≫ (biprod.inr : E ⟶ D ⊞ E) := by
        have e₁ : z ≫ biprod.inr ≫ v = (z ≫ biprod.inr ≫ A) ≫ biprod.map r (𝟙 E) := by
          rw [Category.assoc, Category.assoc, hd, biprod.inr_map_assoc, Category.id_comp]
        rw [e₁, hz, Category.assoc, Category.assoc, biprod.inr_map, Category.id_comp]
      have h := spec' X (z ≫ biprod.inr) l' (by
        have e₁ : (z ≫ biprod.inr) ≫ biprod.inr ≫ A' =
            (z ≫ biprod.inr ≫ v) ≫ Φ.hom := by
          rw [hA']
          simp only [Category.assoc]
          rw [reassoc_of% Φ₃]
        rw [e₁, hzv]
        simp only [Category.assoc]
        rw [Φ₅])
      have e₂ : z ≫ biprod.inr ≫ t =
          ((z ≫ biprod.inr) ≫ biprod.inr ≫ t') ≫ (biprod.associator Y₁ B₂ E).inv := by
        rw [ht]
        simp only [Category.assoc]
        rw [reassoc_of% a₃]
      rw [e₂, h]
      simp only [Category.assoc]
      rw [b₃]

end HodgeAtoms.Stack
