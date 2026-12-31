module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.path_spectator
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- When the tracked arrows of an equivariant chain are jointly epimorphic,
the operator at its end is determined. Any operator at the start that
intertwines the marked arrow with its loop, and any operator at the end
that intertwines every tracked arrow with its loop, are joined by the chain
of triangles after subtracting the scalar. -/
theorem bigJFixed_point_path (good : C → Prop) (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {G B Y : C} {tB : G ⟶ B} {l : G ⟶ G} {L : List C} {d : B ⟶ Y}
    {𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯)
    (u : B ⟶ B) (v : Y ⟶ Y) (hu : tB ≫ u = l ≫ tB)
    (hv : ∀ (X : C) (τ : X ⟶ Y) (w : X ⟶ X), 𝒯 X τ w → τ ≫ v = w ≫ τ)
    (hepi : ∀ f : Y ⟶ Y, (∀ (X : C) (τ : X ⟶ Y) (w : X ⟶ X), 𝒯 X τ w → τ ≫ f = 0) → f = 0) :
    BigJFixedMovingPath L d (u - s B) (v - s Y) := by
  obtain ⟨-, hstep⟩ := (bigJFixed_domainChain_iff good s tB l L d 𝒯).mp h
  have hA : tB ≫ biprod.inl ≫ biprod.map u (𝟙 (0 : C)) = l ≫ tB ≫ biprod.inl := by
    rw [biprod.inl_map, reassoc_of% hu]
  obtain ⟨t, hp, htr, -⟩ := hstep 0 h0 (biprod.map u (𝟙 (0 : C))) hA
  have hfB : (biprod.fst : B ⊞ (0 : C) ⟶ B) ≫ biprod.inl = 𝟙 _ := by
    ext
    simp
  have hfY : (biprod.fst : Y ⊞ (0 : C) ⟶ Y) ≫ biprod.inl = 𝟙 _ := by
    ext
    simp
  let eB : B ≅ B ⊞ (0 : C) := ⟨biprod.inl, biprod.fst, biprod.inl_fst, hfB⟩
  let eY : Y ⊞ (0 : C) ≅ Y := ⟨biprod.fst, biprod.inl, hfY, biprod.inl_fst⟩
  have hvt : v = biprod.inl ≫ t ≫ biprod.fst := by
    rw [← sub_eq_zero]
    refine hepi _ fun X τ w hτ => ?_
    have h₁ := htr X τ w hτ =≫ (biprod.fst : Y ⊞ (0 : C) ⟶ Y)
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id] at h₁
    rw [Preadditive.comp_sub, hv X τ w hτ, h₁, sub_self]
  have ha : (u - s B) ≫ eB.hom = eB.hom ≫ (biprod.map u (𝟙 (0 : C)) - s (B ⊞ (0 : C))) := by
    change (u - s B) ≫ biprod.inl = biprod.inl ≫ (biprod.map u (𝟙 (0 : C)) - s (B ⊞ (0 : C)))
    rw [Preadditive.sub_comp, Preadditive.comp_sub, biprod.inl_map, hs]
  have hb : (t - s (Y ⊞ (0 : C))) ≫ eY.hom = eY.hom ≫ (v - s Y) := by
    change (t - s (Y ⊞ (0 : C))) ≫ biprod.fst = biprod.fst ≫ (v - s Y)
    rw [Preadditive.sub_comp, Preadditive.comp_sub, hs, hvt, reassoc_of% hfY]
  have hd : (eB.hom ≫ biprod.map d (𝟙 (0 : C))) ≫ eY.hom = d := by
    change (biprod.inl ≫ biprod.map d (𝟙 (0 : C))) ≫ biprod.fst = d
    rw [biprod.inl_map, Category.assoc, biprod.inl_fst, Category.comp_id]
  have key := bigJFixed_path_postcomp (bigJFixed_path_precomp hp eB _ ha) eY _ hb
  rw [hd] at key
  exact key

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The arrow tracked by a chain without triangles is jointly epimorphic
when the marked arrow is an epimorphism. -/
theorem bigJFixed_point_seed_epi {G B Y : C} (tB : G ⟶ B) [Epi tB] (l : G ⟶ G) (i : B ≅ Y)
    {Z : C} (f : Y ⟶ Z)
    (hf : ∀ (X : C) (τ : X ⟶ Y) (w : X ⟶ X),
      (∃ c : G ⟶ X, IsIso c ∧ tB ≫ i.hom = c ≫ τ ∧ l ≫ c = c ≫ w) → τ ≫ f = 0) : f = 0 := by
  have h := hf G (tB ≫ i.hom) l ⟨𝟙 G, inferInstance, (Category.id_comp _).symm,
    (Category.comp_id _).trans (Category.id_comp _).symm⟩
  rw [Category.assoc] at h
  have h₂ : i.hom ≫ f = 0 := by
    rw [← cancel_epi tB, h, comp_zero]
  rw [← cancel_epi i.hom, h₂, comp_zero]

/-- The arrows tracked after one cut are jointly epimorphic when those
tracked before it are, and the new summand receives a tracked epimorphism. -/
theorem bigJFixed_point_step_epi {Y₁ B₂ D R : C}
    {𝒯 : ∀ X : C, (X ⟶ Y₁) → (X ⟶ X) → Prop}
    (hepi : ∀ (Z : C) (f : Y₁ ⟶ Z),
      (∀ (X : C) (τ : X ⟶ Y₁) (w : X ⟶ X), 𝒯 X τ w → τ ≫ f = 0) → f = 0)
    {B₁ : C} (j : B₁ ⊞ B₂ ≅ D) (tD : R ⟶ D) (lR : R ⟶ R)
    {X₂ : C} (τ₂ : X₂ ⟶ B₂) [Epi τ₂] (c₂ : X₂ ⟶ R) (l₂ : X₂ ⟶ X₂)
    (h₂ : τ₂ ≫ biprod.inr ≫ j.hom = c₂ ≫ tD) (hl₂ : l₂ ≫ c₂ = c₂ ≫ lR)
    {Z : C} (f : Y₁ ⊞ B₂ ⟶ Z)
    (hf : ∀ (X : C) (τ : X ⟶ Y₁ ⊞ B₂) (w : X ⟶ X),
      ((∃ τ₁ : X ⟶ Y₁, 𝒯 X τ₁ w ∧ τ = τ₁ ≫ biprod.inl) ∨
        ∃ (τ₂ : X ⟶ B₂) (c₂ : X ⟶ R), τ = τ₂ ≫ biprod.inr ∧
          τ₂ ≫ biprod.inr ≫ j.hom = c₂ ≫ tD ∧ w ≫ c₂ = c₂ ≫ lR) → τ ≫ f = 0) : f = 0 := by
  have h₁ : biprod.inl ≫ f = 0 := hepi Z _ fun X τ w hτ => by
    have := hf X (τ ≫ biprod.inl) w (Or.inl ⟨τ, hτ, rfl⟩)
    rwa [Category.assoc] at this
  have h₃ : biprod.inr ≫ f = 0 := by
    have := hf X₂ (τ₂ ≫ biprod.inr) l₂ (Or.inr ⟨τ₂, c₂, rfl, h₂, hl₂⟩)
    rw [Category.assoc] at this
    rw [← cancel_epi τ₂, this, comp_zero]
  ext
  · rw [h₁, comp_zero]
  · rw [h₃, comp_zero]

end HodgeAtoms.Stack
