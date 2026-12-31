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

/-- Complete an equivariant chain. An operator at the start that
intertwines the marked arrow with its loop induces an operator at the end,
joined to it by the chain of triangles after subtracting the scalar, and
intertwining every tracked arrow with its loop. -/
theorem bigJFixed_domainChain_end {good : C → Prop} {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y) (h0 : good 0)
    {G B Y : C} {tB : G ⟶ B} {l : G ⟶ G} {L : List C} {d : B ⟶ Y}
    {𝒯 : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯)
    (u : B ⟶ B) (hu : tB ≫ u = l ≫ tB) :
    ∃ t : Y ⟶ Y, BigJFixedMovingPath L d (u - s B) (t - s Y) ∧
      ∀ (X : C) (τ : X ⟶ Y) (w : X ⟶ X), 𝒯 X τ w → τ ≫ t = w ≫ τ := by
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
  refine ⟨biprod.inl ≫ t ≫ biprod.fst, ?_, fun X τ w hτ => ?_⟩
  · have ha : (u - s B) ≫ eB.hom = eB.hom ≫ (biprod.map u (𝟙 (0 : C)) - s (B ⊞ (0 : C))) := by
      change (u - s B) ≫ biprod.inl = biprod.inl ≫ (biprod.map u (𝟙 (0 : C)) - s (B ⊞ (0 : C)))
      rw [Preadditive.sub_comp, Preadditive.comp_sub, biprod.inl_map, hs]
    have hb : (t - s (Y ⊞ (0 : C))) ≫ eY.hom =
        eY.hom ≫ (biprod.inl ≫ t ≫ biprod.fst - s Y) := by
      change (t - s (Y ⊞ (0 : C))) ≫ biprod.fst =
        biprod.fst ≫ (biprod.inl ≫ t ≫ biprod.fst - s Y)
      rw [Preadditive.sub_comp, Preadditive.comp_sub, hs, reassoc_of% hfY]
    have hd : (eB.hom ≫ biprod.map d (𝟙 (0 : C))) ≫ eY.hom = d := by
      change (biprod.inl ≫ biprod.map d (𝟙 (0 : C))) ≫ biprod.fst = d
      rw [biprod.inl_map, Category.assoc, biprod.inl_fst, Category.comp_id]
    have key := bigJFixed_path_postcomp (bigJFixed_path_precomp hp eB _ ha) eY _ hb
    rw [hd] at key
    exact key
  · have h₁ := htr X τ w hτ =≫ (biprod.fst : Y ⊞ (0 : C) ⟶ Y)
    simp only [Category.assoc, biprod.inl_fst, Category.comp_id] at h₁
    exact h₁

end HodgeAtoms.Stack
