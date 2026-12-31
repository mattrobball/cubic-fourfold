module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.domain_chain_ops
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
namespace HodgeAtoms.Stack
variable {C : Type*} [Category* C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- The tracked arrows of a comb: exactly one arrow with its loop for each
index. -/
inductive BigJFixedCombTracked {ι : Type*} {Y : C} {Gi : ι → C} (τ : ∀ i, Gi i ⟶ Y)
    (li : ∀ i, Gi i ⟶ Gi i) : ∀ X : C, (X ⟶ Y) → (X ⟶ X) → Prop
  | mk (i : ι) : BigJFixedCombTracked τ li (Gi i) (τ i) (li i)

/-- A biproduct over one more index is the biproduct over the earlier
indices plus the last summand. -/
theorem bigJFixed_biproduct_snoc {n : ℕ} (P : Fin (n + 2) → C) :
    ∃ Ξ : (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1)) ≅ ⨁ P,
      (∀ i : Fin (n + 1), biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫
        biprod.inl ≫ Ξ.hom = biproduct.ι P i.castSucc) ∧
      biprod.inr ≫ Ξ.hom = biproduct.ι P (Fin.last (n + 1)) ∧
      (∀ i : Fin (n + 1), biproduct.ι P i.castSucc ≫ Ξ.inv =
        biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫ biprod.inl) ∧
      biproduct.ι P (Fin.last (n + 1)) ≫ Ξ.inv = biprod.inr := by
  obtain ⟨hom, hhom⟩ : ∃ hom : (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1)) ⟶
      ⨁ P, hom = biprod.desc (biproduct.desc fun i : Fin (n + 1) => biproduct.ι P i.castSucc)
        (biproduct.ι P (Fin.last (n + 1))) := ⟨_, rfl⟩
  obtain ⟨inv, hinv⟩ : ∃ inv : ⨁ P ⟶
      (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1)),
      inv = biproduct.desc (fun j => Fin.lastCases
        (motive := fun j => P j ⟶ (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1)))
        biprod.inr (fun i => biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫ biprod.inl)
        j) := ⟨_, rfl⟩
  have i₁ : ∀ i : Fin (n + 1), biproduct.ι P i.castSucc ≫ inv =
      biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫ biprod.inl := fun i => by
    rw [hinv, biproduct.ι_desc, Fin.lastCases_castSucc]
  have i₂ : biproduct.ι P (Fin.last (n + 1)) ≫ inv = biprod.inr := by
    rw [hinv, biproduct.ι_desc, Fin.lastCases_last]
  have h₁ : ∀ i : Fin (n + 1), biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫
      biprod.inl ≫ hom = biproduct.ι P i.castSucc := fun i => by
    rw [hhom, biprod.inl_desc, biproduct.ι_desc]
  have h₂ : biprod.inr ≫ hom = biproduct.ι P (Fin.last (n + 1)) := by
    rw [hhom, biprod.inr_desc]
  refine ⟨⟨hom, inv, ?_, ?_⟩, h₁, h₂, i₁, i₂⟩
  · apply biprod.hom_ext'
    · apply biproduct.hom_ext'
      intro i
      rw [Category.comp_id, reassoc_of% (h₁ i), i₁]
    · rw [Category.comp_id, reassoc_of% h₂, i₂]
  · apply biproduct.hom_ext'
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · rw [Category.comp_id, reassoc_of% i₂, h₂]
    · rw [Category.comp_id, reassoc_of% (i₁ i), h₁]

/-- A comb with no cut: an isomorphism onto the single summand that
respects the marked arrows. -/
theorem bigJFixed_domainComb_seed (good : C → Prop) (s : ∀ X : C, X ⟶ X)
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {G B : C} (tB : G ⟶ B) (l : G ⟶ G) (P Gi : Fin 1 → C) (τ : ∀ i, Gi i ⟶ P i)
    (li : ∀ i, Gi i ⟶ Gi i) (i : B ≅ P 0) (c : G ≅ Gi 0)
    (h : tB ≫ i.hom = c.hom ≫ τ 0) (hl : l ≫ c.hom = c.hom ≫ li 0) :
    BigJFixedDomainChain good s tB l [] (i.hom ≫ biproduct.ι P 0)
      (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι P k) li) := by
  have hπ : biproduct.π P 0 ≫ biproduct.ι P 0 = 𝟙 _ := by
    apply biproduct.hom_ext'
    intro j
    obtain rfl : j = 0 := Subsingleton.elim _ _
    rw [biproduct.ι_π_self_assoc, Category.comp_id]
  refine bigJFixed_domainChain_mono
    (bigJFixed_domainChain_seed good s hs tB l
      (i ≪≫ ⟨biproduct.ι P 0, biproduct.π P 0, biproduct.ι_π_self P 0, hπ⟩)) ?_
  rintro X t l' ⟨k⟩
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine ⟨c.hom, inferInstance, ?_, hl⟩
  change tB ≫ i.hom ≫ biproduct.ι P 0 = c.hom ≫ τ 0 ≫ biproduct.ι P 0
  rw [reassoc_of% h]

/-- Add the last summand to a comb. A chain whose end is the biproduct of
the earlier summands plus the last one, and which tracks the arrows of all
indices, is a chain to the biproduct over all indices tracking exactly
these arrows. -/
theorem bigJFixed_domainComb_snoc {good : C → Prop} {s : ∀ X : C, X ⟶ X}
    (hs : ∀ {X Y : C} (f : X ⟶ Y), s X ≫ f = f ≫ s Y)
    {n : ℕ} (P Gi : Fin (n + 2) → C) (τ : ∀ i, Gi i ⟶ P i) (li : ∀ i, Gi i ⟶ Gi i)
    {G B : C} {tB : G ⟶ B} {l : G ⟶ G} {L : List C}
    {d : B ⟶ (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1))}
    {𝒯 : ∀ X : C, (X ⟶ (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1))) →
      (X ⟶ X) → Prop}
    (h : BigJFixedDomainChain good s tB l L d 𝒯)
    (hT₁ : ∀ i : Fin (n + 1), 𝒯 (Gi i.castSucc)
      ((τ i.castSucc ≫ biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i) ≫ biprod.inl)
      (li i.castSucc))
    (hT₂ : 𝒯 (Gi (Fin.last (n + 1))) (τ (Fin.last (n + 1)) ≫ biprod.inr)
      (li (Fin.last (n + 1)))) :
    ∃ Ξ : (⨁ fun i : Fin (n + 1) => P i.castSucc) ⊞ P (Fin.last (n + 1)) ≅ ⨁ P,
      (∀ i : Fin (n + 1), biproduct.ι (fun i : Fin (n + 1) => P i.castSucc) i ≫
        biprod.inl ≫ Ξ.hom = biproduct.ι P i.castSucc) ∧
      biprod.inr ≫ Ξ.hom = biproduct.ι P (Fin.last (n + 1)) ∧
      BigJFixedDomainChain good s tB l L (d ≫ Ξ.hom)
        (BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι P k) li) := by
  obtain ⟨Ξ, h₁, h₂, i₁, i₂⟩ := bigJFixed_biproduct_snoc P
  refine ⟨Ξ, h₁, h₂, bigJFixed_domainChain_mono (bigJFixed_domainChain_postcomp hs h Ξ) ?_⟩
  rintro X t l' ⟨k⟩
  refine Fin.lastCases ?_ (fun i => ?_) k
  · rw [Category.assoc, i₂]
    exact hT₂
  · rw [Category.assoc, i₁, ← Category.assoc]
    exact hT₁ i

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The tracked arrows of a comb are jointly epimorphic when each arrow
into its summand is an epimorphism. -/
theorem bigJFixed_domainComb_epi [HasFiniteBiproducts C] {n : ℕ} (P Gi : Fin n → C) (τ : ∀ i, Gi i ⟶ P i)
    [∀ i, Epi (τ i)] (li : ∀ i, Gi i ⟶ Gi i) {Z : C} (f : ⨁ P ⟶ Z)
    (hf : ∀ (X : C) (t : X ⟶ ⨁ P) (w : X ⟶ X),
      BigJFixedCombTracked (fun k => τ k ≫ biproduct.ι P k) li X t w → t ≫ f = 0) : f = 0 := by
  apply biproduct.hom_ext'
  intro i
  have h := hf _ _ _ (BigJFixedCombTracked.mk (τ := fun k => τ k ≫ biproduct.ι P k) (li := li) i)
  rw [Category.assoc] at h
  rw [comp_zero, ← cancel_epi (τ i), h, comp_zero]

end HodgeAtoms.Stack
