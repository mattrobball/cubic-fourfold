module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.conormal_images

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.spectral_test

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open MonoidalCategory MonoidalClosed
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
/-- Recover all moving weights by evaluating the action at one point
whose character values have pairwise invertible differences. -/
theorem bigJFixed_spectral_images {D : Scheme.{0}} {J B : Type*} [Fintype J] [Zero B]
    (C : FiniteLocallyFreeSheaf D) (V : J → FiniteLocallyFreeSheaf D)
    (v : ∀ j, (V j).obj ⟶ (FiniteLocallyFreeSheaf.dual C).obj)
    (p : ∀ j, (FiniteLocallyFreeSheaf.dual C).obj ⟶ (V j).obj)
    (hs : ∀ j, v j ≫ p j = 𝟙 _) (ht : ∑ j, p j ≫ v j = 𝟙 _)
    (ho : ∀ j k, j ≠ k → v j ≫ p k = 0)
    {U Q : D.Modules} (i : C.obj ⟶ U) [Mono i] (q : U ⟶ Q)
    (w : i ≫ q = 0) (hex : (ShortComplex.mk i q w).Exact)
    (a : J → B) (ha : Function.Injective a) (hn : ∀ j, a j ≠ 0)
    (P : B → (U ⟶ U)) (hid : ∀ b, P b ≫ P b = P b)
    (horth : ∀ b c, b ≠ c → P b ≫ P c = 0)
    (hdet : ∀ f g : U ⟶ U, (∀ b, f ≫ P b = g ≫ P b) → f = g)
    (s : B → (𝟭 D.Modules ⟶ 𝟭 D.Modules))
    (hd : ∀ b c, b ≠ c → ∀ X, IsIso ((s b).app X - (s c).app X))
    (L : U ⟶ U) (T : C.obj ⟶ C.obj) (hi : i ≫ L = T ≫ i)
    (hl : L ≫ q = q ≫ (s 0).app Q)
    (hr : let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫
        (pre (v j)).app (𝟙_ D.Modules)
      ∀ j, T ≫ r j = r j ≫ (s (a j)).app (FiniteLocallyFreeSheaf.dual (V j)).obj)
    (he : ∀ b, P b ≫ L = P b ≫ (s b).app U) :
    (∀ j, Nonempty (Limits.image (P (a j)) ≅ SheafOfModules.dual (R := D.sheaf) (V j).obj)) ∧
      ∀ b, b ≠ 0 → b ∉ Set.range a → IsZero (Limits.image (P b)) := by
  classical
  let r := fun j => (FiniteLocallyFreeSheaf.evalIso C).hom.hom ≫ (pre (v j)).app (𝟙_ D.Modules)
  let W := fun j => (FiniteLocallyFreeSheaf.dual (V j)).obj
  obtain ⟨m, _, hm, _⟩ := bigJFixed_dual_splitting C V v p hs ht ho
  obtain ⟨hq, hz⟩ := bigJFixed_spectral_support i q w hex W r m hm a P s hd L T hi hr he hl
  let S := insert (0 : B) (Finset.univ.image a)
  have haS (j) : a j ∈ S := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h0 : 0 ∈ S := Finset.mem_insert_self _ _
  have hsum : ∑ b ∈ S, P b = 𝟙 U := by
    apply hdet
    intro b
    rw [Preadditive.sum_comp, Category.id_comp]
    by_cases hb : b ∈ S
    · rw [Finset.sum_eq_single_of_mem b hb (fun c _ h => horth c b h), hid]
    · have z := hz b (fun e => hb (e.symm ▸ h0)) (by rintro ⟨j, rfl⟩; exact hb (haS j))
      simp [z]
  exact bigJFixed_conormal_images C V v p hs ht ho i q w hex a ha hn P hid hq
    (bigJFixed_spectral_test i q w hex W r a P s hd L T hi hr he hq S h0 haS hsum)
end HodgeAtoms
