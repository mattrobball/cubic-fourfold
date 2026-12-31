module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

/-- Universal property of an algebraic associated bundle: if `π : U ⟶ B` is an fppf `G`-torsor
and `(Y, cover)` is an algebraic associated bundle for `(U, X)`, then any `G`-invariant morphism
`g : U ×_S X ⟶ Z` over `B` descends uniquely to a morphism `Y ⟶ Z` over `B`. -/
theorem isAlgebraicAssociatedBundle_existsUnique_hom {S : Scheme.{u}}
    {G U X B : Over S} [GrpObj G] [ModObj G U] {actX : G ⊗ X ⟶ X}
    {π : U ⟶ B} [HodgeAtoms.Stack.IsFppfGTorsor (G := G) π]
    {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (hY : IsAlgebraicAssociatedBundle γ[G, U] actX π Y cover)
    {Z : Over B.left} (g : U ⊗ X ⟶ (Over.map B.hom).obj Z)
    (hgB : g ≫ (Over.homMk Z.hom rfl : (Over.map B.hom).obj Z ⟶ B) = fst U X ≫ π)
    (hgInv : lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actX) ≫ g = snd G (U ⊗ X) ≫ g) :
    ∃! φ : Y ⟶ Z, cover ≫ (Over.map B.hom).map φ = g := by
  obtain ⟨hpb, hInv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hY
  have hpbScheme : IsPullback cover.left (fst U X).left Y.hom π.left :=
    hpb.map (Over.forget S)
  have hFlatπ : Flat π.left := HodgeAtoms.Stack.IsFppfGTorsor.isFlat (G := G) (π := π)
  have hSurjπ : Surjective π.left := HodgeAtoms.Stack.IsFppfGTorsor.isSurjective (G := G) (π := π)
  have hLfpπ : LocallyOfFinitePresentation π.left :=
    HodgeAtoms.Stack.IsFppfGTorsor.locallyOfFinitePresentation (G := G) (π := π)
  have hFlatCover : Flat cover.left :=
    MorphismProperty.of_isPullback (P := @Flat) hpbScheme.flip hFlatπ
  have hSurjCover : Surjective cover.left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpbScheme.flip hSurjπ
  have hLfpCover : LocallyOfFinitePresentation cover.left :=
    MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) hpbScheme.flip hLfpπ
  have hSheaf (T : Scheme.{u}) :
      Presieve.IsSheafFor (yoneda.obj T) (Presieve.singleton cover.left) :=
    (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (J := Scheme.fppfTopology)
      (yoneda.obj T)).isSheafFor_of_mem_precoverage
      (Scheme.Hom.singleton_mem_fppfPrecoverage cover.left)
  have hCompat : ∀ {W : Scheme.{u}} (p₁ p₂ : W ⟶ (U ⊗ X).left),
      p₁ ≫ cover.left = p₂ ≫ cover.left → p₁ ≫ g.left = p₂ ≫ g.left := by
    intro W p₁ p₂ hp
    let W' : Over S := Over.mk (p₁ ≫ (U ⊗ X).hom)
    have hW₂ : p₂ ≫ (U ⊗ X).hom = p₁ ≫ (U ⊗ X).hom := by
      rw [← cover.w, ← Category.assoc, ← hp, Category.assoc]
    let p₁' : W' ⟶ U ⊗ X := Over.homMk p₁ rfl
    let p₂' : W' ⟶ U ⊗ X := Over.homMk p₂ hW₂
    have hp' : p₁' ≫ cover = p₂' ≫ cover := by ext; exact hp
    have hpi : (p₁' ≫ fst U X).left ≫ π.left = (p₂' ≫ fst U X).left ≫ π.left := by
      have h1 : p₁' ≫ fst U X ≫ π = p₂' ≫ fst U X ≫ π := by
        rw [← hpb.w, ← Category.assoc, hp', Category.assoc]
      simpa only [Over.comp_left, Category.assoc] using congrArg CommaMorphism.left h1
    let q : W ⟶ pullback π.left π.left :=
      pullback.lift (p₁' ≫ fst U X).left (p₂' ≫ fst U X).left hpi
    have _ : IsIso (HodgeAtoms.Stack.fppfTorsorMap (G := G) π
        (HodgeAtoms.Stack.IsFppfGTorsor.actOver (G := G) (π := π))) :=
      HodgeAtoms.Stack.IsFppfGTorsor.isTorsorIso (G := G) (π := π)
    let τ := HodgeAtoms.Stack.fppfTorsorMap (G := G) π
      (HodgeAtoms.Stack.IsFppfGTorsor.actOver (G := G) (π := π))
    let t : W ⟶ (G ⊗ U).left := q ≫ inv τ
    have ht_fst : t ≫ γ[G, U].left = (p₁' ≫ fst U X).left := by
      calc t ≫ γ[G, U].left
          = t ≫ (τ ≫ pullback.fst π.left π.left) := by
              dsimp [τ, HodgeAtoms.Stack.fppfTorsorMap]; rw [pullback.lift_fst]
        _ = q ≫ pullback.fst π.left π.left := by
              dsimp [t]; rw [← Category.assoc, Category.assoc q, IsIso.inv_hom_id, Category.comp_id]
        _ = (p₁' ≫ fst U X).left := pullback.lift_fst _ _ _
    have ht_snd : t ≫ (snd G U).left = (p₂' ≫ fst U X).left := by
      calc t ≫ (snd G U).left
          = t ≫ (τ ≫ pullback.snd π.left π.left) := by
              dsimp [τ, HodgeAtoms.Stack.fppfTorsorMap]; rw [pullback.lift_snd]
        _ = q ≫ pullback.snd π.left π.left := by
              dsimp [t]; rw [← Category.assoc, Category.assoc q, IsIso.inv_hom_id, Category.comp_id]
        _ = (p₂' ≫ fst U X).left := pullback.lift_snd _ _ _
    have ht_w : t ≫ (G ⊗ U).hom = W'.hom := by
      calc t ≫ (G ⊗ U).hom
          = t ≫ ((snd G U).left ≫ U.hom) := by rw [(snd G U).w]
        _ = (p₂' ≫ fst U X).left ≫ U.hom := by rw [← Category.assoc, ht_snd]
        _ = p₂'.left ≫ ((fst U X).left ≫ U.hom) := by rw [Over.comp_left, Category.assoc]
        _ = p₂'.left ≫ (U ⊗ X).hom := by rw [(fst U X).w]
        _ = W'.hom := p₂'.w
    let t' : W' ⟶ G ⊗ U := Over.homMk t ht_w
    let gW : W' ⟶ G := t' ≫ fst G U
    have ht'_eq : lift gW (p₂' ≫ fst U X) = t' := by
      apply hom_ext
      · simp [gW]
      · simp only [lift_snd]
        ext
        exact ht_snd.symm
    have hact_eq : lift gW (p₂' ≫ fst U X) ≫ γ[G, U] = p₁' ≫ fst U X := by
      rw [ht'_eq]
      ext
      exact ht_fst
    let p₁'' : W' ⟶ U ⊗ X :=
      lift gW p₂' ≫ lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actX)
    have hp₁''_eq : p₁'' = p₁' := by
      apply hpb.hom_ext
      · calc p₁'' ≫ cover
            = lift gW p₂' ≫ (lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actX) ≫ cover) := by
                dsimp [p₁'']; rw [Category.assoc]
          _ = lift gW p₂' ≫ (snd G (U ⊗ X) ≫ cover) := by rw [hInv]
          _ = p₂' ≫ cover := by rw [← Category.assoc, lift_snd]
          _ = p₁' ≫ cover := hp'.symm
      · calc p₁'' ≫ fst U X
            = lift gW p₂' ≫ (G ◁ fst U X ≫ γ[G, U]) := by
                dsimp [p₁'']; rw [Category.assoc, lift_fst]
          _ = lift gW (p₂' ≫ fst U X) ≫ γ[G, U] := by
                rw [← Category.assoc, lift_whiskerLeft]
          _ = p₁' ≫ fst U X := hact_eq
    have hg_eq : p₁' ≫ g = p₂' ≫ g := by
      calc p₁' ≫ g
          = p₁'' ≫ g := by rw [hp₁''_eq]
        _ = lift gW p₂' ≫ (lift (G ◁ fst U X ≫ γ[G, U]) (G ◁ snd U X ≫ actX) ≫ g) := by
              dsimp [p₁'']; rw [Category.assoc]
        _ = lift gW p₂' ≫ (snd G (U ⊗ X) ≫ g) := by rw [hgInv]
        _ = p₂' ≫ g := by rw [← Category.assoc, lift_snd]
    exact congrArg CommaMorphism.left hg_eq
  obtain ⟨φScheme, hφScheme, hφScheme_uniq⟩ :=
    (Presieve.isSheafFor_singleton.mp (hSheaf Z.left)) g.left (fun p₁ p₂ hp => hCompat p₁ p₂ hp)
  change cover.left ≫ φScheme = g.left at hφScheme
  have hφ_w : φScheme ≫ Z.hom = Y.hom := by
    have hcompB : cover.left ≫ (φScheme ≫ Z.hom) = cover.left ≫ Y.hom := by
      calc cover.left ≫ (φScheme ≫ Z.hom)
          = (cover.left ≫ φScheme) ≫ Z.hom := (Category.assoc _ _ _).symm
        _ = g.left ≫ Z.hom := by rw [hφScheme]
        _ = (fst U X).left ≫ π.left := by
              simpa only [Over.comp_left, Over.homMk_left] using congrArg CommaMorphism.left hgB
        _ = cover.left ≫ Y.hom := hpbScheme.w.symm
    obtain ⟨b, _, hb_uniq⟩ := (Presieve.isSheafFor_singleton.mp (hSheaf B.left))
      (cover.left ≫ Y.hom) (fun p₁ p₂ hp => by
        change p₁ ≫ (cover.left ≫ Y.hom) = p₂ ≫ (cover.left ≫ Y.hom)
        rw [← Category.assoc, ← Category.assoc, hp])
    exact (hb_uniq (φScheme ≫ Z.hom) hcompB).trans (hb_uniq Y.hom rfl).symm
  refine ⟨Over.homMk φScheme hφ_w, by ext; exact hφScheme, ?_⟩
  intro ψ hψ
  ext
  exact hφScheme_uniq ψ.left (congrArg CommaMorphism.left hψ)

/-- Any two algebraic associated bundles for the same fppf `G`-torsor `π : U ⟶ B` and `G`-action
on `X` are canonically isomorphic over `B`, uniquely intertwining their orbit covers. -/
theorem isAlgebraicAssociatedBundle_existsUnique_iso {S : Scheme.{u}}
    {G U X B : Over S} [GrpObj G] [ModObj G U] {actX : G ⊗ X ⟶ X}
    {π : U ⟶ B} [HodgeAtoms.Stack.IsFppfGTorsor (G := G) π]
    {Y₁ Y₂ : Over B.left}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    (h₁ : IsAlgebraicAssociatedBundle γ[G, U] actX π Y₁ cover₁)
    (h₂ : IsAlgebraicAssociatedBundle γ[G, U] actX π Y₂ cover₂) :
    ∃! φ : Y₁ ≅ Y₂, cover₁ ≫ (Over.map B.hom).map φ.hom = cover₂ := by
  obtain ⟨hpb₁, hInv₁⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h₁
  obtain ⟨hpb₂, hInv₂⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp h₂
  obtain ⟨f, hf, hf_uniq⟩ :=
    isAlgebraicAssociatedBundle_existsUnique_hom h₁ cover₂ hpb₂.w hInv₂
  obtain ⟨g, hg, _⟩ :=
    isAlgebraicAssociatedBundle_existsUnique_hom h₂ cover₁ hpb₁.w hInv₁
  have hfg : f ≫ g = 𝟙 Y₁ := by
    obtain ⟨u, _, hu_uniq⟩ :=
      isAlgebraicAssociatedBundle_existsUnique_hom h₁ cover₁ hpb₁.w hInv₁
    have h1 : cover₁ ≫ (Over.map B.hom).map (f ≫ g) = cover₁ := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hf, hg]
    have h2 : cover₁ ≫ (Over.map B.hom).map (𝟙 Y₁) = cover₁ := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (hu_uniq (f ≫ g) h1).trans (hu_uniq (𝟙 Y₁) h2).symm
  have hgf : g ≫ f = 𝟙 Y₂ := by
    obtain ⟨u, _, hu_uniq⟩ :=
      isAlgebraicAssociatedBundle_existsUnique_hom h₂ cover₂ hpb₂.w hInv₂
    have h1 : cover₂ ≫ (Over.map B.hom).map (g ≫ f) = cover₂ := by
      rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hg, hf]
    have h2 : cover₂ ≫ (Over.map B.hom).map (𝟙 Y₂) = cover₂ := by
      rw [CategoryTheory.Functor.map_id, Category.comp_id]
    exact (hu_uniq (g ≫ f) h1).trans (hu_uniq (𝟙 Y₂) h2).symm
  refine ⟨⟨f, g, hfg, hgf⟩, hf, ?_⟩
  intro ψ hψ
  exact Iso.ext (hf_uniq ψ.hom hψ)

end HodgeAtoms
