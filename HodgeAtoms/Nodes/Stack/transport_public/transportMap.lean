module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.CatCospanTransform
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

@[expose] public noncomputable section

open CategoryTheory
open CategoryTheory.Limits CategoricalPullback

namespace HodgeAtoms.Stack

universe u

/-- The change of the base of a cospan `P : X ⟶ B ⟵ Y : Q` along `K : B ⟶ B'`, keeping both
source categories: a cospan transformation with identity left and right components and base `K`,
whose square isomorphisms are `ρ` and `σ` (composed with the symmetries of the left unitors). -/
@[blueprint "HodgeAtoms.Stack.transportCospan"]
def transportCospan {X Y B B' : Type*} [Category X] [Category Y] [Category B] [Category B']
    {P : X ⥤ B} {Q : Y ⥤ B} {K : B ⥤ B'} {P' : X ⥤ B'} {Q' : Y ⥤ B'}
    (ρ : P ⋙ K ≅ P') (σ : Q ⋙ K ≅ Q') : CatCospanTransform P Q P' Q' where
  left := 𝟭 X
  right := 𝟭 Y
  base := K
  squareLeft := ⟨ρ ≪≫ (Functor.leftUnitor P').symm⟩
  squareRight := ⟨σ ≪≫ (Functor.leftUnitor Q').symm⟩


/-- The functor from the categorical pullback `P ⊡ Q` to `P' ⊡ Q'` induced by the change of base
`transportCospan ρ σ`: it sends `(x, y, e)` to `(x, y, ρ⁻¹ ≫ K(e) ≫ σ)`. -/
@[blueprint "HodgeAtoms.Stack.transportMap"]
abbrev transportMap {X Y B B' : Type*} [Category X] [Category Y] [Category B] [Category B']
    {P : X ⥤ B} {Q : Y ⥤ B} {K : B ⥤ B'} {P' : X ⥤ B'} {Q' : Y ⥤ B'}
    (ρ : P ⋙ K ≅ P') (σ : Q ⋙ K ≅ Q') : CategoricalPullback P Q ⥤ CategoricalPullback P' Q' :=
  (CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
    (((CatCommSqOver.transform _).obj (transportCospan ρ σ)).obj
      ((toCatCommSqOver _ _ _).obj (𝟭 _)))


/-- The comparison isomorphism of `transportMap ρ σ` at an object: it is the conjugate of the
original comparison isomorphism by `ρ⁻¹` and `σ`. -/
@[blueprint "HodgeAtoms.Stack.transportMap_obj_iso_hom"]
lemma transportMap_obj_iso_hom {X Y B B' : Type*} [Category X] [Category Y] [Category B]
    [Category B'] {P : X ⥤ B} {Q : Y ⥤ B} {K : B ⥤ B'} {P' : X ⥤ B'} {Q' : Y ⥤ B'}
    (ρ : P ⋙ K ≅ P') (σ : Q ⋙ K ≅ Q') (x : CategoricalPullback P Q) :
    ((transportMap ρ σ).obj x).iso.hom =
      ρ.inv.app x.fst ≫ K.map x.iso.hom ≫ σ.hom.app x.snd := by
  simp [transportMap, transportCospan]
  change (𝟙 _ ≫ ρ.inv.app x.fst) ≫ K.map x.iso.hom ≫ (σ.hom.app x.snd ≫ 𝟙 _) = _
  simp

/-- If the change of base `K` is fully faithful, the induced functor between the categorical
pullbacks is an equivalence of categories. -/
@[blueprint "HodgeAtoms.Stack.transportMap_isEquivalence"]
lemma transportMap_isEquivalence {X Y B B' : Type*} [Category X] [Category Y] [Category B]
    [Category B'] {P : X ⥤ B} {Q : Y ⥤ B} {K : B ⥤ B'} {P' : X ⥤ B'} {Q' : Y ⥤ B'}
    (ρ : P ⋙ K ≅ P') (σ : Q ⋙ K ≅ Q') (hK : K.FullyFaithful) :
    (transportMap ρ σ).IsEquivalence := by
  have hFullyFaithful : (transportMap ρ σ).FullyFaithful := by
    refine ⟨?_, ?_, ?_⟩
    · intro x y ψ
      let p : x.fst ⟶ y.fst := ψ.fst
      let q : x.snd ⟶ y.snd := ψ.snd
      refine ⟨p, q, ?_⟩
      apply hK.map_injective
      have w := ψ.w
      change P'.map p ≫ ((transportMap ρ σ).obj y).iso.hom =
        ((transportMap ρ σ).obj x).iso.hom ≫ Q'.map q at w
      rw [transportMap_obj_iso_hom, transportMap_obj_iso_hom] at w
      have h₁ : P'.map p ≫ ρ.inv.app y.fst = ρ.inv.app x.fst ≫ K.map (P.map p) :=
        ρ.inv.naturality p
      have h₂ : K.map (Q.map q) ≫ σ.hom.app y.snd = σ.hom.app x.snd ≫ Q'.map q :=
        σ.hom.naturality q
      have comm : P'.map p ≫ ρ.inv.app y.fst ≫ K.map y.iso.hom ≫ σ.hom.app y.snd =
          (ρ.inv.app x.fst ≫ K.map x.iso.hom ≫ σ.hom.app x.snd) ≫ Q'.map q := w
      simp only [Category.assoc] at comm
      rw [reassoc_of% h₁, ← h₂] at comm
      rw [K.map_comp, K.map_comp]
      apply (cancel_epi (ρ.inv.app x.fst)).1
      apply (cancel_mono (σ.hom.app y.snd)).1
      simpa only [Category.assoc] using comm
    all_goals
      intro x y ψ
      apply CategoricalPullback.hom_ext <;> rfl
  have := hFullyFaithful.full
  have := hFullyFaithful.faithful
  have hEssSurj : (transportMap ρ σ).EssSurj := by
    constructor
    intro z
    let x : CategoricalPullback P Q :=
      ⟨z.fst, z.snd, hK.preimageIso (ρ.app z.fst ≪≫ z.iso ≪≫ σ.symm.app z.snd)⟩
    refine ⟨x, ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩⟩
    change P'.map (𝟙 z.fst) ≫ z.iso.hom =
      ((transportMap ρ σ).obj x).iso.hom ≫ Q'.map (𝟙 z.snd)
    erw [P'.map_id, Q'.map_id, Category.id_comp, Category.comp_id, transportMap_obj_iso_hom]
    simp [x, Functor.FullyFaithful.preimageIso]
  exact {}


end HodgeAtoms.Stack
