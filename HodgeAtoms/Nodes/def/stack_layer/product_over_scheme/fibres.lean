module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_square.cartesian
import StacksFrontier.CategoryTheory.TwoFibreProduct.SquareComparisonPaste

/-! # Categories which are the product of a category and a discrete one

A functor `b : X ⥤ G` and a functor `s : X ⥤ S` to a category with at most one arrow between any
two objects present `X` as `G × S` when `b.prod' s` is an equivalence. -/

public section

open CategoryTheory
open Stacks.CategoryTheory.Limits.CategoricalPullback

namespace HodgeAtoms.Stack

/-- If `b.prod' s` is an equivalence and `s'` is isomorphic to `s`, then `b.prod' s'` is an
equivalence. -/
theorem prod'_isEquivalence_of_iso {X G S : Type*} [Category* X] [Category* G] [Category* S]
    (b : X ⥤ G) {s s' : X ⥤ S} (e : s ≅ s') (h : (b.prod' s).IsEquivalence) :
    (b.prod' s').IsEquivalence :=
  Functor.isEquivalence_of_iso (NatIso.ofComponents (F := b.prod' s) (G := b.prod' s')
    (fun x => Iso.prod (Iso.refl (b.obj x)) (e.app x)) (fun {x y} f =>
      CategoryTheory.Prod.hom_ext
        (show b.map f ≫ 𝟙 (b.obj y) = 𝟙 (b.obj x) ≫ b.map f from
          (Category.comp_id _).trans (Category.id_comp _).symm)
        (e.hom.naturality f)))

/-- If `X` is `G × S`, with at most one arrow between two objects of `P`, then `X` is the 2-fibre
product of any functors `G ⥤ P` and `S ⥤ P` which agree on `X`. -/
theorem squareComparison_isEquivalence_of_prod' {X G S P : Type*} [Category* X] [Category* G]
    [Category* S] [Category* P] (b : X ⥤ G) (s : X ⥤ S) (r : G ⥤ P) (t : S ⥤ P)
    (α : b ⋙ r ≅ s ⋙ t) (hP : ∀ x y : P, Subsingleton (x ⟶ y))
    (h : (b.prod' s).IsEquivalence) : (squareComparison b s r t α).IsEquivalence := by
  refine { faithful := ⟨fun {x y f f'} hf => ?_⟩, full := ⟨fun {x y} m => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · exact (b.prod' s).map_injective (CategoryTheory.Prod.hom_ext
      (congrArg (fun k => k.fst) hf) (congrArg (fun k => k.snd) hf))
  · obtain ⟨f, hf⟩ := (b.prod' s).map_surjective (X := x) (Y := y) (m.fst, m.snd)
    exact ⟨f, CategoryTheory.Limits.CategoricalPullback.hom_ext (congrArg Prod.fst hf)
      (congrArg Prod.snd hf)⟩
  · let ε := (b.prod' s).objObjPreimageIso (z.fst, z.snd)
    refine ⟨(b.prod' s).objPreimage (z.fst, z.snd), ⟨CategoryTheory.Limits.CategoricalPullback.mkIso
      ((CategoryTheory.Prod.fst G S).mapIso ε) ((CategoryTheory.Prod.snd G S).mapIso ε)
      ((hP _ _).elim _ _)⟩⟩

/-- If `X₁` is `G × S₁` and `X₂` is `G × S₂`, and `i : X₂ ⥤ X₁` is the map given by
`g : S₂ ⥤ S₁`, then `X₂` is the 2-fibre product of `X₁` and `S₂` over `S₁`. -/
theorem squareComparison_isEquivalence_of_prod'_baseChange {X₁ X₂ G S₁ S₂ : Type*}
    [Category* X₁] [Category* X₂] [Category* G] [Category* S₁] [Category* S₂]
    (b₁ : X₁ ⥤ G) (s₁ : X₁ ⥤ S₁) (b₂ : X₂ ⥤ G) (s₂ : X₂ ⥤ S₂) (i : X₂ ⥤ X₁) (g : S₂ ⥤ S₁)
    (e : i ⋙ b₁ ≅ b₂) (σ : i ⋙ s₁ ≅ s₂ ⋙ g)
    (hS₁ : ∀ x y : S₁, Subsingleton (x ⟶ y)) (hS₂ : ∀ x y : S₂, Subsingleton (x ⟶ y))
    (h₁ : (b₁.prod' s₁).IsEquivalence) (h₂ : (b₂.prod' s₂).IsEquivalence) :
    (squareComparison i s₂ s₁ g σ).IsEquivalence := by
  have inj {x y : X₁} {f f' : x ⟶ y} (hf : b₁.map f = b₁.map f') : f = f' :=
    (b₁.prod' s₁).map_injective (CategoryTheory.Prod.hom_ext hf ((hS₁ _ _).elim _ _))
  have nat {x y : X₂} (f : x ⟶ y) : b₁.map (i.map f) = e.hom.app x ≫ b₂.map f ≫ e.inv.app y := by
    have := e.hom.naturality f
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  refine { faithful := ⟨fun {x y f f'} hf => ?_⟩, full := ⟨fun {x y} m => ?_⟩,
           essSurj := ⟨fun z => ?_⟩ }
  · have h1 : i.map f = i.map f' := congrArg (fun k => k.fst) hf
    have h2 : e.hom.app x ≫ b₂.map f ≫ e.inv.app y = e.hom.app x ≫ b₂.map f' ≫ e.inv.app y := by
      rw [← nat, ← nat, h1]
    exact (b₂.prod' s₂).map_injective (CategoryTheory.Prod.hom_ext
      ((cancel_mono (e.inv.app y)).1 ((cancel_epi (e.hom.app x)).1 h2)) ((hS₂ _ _).elim _ _))
  · obtain ⟨f, hf⟩ := (b₂.prod' s₂).map_surjective (X := x) (Y := y)
      (e.inv.app x ≫ b₁.map m.fst ≫ e.hom.app y, m.snd)
    have hf1 : b₂.map f = e.inv.app x ≫ b₁.map m.fst ≫ e.hom.app y := congrArg Prod.fst hf
    refine ⟨f, CategoryTheory.Limits.CategoricalPullback.hom_ext (inj ?_)
      ((hS₂ _ _).elim _ _)⟩
    refine (nat f).trans ?_
    rw [hf1]
    simp
  · let ε := (b₂.prod' s₂).objObjPreimageIso (b₁.obj z.fst, z.snd)
    let x := (b₂.prod' s₂).objPreimage (b₁.obj z.fst, z.snd)
    let ε₂ : s₂.obj x ≅ z.snd := (CategoryTheory.Prod.snd G S₂).mapIso ε
    let δ : (b₁.prod' s₁).obj (i.obj x) ≅ (b₁.prod' s₁).obj z.fst :=
      Iso.prod (e.app x ≪≫ (CategoryTheory.Prod.fst G S₂).mapIso ε)
        (σ.app x ≪≫ g.mapIso ε₂ ≪≫ z.iso.symm)
    exact ⟨x, ⟨CategoryTheory.Limits.CategoricalPullback.mkIso ((b₁.prod' s₁).preimageIso δ) ε₂
      ((hS₁ _ _).elim _ _)⟩⟩

/-- Let `B₂` be the 2-fibre product of `B₁` and `S₂` over `S₁`, with at most one arrow between two
objects of `S₁`. If `M₂` is the 2-fibre product of `M₁` and `S₂` over `S₁`, compatibly with
`M₁ ⥤ B₁` and `M₂ ⥤ B₂`, then it is the 2-fibre product of `M₁` and `B₂` over `B₁`. -/
theorem squareComparison_isEquivalence_of_baseChange {M₁ M₂ B₁ B₂ S₁ S₂ : Type*}
    [Category* M₁] [Category* M₂] [Category* B₁] [Category* B₂] [Category* S₁] [Category* S₂]
    {p₁ : M₁ ⥤ B₁} {p₂ : M₂ ⥤ B₂} {τ : M₂ ⥤ M₁} {i : B₂ ⥤ B₁} (c : τ ⋙ p₁ ≅ p₂ ⋙ i)
    {s₁ : B₁ ⥤ S₁} {s₂ : B₂ ⥤ S₂} {g : S₂ ⥤ S₁} (σ : i ⋙ s₁ ≅ s₂ ⋙ g)
    (ρ : τ ⋙ p₁ ⋙ s₁ ≅ (p₂ ⋙ s₂) ⋙ g) (hS₁ : ∀ x y : S₁, Subsingleton (x ⟶ y))
    (hB : (squareComparison i s₂ s₁ g σ).IsEquivalence)
    (hM : (squareComparison τ (p₂ ⋙ s₂) (p₁ ⋙ s₁) g ρ).IsEquivalence) :
    (squareComparison τ p₂ p₁ i c).IsEquivalence := by
  have hB' := squareComparison_symm_isEquivalence _ _ _ _ σ hB
  have hM' := squareComparison_symm_isEquivalence _ _ _ _ ρ hM
  have hf : ρ.symm = pasteFiller p₂ τ i p₁ c.symm s₂ g s₁ σ.symm :=
    Iso.ext (NatTrans.ext (funext fun x => (hS₁ _ _).elim _ _))
  rw [hf] at hM'
  exact squareComparison_symm_isEquivalence _ _ _ _ c.symm
    ((isEquivalence_squareComparison_paste_iff p₂ τ i p₁ c.symm s₂ g s₁ σ.symm).1 hM')

end HodgeAtoms.Stack
