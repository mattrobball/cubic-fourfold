module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CategoricalPullbackSquareDiagonal
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.fibres
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps

/-! # Base change of a morphism of pseudofunctors, multiplied by a scheme

For a map `π : E ⟶ G`, the products of `π` with two schemes `S₁` and `S₂` are related by a
2-Cartesian square for every map `S₂ ⟶ S₁`. -/

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Stacks.CategoryTheory.Limits.CategoricalPullback (squareComparison)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

local notation "h[" S "]" => StackInGroupoids.toSchPseudofunctor (schemeStack S)
local notation "fib[" f "," b "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f b)
local notation "cell[" e "," b "]" => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e b)

/-- In a square of stacks which is 2-Cartesian over every scheme, the first projection is
representable with any property of the opposite side. -/
theorem isRepresentableWith_of_squareComparison {W W' X C : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom W' W) (s : StackInGroupoids.Hom W' X)
    (h : StackInGroupoids.Hom W C) (a : StackInGroupoids.Hom X C)
    (σ : (f ≫ h : W'.toSchPseudofunctor ⟶ C.toSchPseudofunctor) ≅ s ≫ a)
    (hσ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (squareComparison fib[f,T] fib[s,T] fib[h,T] fib[a,T] cell[σ,T]).IsEquivalence)
    {P : BaseHomProperty.{0}} (ha : IsRepresentableWith P a) : IsRepresentableWith P f :=
  isRepresentableWith_fst_of_isTwoCartesian (snd := s) (h := h) (aSt := a)
    ⟨{ isGroupoidValued_source := W.isGroupoid
       isGroupoidValued_target := C.isGroupoid
       isGroupoidValued_base := X.isGroupoid
       apex := W'.toSchPseudofunctor
       fst := f
       snd := s
       comm := σ
       isEquivalence := fun b => hσ ⟨b⟩ }, rfl, HEq.rfl, HEq.rfl⟩ ha

/-- Let `B₁`, `B₂` be the products of `G`, and `C₁`, `C₂` the products of `E`, with the schemes
`S₁` and `S₂`, and let `q₁`, `q₂` be the maps given by `π : E ⟶ G`. A map from `S₂` to `S₁` gives
maps `i : B₂ ⟶ B₁` and `k : C₂ ⟶ C₁`, and `C₂` is the 2-fibre product of `C₁` and `B₂` over
`B₁`. After composition with the map to `G` the square is the given one. -/
theorem exists_product_over_scheme_square {G E B₁ B₂ C₁ C₂ : SchPseudofunctor.{0}}
    {S₁ S₂ : Scheme.{0}} (π : E ⟶ G) (g : h[S₂] ⟶ h[S₁])
    (b₁ : B₁ ⟶ G) (s₁ : B₁ ⟶ h[S₁]) (b₂ : B₂ ⟶ G) (s₂ : B₂ ⟶ h[S₂])
    (hB₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₁,T].prod' fib[s₁,T]).IsEquivalence)
    (hB₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[b₂,T].prod' fib[s₂,T]).IsEquivalence)
    (c₁ : C₁ ⟶ E) (t₁ : C₁ ⟶ h[S₁]) (c₂ : C₂ ⟶ E) (t₂ : C₂ ⟶ h[S₂])
    (hC₁ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₁,T].prod' fib[t₁,T]).IsEquivalence)
    (hC₂ : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ, (fib[c₂,T].prod' fib[t₂,T]).IsEquivalence)
    (q₁ : C₁ ⟶ B₁) (q₂ : C₂ ⟶ B₂)
    (e₁ : q₁ ≫ b₁ ≅ c₁ ≫ π) (f₁ : Nonempty (q₁ ≫ s₁ ≅ t₁))
    (e₂ : q₂ ≫ b₂ ≅ c₂ ≫ π) (f₂ : Nonempty (q₂ ≫ s₂ ≅ t₂)) :
    ∃ (i : B₂ ⟶ B₁) (k : C₂ ⟶ C₁) (d : k ≫ q₁ ≅ q₂ ≫ i) (ib : i ≫ b₁ ≅ b₂) (kc : k ≫ c₁ ≅ c₂),
      Nonempty (i ≫ s₁ ≅ s₂ ≫ g) ∧ Nonempty (k ≫ t₁ ≅ t₂ ≫ g) ∧
      (∀ (T : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : C₂.obj T),
        (fib[b₁,T].map ((d.hom.as.app T).toNatTrans.app x) ≫
            (ib.hom.as.app T).toNatTrans.app (fib[q₂,T].obj x)) ≫
            (e₂.hom.as.app T).toNatTrans.app x =
          (e₁.hom.as.app T).toNatTrans.app (fib[k,T].obj x) ≫
            fib[π,T].map ((kc.hom.as.app T).toNatTrans.app x)) ∧
      ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
        (squareComparison fib[k,T] fib[q₂,T] fib[q₁,T] fib[i,T] cell[d,T]).IsEquivalence := by
  obtain ⟨f₁⟩ := f₁
  obtain ⟨f₂⟩ := f₂
  obtain ⟨i, ⟨ib⟩, ⟨is⟩⟩ := exists_hom_of_product_over_scheme b₁ s₁ hB₁ b₂ (s₂ ≫ g)
  obtain ⟨k, ⟨kc⟩, ⟨kt⟩⟩ := exists_hom_of_product_over_scheme c₁ t₁ hC₁ c₂ (t₂ ≫ g)
  let ρ : k ≫ q₁ ≫ s₁ ≅ (q₂ ≫ s₂) ≫ g :=
    whiskerLeftIso k f₁ ≪≫ kt ≪≫ whiskerRightIso f₂.symm g
  have hC₁' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[c₁,T].prod' fib[q₁ ≫ s₁,T]).IsEquivalence := fun T =>
    prod'_isEquivalence_of_iso fib[c₁,T] cell[f₁.symm,T] (hC₁ T)
  have hC₂' : ∀ T : LocallyDiscrete Scheme.{0}ᵒᵖ,
      (fib[c₂,T].prod' fib[q₂ ≫ s₂,T]).IsEquivalence := fun T =>
    prod'_isEquivalence_of_iso fib[c₂,T] cell[f₂.symm,T] (hC₂ T)
  let w : k ≫ q₁ ≫ b₁ ≅ q₂ ≫ b₂ :=
    whiskerLeftIso k e₁ ≪≫ (α_ k c₁ π).symm ≪≫ whiskerRightIso kc π ≪≫ e₂.symm
  obtain ⟨d, hdw, hd⟩ := exists_cartesian_of_product_over_scheme b₁ s₁ b₂ s₂ hB₁ hB₂ g i ib is
    q₁ q₂ k w ρ
    (product_over_scheme_baseChange c₁ (q₁ ≫ s₁) c₂ (q₂ ≫ s₂) hC₁' hC₂' g k ⟨kc⟩ ρ)
  refine ⟨i, k, d, ib, kc, ⟨is⟩, ⟨kt⟩, fun T x => ?_, hd⟩
  have he : (e₂.inv.as.app T).toNatTrans.app x ≫ (e₂.hom.as.app T).toNatTrans.app x = 𝟙 _ :=
    congrArg (fun t => (t.as.app T).toNatTrans.app x) e₂.inv_hom_id
  refine (congrArg (· ≫ (e₂.hom.as.app T).toNatTrans.app x) (hdw T x)).trans ?_
  change ((e₁.hom.as.app T).toNatTrans.app (fib[k,T].obj x) ≫ 𝟙 _ ≫
    fib[π,T].map ((kc.hom.as.app T).toNatTrans.app x) ≫ (e₂.inv.as.app T).toNatTrans.app x) ≫ _ = _
  simp only [Category.id_comp, Category.assoc]
  exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) he).trans (Category.comp_id _))

end HodgeAtoms.Stack
