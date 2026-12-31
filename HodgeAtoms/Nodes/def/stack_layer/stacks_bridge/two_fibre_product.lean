module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change_public.twoFibreProductFst
public import StacksFrontier.CategoryTheory.TwoFibreProduct.CatFiberedInGroupoids
import StacksFrontier.CategoryTheory.TwoFibreProduct.IsTwoFibreProductOfEquivalence
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.two_fibre_product_comparison

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

/-- The filler of a square read through a comparison 1-morphism `k` into a 2-commutative square
`P`, with comparison 2-isomorphisms `α : a ≅ k ≫ P.fst` and `β : b ≅ k ≫ P.snd`. -/
private def fillerOfComparison {𝔅 : Type*} [Bicategory 𝔅] {x y z : 𝔅} {f : x ⟶ z} {g : y ⟶ z}
    (P : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) {w : 𝔅} {a : w ⟶ x} {b : w ⟶ y} (k : w ⟶ P.pt)
    (α : a ≅ k ≫ P.fst) (β : b ≅ k ≫ P.snd) : a ≫ f ≅ b ≫ g :=
  Bicategory.whiskerRightIso α f ≪≫ Bicategory.associator k P.fst f ≪≫
    Bicategory.whiskerLeftIso k P.iso ≪≫ (Bicategory.associator k P.snd g).symm ≪≫
    Bicategory.whiskerRightIso β.symm g

/-- The pre-morphism of squares carried by a comparison 1-morphism, for the filler
`fillerOfComparison`. -/
private def preHomOfComparison {𝔅 : Type*} [Bicategory 𝔅] {x y z : 𝔅} {f : x ⟶ z}
    {g : y ⟶ z} (P : Stacks.CategoryTheory.Bicategory.TwoCommSq f g) {w : 𝔅} {a : w ⟶ x} {b : w ⟶ y} (k : w ⟶ P.pt)
    (α : a ≅ k ≫ P.fst) (β : b ≅ k ≫ P.snd) :
    Stacks.CategoryTheory.Bicategory.TwoCommSq.PreHom (⟨w, a, b, fillerOfComparison P k α β⟩ :
      Stacks.CategoryTheory.Bicategory.TwoCommSq f g) P where
  hom := k
  isoFst := α
  isoSnd := β
  compat := by
    simp [fillerOfComparison]

/-- **The bridge preserves 2-fibre products.** For morphisms `f : 𝒳 ⟶ 𝒵`, `g : 𝒴 ⟶ 𝒵` of
stacks over `S`, the square formed by the images under `toCatFiberedInGroupoidsMap` of the two
projections of the project 2-fibre product `𝒳 ×_𝒵 𝒴` and of `f`, `g` admits a filling 2-cell
making it a 2-fibre product in the 2-category of categories fibred in groupoids over
`BigFppfOver B S hS`. -/
@[blueprint "def.stack_layer.stacks_bridge.two_fibre_product"]
theorem exists_isTwoFibreProduct_toCatFiberedInGroupoids
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {𝒳 𝒴 𝒵 : StackOver S} (f : StackOver.Hom 𝒳 𝒵) (g : StackOver.Hom 𝒴 𝒵) :
    ∃ e : toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductFst f g) ≫
          toCatFiberedInGroupoidsMap B S hS f ≅
        toCatFiberedInGroupoidsMap B S hS (StackOver.twoFibreProductSnd f g) ≫
          toCatFiberedInGroupoidsMap B S hS g,
      Nonempty (Stacks.CategoryTheory.Bicategory.IsTwoFibreProduct
        (⟨_, _, _, e⟩ : Stacks.CategoryTheory.Bicategory.TwoCommSq (toCatFiberedInGroupoidsMap B S hS f)
          (toCatFiberedInGroupoidsMap B S hS g))) := by
  obtain ⟨k, ⟨α⟩, ⟨β⟩, hk⟩ := exists_twoFibreProductComparison B S hS f g
  let P := Stacks.CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare.{u, u, u + 1, u + 1}
    (toCatFiberedInGroupoidsMap B S hS f) (toCatFiberedInGroupoidsMap B S hS g)
  exact ⟨fillerOfComparison P k α β, ⟨Stacks.CategoryTheory.Bicategory.isTwoFibreProduct_of_isEquivalence_to
    (Stacks.CategoryTheory.CatFiberedInGroupoids.isTwoFibreProduct_twoFibreProductSquare.{u, u, u + 1, u + 1} _ _)
    (preHomOfComparison P k α β) hk⟩⟩

end HodgeAtoms.Stack.StacksBridge
