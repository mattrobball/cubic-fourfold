module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.morphism_representable
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.api
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.space_restriction
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.ChangeOfBigSites
public import StacksFrontier.AlgebraicGeometry.Spaces.ChangeOfBigSiteAlgebraSheaf
public import StacksFrontier.AlgebraicGeometry.Stacks.RelativeProperty
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.to_big_fppf_cat.exists_functor.api
import StacksFrontier.CategoryTheory.TwoFibreProduct.OverDiagonalFunctoriality
public import StacksFrontier.CategoryTheory.FiberedCategory.DiscreteTwoFibreProduct
import StacksFrontier.CategoryTheory.FiberedCategory.PresheafElementsEquivalence
/-!
# Comparison automorphism aligning two canonical equivalences

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_reflection_space_rep_fibre_pin`:
restrict the larger-site equivalence to the common small site `B` (full functor-level
equality after `toCatFiberedInGroupoidsToObj`, arrows included, from `hy'eq`/`hy0eq`),
compare it there with `E0`, and lift the resulting automorphism of the restriction of `F`
to `σ : F ≅ F` over `q` by `existsUnique_hom_of_spaceRestriction` at `B` (hom and inverse).
Alignment is stated on the components extracted by
`E.inv.functor.obj` at a point of `F`, read after `toCatFiberedInGroupoidsToObj`.
-/
public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

lemma congr_hom_comp_map {C D E : Type*} [Category C] [Category D] [Category E]
    {F : C ⥤ D} {H : D ⥤ E} {K : C ⥤ E} (h : F ⋙ H = K) {X Y : C} (φ : X ⟶ Y)
    {a : K.obj X ⟶ K.obj Y} (ha : K.map φ = a) :
    (F ⋙ H).map φ = eqToHom (Functor.congr_obj h X) ≫ a ≫
      eqToHom (Functor.congr_obj h Y).symm := by
  rw [Functor.congr_hom h φ, ha]

lemma eqToHom_merge2 {C : Type*} [Category C] {a b c d e g : C}
    (h₁ : a = b) (h₂ : b = c) (f : c ⟶ d) (h₃ : d = e) (h₄ : e = g) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom (h₁.trans h₂) ≫ f ≫ eqToHom (h₃.trans h₄) := by
  rw [Category.assoc, Category.assoc, eqToHom_trans, ← Category.assoc, eqToHom_trans]

lemma eqToHom_merge2_congr {C : Type*} [Category C] {a b c d e g : C}
    (h₁ : a = b) (h₂ : b = c) (f : c ⟶ d) (h₃ : d = e) (h₄ : e = g)
    (h₁' : a = c) (h₄' : d = g) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ f ≫ eqToHom h₃) ≫ eqToHom h₄ =
      eqToHom h₁' ≫ f ≫ eqToHom h₄' := by
  rw [eqToHom_merge2 h₁ h₂ f h₃ h₄, proof_irrel (h₁.trans h₂) h₁',
    proof_irrel (h₃.trans h₄) h₄']

lemma eqToHom_comp_congr {C : Type*} [Category C] {a b c d : C}
    (h₁ : a = b) (h₁' : a = b) (h₂ : c = d) (h₂' : c = d) (f : b ⟶ c) :
    eqToHom h₁ ≫ f ≫ eqToHom h₂ = eqToHom h₁' ≫ f ≫ eqToHom h₂' := by
  rw [proof_irrel h₁ h₁', proof_irrel h₂ h₂']

lemma eqToHom_merge_id {C : Type*} [Category C] {a b c d e g : C}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) (h₄ : d = e) (h₅ : e = g) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ 𝟙 c ≫ eqToHom h₃) ≫ eqToHom h₄ ≫ eqToHom h₅ =
      eqToHom (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅)))) := by
  rw [Category.id_comp, eqToHom_trans, eqToHom_trans, eqToHom_trans, eqToHom_trans]

lemma eqToHom_trans_id {C : Type*} [Category C] {a b c : C}
    (h₁ : a = b) (h₂ : b = c) :
    eqToHom (h₁.trans h₂) = eqToHom h₁ ≫ 𝟙 b ≫ eqToHom h₂ := by
  rw [Category.id_comp, eqToHom_trans]

lemma eqToHom_comp_congr5 {C : Type*} [Category C] {a b c d e g : C}
    (h₁ : a = b) (h₁' : a = b) (h₂ : b = c) (h₂' : b = c) (h₃ : c = d) (h₃' : c = d)
    (h₄ : d = e) (h₄' : d = e) (h₅ : e = g) (h₅' : e = g) :
    (eqToHom h₁ ≫ (eqToHom h₂ ≫ 𝟙 c ≫ eqToHom h₃) ≫ eqToHom h₄) ≫ eqToHom h₅ =
      eqToHom h₁' ≫ (eqToHom h₂' ≫ 𝟙 c ≫ eqToHom h₃') ≫ eqToHom h₄' ≫ eqToHom h₅' := by
  rw [proof_irrel h₁ h₁', proof_irrel h₂ h₂', proof_irrel h₃ h₃', proof_irrel h₄ h₄',
    proof_irrel h₅ h₅']
  rw [Category.assoc, Category.assoc]

lemma map_eqToIso_trans_hom {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {X Y Z : C} (h : X = Y) (i : Y ≅ Z) :
    F.map ((eqToIso h ≪≫ i).hom) = eqToHom (congrArg F.obj h) ≫ F.map i.hom := by
  simp only [Iso.trans_hom, Functor.map_comp]
  exact congrArg₂ CategoryTheory.CategoryStruct.comp (eqToHom_map F h) rfl

lemma eqToHom_comp3_merge {C : Type*} [Category C] {a b c d : C}
    (h₁ : a = b) (h₂ : b = c) (h₃ : c = d) :
    eqToHom h₁ ≫ (eqToHom h₂ ≫ eqToHom h₃) = eqToHom (h₁.trans (h₂.trans h₃)) := by
  rw [← Category.assoc, eqToHom_trans, eqToHom_trans]

lemma fiber_eqToHom_comp_heq {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    {hS : B₀.Contains (⊤_ Scheme.{u})}
    {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (h : x = y) (φ : y ⟶ z) :
    HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (eqToHom h ≫ φ))
      (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
  cases h
  rw [eqToHom_refl, Category.id_comp]

lemma fiber_comp_eqToHom_heq {𝒴 : StackOver (⊤_ Scheme.{u})} {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}}
    {hS : B₀.Contains (⊤_ Scheme.{u})}
    {x y z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴} (φ : x ⟶ y) (h : y = z) :
    HEq (Pseudofunctor.CoGrothendieck.Hom.fiber (φ ≫ eqToHom h))
      (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
  cases h
  rw [eqToHom_refl, Category.comp_id]

lemma heq_fiber_eqToHom3_comp_comp_eqToHom3 {𝒴 : StackOver (⊤_ Scheme.{u})}
    {B₀ : Stacks.AlgebraicGeometry.BigFppfSite.{u}} {hS : B₀.Contains (⊤_ Scheme.{u})}
    {x a b c d y e z : StacksBridge.ToBigFppfObj B₀ (⊤_ Scheme.{u}) hS 𝒴}
    (e₁ : x = a) (e₂ : a = b) (e₃ : b = c) (φ : c ⟶ d) (e₄ : d = y) (e₅ : y = e)
    (e₆ : e = z) :
    HEq (Pseudofunctor.CoGrothendieck.Hom.fiber
        (eqToHom e₁ ≫ eqToHom e₂ ≫ eqToHom e₃ ≫ φ ≫ eqToHom e₄ ≫ eqToHom e₅ ≫ eqToHom e₆))
      (Pseudofunctor.CoGrothendieck.Hom.fiber φ) := by
  cases e₁
  cases e₂
  cases e₃
  cases e₄
  cases e₅
  cases e₆
  rw [eqToHom_refl, eqToHom_refl,
    Category.id_comp, Category.id_comp, Category.id_comp,
    Category.comp_id, Category.comp_id, Category.comp_id]

lemma presheafOfCategories_p_map_eqToHom_comp_homMk
    {C : Type*} [Category C] {P : Cᵒᵖ ⥤ Type*} {V W : C} (g : V ⟶ W) (p : P.obj (op W))
    {A : (Stacks.CategoryTheory.presheafOfCategories (P ⋙ typeToCat)).obj}
    (e : A = ⟨V, Discrete.mk (P.map g.op p)⟩) :
    (Stacks.CategoryTheory.presheafOfCategories (P ⋙ typeToCat)).p.map
        (eqToHom e ≫ Stacks.CategoryTheory.PresheafOfCategories.homMk g p) =
      eqToHom (congrArg (Stacks.CategoryTheory.presheafOfCategories (P ⋙ typeToCat)).p.obj e) ≫ g :=
  (Functor.map_comp _ _ _).trans
    (congrArg₂ CategoryTheory.CategoryStruct.comp (eqToHom_map _ _) rfl)

lemma unitHom_fst {C 𝒮 𝒯 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝒮] [Category.{u} 𝒯]
    {p : 𝒮 ⥤ C} {q : 𝒯 ⥤ C} (E : Stacks.StacksRepresentableCFG.EquivalenceOver p q) (Z : 𝒮) :
    ∃ e : p.obj Z = p.obj ((E.hom.functor ⋙ E.inv.functor).obj Z),
      p.map (E.unitIso.hom.app Z) = eqToHom e := by
  refine ⟨Functor.congr_obj (show (𝟭 𝒮 ⋙ p) = ((E.hom.functor ⋙ E.inv.functor) ⋙ p) from by
    rw [Functor.id_comp, Functor.assoc, E.inv.w, E.hom.w]) Z, ?_⟩
  have h := NatTrans.congr_app E.unit_over Z
  simpa using h

lemma unitInv_fst {C 𝒮 𝒯 : Type (u + 1)} [Category.{u} C] [Category.{u} 𝒮] [Category.{u} 𝒯]
    {p : 𝒮 ⥤ C} {q : 𝒯 ⥤ C} (E : Stacks.StacksRepresentableCFG.EquivalenceOver p q) (Z : 𝒮) :
    ∃ e : p.obj Z = p.obj ((E.hom.functor ⋙ E.inv.functor).obj Z),
      p.map (E.unitIso.inv.app Z) = eqToHom e.symm := by
  obtain ⟨e, he⟩ := unitHom_fst E Z
  refine ⟨e, ?_⟩
  have hcomp : eqToHom e ≫ p.map (E.unitIso.inv.app Z) = 𝟙 _ := by
    rw [← he, ← Functor.map_comp]
    have h := NatTrans.congr_app E.unitIso.hom_inv_id Z
    simp only [NatTrans.comp_app, NatTrans.id_app] at h
    rw [h]
    exact p.map_id _
  calc p.map (E.unitIso.inv.app Z) = 𝟙 _ ≫ p.map (E.unitIso.inv.app Z) :=
        (Category.id_comp _).symm
    _ = (eqToHom e.symm ≫ eqToHom e) ≫ p.map (E.unitIso.inv.app Z) := by
        rw [eqToHom_trans, proof_irrel (e.symm.trans e) rfl, eqToHom_refl]
    _ = eqToHom e.symm ≫ (eqToHom e ≫ p.map (E.unitIso.inv.app Z)) := Category.assoc _ _ _
    _ = eqToHom e.symm := by rw [hcomp, Category.comp_id]

end HodgeAtoms.Stack