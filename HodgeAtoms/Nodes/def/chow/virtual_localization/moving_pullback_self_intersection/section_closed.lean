module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.lift_modification
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_self_intersection.section_closed_fibre
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.space_rep_from_iso_classes
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.iso_class_presheaf_algebraic_of_thin
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf_pointOf_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
public import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products_public.twoFibreProductMapId
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.isoClass
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.iso_class_presheaf_public.map_isoClass
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair_public.schemeStackPullbackPair
public import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

/-!
# A section of a representable separated morphism of stacks is a closed immersion (work in progress)

Let `q : P ⟶ X` be representable by algebraic spaces with separated projections
(`IsRepresentableWith IsSeparatedHom q`), and `s : X ⟶ P` a section (`s ≫ q ≅ 𝟙 X`).
Then `s` is a closed immersion of stacks.

For a test scheme `T` and `t : h_T ⟶ P`, let `x = t ≫ q : h_T ⟶ X`, and let
`R : SpaceRep q x` represent `P ×_X h_T`. Given a lifting datum `(t', e)` with
`t' : h_T ⟶ P` and a modification `e : t' ≫ q ⟶ t ≫ q` whose components are isomorphisms
(automatic since `X` is a stack in groupoids), the categorical pullback `secLiftC` over
`b : b ⟶ T` gives a point `R.pointOf (secLiftC) : R.space(b)`, natural in `b` by
`R.pointOf_restrict`. The first section corresponds to `(t, id)`; the second to
`(t ≫ q ≫ s, e₀)` where `e₀` comes from `s ≫ q ≅ 𝟙` whiskered on the left. The presheaf
representing `X ×_P h_T` is the equalizer of the two sections (a closed subscheme of `T`
since `R.toBase` is separated), via the iso-class presheaf and the fibre lemma
`categoricalPullback_section_c1_iso_c2`.

## Status (this session)

* `modification_naturality_app` is proved: the naturality of a modification `e : η ⟶ θ`
  between strong transformations of pseudofunctors, evaluated at a morphism `w : b ⟶ b'`
  and an object `x` of the source fibre.
* `secLiftPt_natural` (the naturality in `b` of the point of `R.space` attached to a
  lifting datum).
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false

/-- The `b`-valued point `g : b ⟶ T` as an object of the fibre of `h_T` over `b`. -/
abbrev secTg (T : Scheme.{u}) (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    ↑((schemeStack T).toSchPseudofunctor.obj ⟨b⟩) := ⟨⟨g⟩⟩

/-- Pulling back the point `g` of `h_T` along `w : b ⟶ b'` gives `w.unop ≫ g`. -/
theorem schemeStack_map_secTg {T : Scheme.{u}} {b b' : Scheme.{u}ᵒᵖ} (w : b ⟶ b')
    (g : (yoneda.obj T).obj b) :
    (((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj (secTg T b g)) =
      secTg T b' (w.unop ≫ g) := by
  rfl

/-- Abstract coherence for the square condition of `secLiftPt_natural`. -/
theorem secLiftPt_square_abstract {D : Type*} [Category D]
    {u₀ v₀ w₀ w₁ z₀ : D}
    (α : u₀ ⟶ v₀) (β : v₀ ⟶ w₀) (γ : w₀ ⟶ w₁) (δ : w₁ ⟶ z₀)
    (ρ : u₀ ⟶ w₀) (σ : z₀ ⟶ w₁) (η : u₀ ⟶ z₀)
    (hcomp : ρ = α ≫ β) (hmod : η ≫ σ = ρ ≫ γ) (hσδ : σ ≫ δ = 𝟙 z₀) :
    α ≫ β ≫ γ ≫ δ = η := by
  calc α ≫ β ≫ γ ≫ δ
      = (α ≫ β) ≫ (γ ≫ δ) := by simp only [Category.assoc]
    _ = ρ ≫ (γ ≫ δ) := by rw [hcomp]
    _ = (ρ ≫ γ) ≫ δ := by rw [Category.assoc]
    _ = (η ≫ σ) ≫ δ := by rw [← hmod]
    _ = η ≫ (σ ≫ δ) := by rw [Category.assoc]
    _ = η := by rw [hσδ, Category.comp_id]

section General

variable {T : Scheme.{u}} {X P : StackInGroupoids.{u}}

/-- The categorical pullback over `b` attached to the lifting datum `(t', e)` and `g : b ⟶ T`:
its second leg is `g` and its first leg is `t'(g)`. -/
noncomputable abbrev secLiftC (q : StackInGroupoids.Hom P X)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (t' : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (e : Pseudofunctor.StrongTrans.Modification (Pseudofunctor.StrongTrans.vcomp t' q)
      (Pseudofunctor.StrongTrans.vcomp t q))
    (hIso : ∀ b, IsIso (e.app b))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) :
    CategoricalPullback (q.app ⟨b⟩).toFunctor
      ((Pseudofunctor.StrongTrans.vcomp t q).app ⟨b⟩).toFunctor :=
  letI : IsIso (e.app ⟨b⟩) := hIso ⟨b⟩
  ⟨(t'.app ⟨b⟩).toFunctor.obj (secTg T b g), secTg T b g,
    (Cat.Hom.toNatIso (asIso (e.app ⟨b⟩))).app (secTg T b g)⟩

/-- The `T`-point of the representing space `R.space` attached to the lifting datum `(t', e)`
at `b : b ⟶ T`. -/
noncomputable abbrev secLiftPt (q : StackInGroupoids.Hom P X)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (t' : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (e : Pseudofunctor.StrongTrans.Modification (Pseudofunctor.StrongTrans.vcomp t' q)
      (Pseudofunctor.StrongTrans.vcomp t q))
    (hIso : ∀ b, IsIso (e.app b))
    (b : Scheme.{u}ᵒᵖ) (g : (yoneda.obj T).obj b) : R.space.obj b :=
  R.pointOf (secLiftC q t t' e hIso b g)

/-- Naturality of `secLiftPt` in the base scheme `b` along `w : b ⟶ b'`. -/
theorem secLiftPt_natural (q : StackInGroupoids.Hom P X)
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (R : SpaceRep q (Pseudofunctor.StrongTrans.vcomp t q))
    (t' : (schemeStack T).toSchPseudofunctor.StrongTrans P.toSchPseudofunctor)
    (e : Pseudofunctor.StrongTrans.Modification (Pseudofunctor.StrongTrans.vcomp t' q)
      (Pseudofunctor.StrongTrans.vcomp t q))
    (hIso : ∀ b, IsIso (e.app b))
    (b b' : Scheme.{u}ᵒᵖ) (w : b ⟶ b') (g : (yoneda.obj T).obj b) :
    secLiftPt q t R t' e hIso b' (w.unop ≫ g) =
      R.space.map w (secLiftPt q t R t' e hIso b g) := by
  let x : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩ := secTg T b g
  let x' : (schemeStack T).toSchPseudofunctor.obj ⟨b'⟩ := secTg T b' (w.unop ≫ g)
  have hx : ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj x = x' :=
    schemeStack_map_secTg w g
  change R.pointOf (secLiftC q t t' e hIso b' (w.unop ≫ g)) =
    R.space.map w (R.pointOf (secLiftC q t t' e hIso b g))
  rw [← SpaceRep.pointOf_restrict (R := R) (v := w) (c := secLiftC q t t' e hIso b g)]
  rw [SpaceRep.pointOf_eq_iff]
  let uIso : x' ≅ ((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj x :=
    (eqToIso hx).symm
  let a : (t'.app ⟨b'⟩).toFunctor.obj
        (((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj x) ≅
      (P.toSchPseudofunctor.map w.toLoc).toFunctor.obj ((t'.app ⟨b⟩).toFunctor.obj x) :=
    (Cat.Hom.toNatIso (t'.naturality w.toLoc)).app x
  let e_l : (secLiftC q t t' e hIso b' (w.unop ≫ g)).fst ≅
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q
        (Pseudofunctor.StrongTrans.vcomp t q) w).obj (secLiftC q t t' e hIso b g)).fst :=
    (t'.app ⟨b'⟩).toFunctor.mapIso uIso ≪≫ a
  let e_r : (secLiftC q t t' e hIso b' (w.unop ≫ g)).snd ≅
      ((TauCeti.Stack.twoFiberProduct.map.{u + 1, u} q
        (Pseudofunctor.StrongTrans.vcomp t q) w).obj (secLiftC q t t' e hIso b g)).snd := uIso
  refine ⟨CategoricalPullback.mkIso e_l e_r ?_⟩
  rw [TauCeti.Stack.twoFiberProduct.map_obj_iso, TauCeti.Stack.twoFiberProduct.mapIso_hom]
  dsimp only [secLiftC, e_l, e_r, uIso, a, x, x']
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.symm_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  have hcomp := Pseudofunctor.StrongTrans.comp_naturality_hom_app t' q w.toLoc x
  have hmod := modification_naturality_app e w.toLoc x
  have hσδ := Cat.Hom.hom_inv_id_toNatTrans_app
    ((Pseudofunctor.StrongTrans.vcomp t q).naturality w.toLoc) x
  have hnat_u := (e.app ⟨b'⟩).toNatTrans.naturality uIso.hom
  have h_abs : (q.app ⟨b'⟩).toFunctor.map
        ((Cat.Hom.toNatIso (t'.naturality w.toLoc)).app x).hom ≫
      (q.naturality w.toLoc).hom.toNatTrans.app ((t'.app ⟨b⟩).toFunctor.obj x) ≫
      (X.toSchPseudofunctor.map w.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (asIso (e.app ⟨b⟩))).app x).hom ≫
      ((Pseudofunctor.StrongTrans.vcomp t q).naturality w.toLoc).inv.toNatTrans.app x =
      ((Cat.Hom.toNatIso (asIso (e.app ⟨b'⟩))).app
        (((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj x)).hom := by
    exact secLiftPt_square_abstract
      ((q.app ⟨b'⟩).toFunctor.map ((Cat.Hom.toNatIso (t'.naturality w.toLoc)).app x).hom)
      ((q.naturality w.toLoc).hom.toNatTrans.app ((t'.app ⟨b⟩).toFunctor.obj x))
      ((X.toSchPseudofunctor.map w.toLoc).toFunctor.map
        ((Cat.Hom.toNatIso (asIso (e.app ⟨b⟩))).app x).hom)
      (((Pseudofunctor.StrongTrans.vcomp t q).naturality w.toLoc).inv.toNatTrans.app x)
      (((Pseudofunctor.StrongTrans.vcomp t' q).naturality w.toLoc).hom.toNatTrans.app x)
      (((Pseudofunctor.StrongTrans.vcomp t q).naturality w.toLoc).hom.toNatTrans.app x)
      (((Cat.Hom.toNatIso (asIso (e.app ⟨b'⟩))).app
        (((schemeStack T).toSchPseudofunctor.map w.toLoc).toFunctor.obj x)).hom)
      hcomp hmod hσδ
  rw [h_abs]
  exact hnat_u

end General

end HodgeAtoms.Stack
