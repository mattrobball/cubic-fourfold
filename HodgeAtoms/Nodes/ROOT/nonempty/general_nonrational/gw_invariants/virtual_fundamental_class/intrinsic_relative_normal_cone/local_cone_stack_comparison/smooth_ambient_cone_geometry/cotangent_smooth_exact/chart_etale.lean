module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.smooth_atlas_lift
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

import HodgeAtoms.Nodes.Concepts.two_fibre_product_change_of_base_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.two_cartesian_etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

section Abstract
variable {𝓑 : Type*} [Bicategory 𝓑]

/-- swap of a chart: its cell is the inverse cell -/
@[blueprint "cotangent_smooth_exact_swap_cell"]
theorem swapCell_eq {S P V T U Q : 𝓑} {p : P ⟶ S} {v : V ⟶ S} {f : T ⟶ P} {g : T ⟶ V}
    {f' : U ⟶ V} {g' : U ⟶ P} {sw : T ⟶ U} (I : f ≫ p ≅ g ≫ v) (J : f' ≫ v ≅ g' ≫ p)
    (sF : sw ≫ f' ≅ g) (sS : sw ≫ g' ≅ f)
    (hsw : sw ◁ J.hom = (α_ sw f' v).inv ≫ sF.hom ▷ v ≫ I.inv ≫ sS.inv ▷ p ≫ (α_ sw g' p).hom)
    {x : Q ⟶ T} {r : Q ⟶ P} {s : Q ⟶ V} (er : x ≫ f ≅ r) (es : x ≫ g ≅ s)
    (c : r ≫ p ≅ s ≫ v)
    (hc : whiskerRightIso er.symm p ≪≫ α_ x f p ≪≫ whiskerLeftIso x I ≪≫ (α_ x g v).symm ≪≫
      whiskerRightIso es v = c) :
    (α_ (x ≫ sw) f' v).hom ≫ (x ≫ sw) ◁ J.hom ≫ (α_ (x ≫ sw) g' p).inv ≫
        ((α_ x sw g').hom ≫ x ◁ sS.hom ≫ er.hom) ▷ p =
      ((α_ x sw f').hom ≫ x ◁ sF.hom ≫ es.hom) ▷ v ≫ c.inv := by
  subst hc
  rw [comp_whiskerLeft, hsw]
  simp

/-- composing with a lift adds the lift cell -/
@[blueprint "cotangent_smooth_exact_lift_cell"]
theorem liftCell_eq {S P P' V U U' Q : 𝓑} {p : P ⟶ S} {p' : P' ⟶ S} {q : P' ⟶ P} {v : V ⟶ S}
    {f : U ⟶ V} {g : U ⟶ P} {f' : U' ⟶ V} {g' : U' ⟶ P'} {Φ : U' ⟶ U}
    (J : f ≫ v ≅ g ≫ p) (J' : f' ≫ v ≅ g' ≫ p') (η : p' ≅ q ≫ p)
    (lF : Φ ≫ f ≅ f') (lS : Φ ≫ g ≅ g' ≫ q)
    (hΦ : Φ ◁ J.hom = (α_ Φ f v).inv ≫ lF.hom ▷ v ≫
      (J' ≪≫ whiskerLeftIso g' η ≪≫ (α_ g' q p).symm).hom ≫ lS.inv ▷ p ≫ (α_ Φ g p).hom)
    {t : Q ⟶ U'} {s : Q ⟶ V} {r : Q ⟶ P'} (eF : t ≫ f' ≅ s) (eS : t ≫ g' ≅ r)
    (d : s ≫ v ⟶ r ≫ p')
    (hd : (α_ t f' v).hom ≫ t ◁ J'.hom ≫ (α_ t g' p').inv ≫ eS.hom ▷ p' = eF.hom ▷ v ≫ d) :
    (α_ (t ≫ Φ) f v).hom ≫ (t ≫ Φ) ◁ J.hom ≫ (α_ (t ≫ Φ) g p).inv ≫
        ((α_ t Φ g).hom ≫ t ◁ lS.hom ≫ (α_ t g' q).inv ≫ eS.hom ▷ q) ▷ p =
      ((α_ t Φ f).hom ≫ t ◁ lF.hom ≫ eF.hom) ▷ v ≫ d ≫ r ◁ η.hom ≫ (α_ r q p).inv := by
  have h2 : eF.hom ▷ v ≫ d ≫ r ◁ η.hom = (α_ t f' v).hom ≫ t ◁ J'.hom ≫ (α_ t g' p').inv ≫
      (t ≫ g') ◁ η.hom ≫ eS.hom ▷ (q ≫ p) := by
    rw [← reassoc_of% hd, whisker_exchange]
  rw [comp_whiskerLeft, hΦ]
  simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h2]
  simp

/-- precomposition -/
@[blueprint "cotangent_smooth_exact_precomp_cell"]
theorem precompCell_eq {S P V U Q Q' : 𝓑} {p : P ⟶ S} {v : V ⟶ S} {f : U ⟶ V} {g : U ⟶ P}
    (J : f ≫ v ⟶ g ≫ p) {y : Q ⟶ U} {w : Q' ⟶ Q} {s : Q ⟶ V} {r : Q ⟶ P}
    (eF : y ≫ f ≅ s) (eS : y ≫ g ≅ r) (d : s ≫ v ⟶ r ≫ p)
    (hd : (α_ y f v).hom ≫ y ◁ J ≫ (α_ y g p).inv ≫ eS.hom ▷ p = eF.hom ▷ v ≫ d) :
    (α_ (w ≫ y) f v).hom ≫ (w ≫ y) ◁ J ≫ (α_ (w ≫ y) g p).inv ≫
        ((α_ w y g).hom ≫ w ◁ eS.hom) ▷ p =
      ((α_ w y f).hom ≫ w ◁ eF.hom) ▷ v ≫ (α_ w s v).hom ≫ w ◁ d ≫ (α_ w r p).inv := by
  have h := congrArg (fun z => w ◁ z) hd
  simp only [whiskerLeft_comp] at h
  simp only [comp_whiskerRight, whisker_assoc, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← reassoc_of% h]
  simp

/-- the compatibility isoMk wants -/
@[blueprint "cotangent_smooth_exact_isoMk_compat"]
theorem isoMk_compat_of_cells {S P V U Q : 𝓑} {p : P ⟶ S} {v : V ⟶ S} {f : U ⟶ V} {g : U ⟶ P}
    (J : f ≫ v ⟶ g ≫ p) {φ ψ : Q ⟶ U} {s₁ s₂ : Q ⟶ V} {r₁ r₂ : Q ⟶ P}
    (F₁ : φ ≫ f ≅ s₁) (G₁ : φ ≫ g ≅ r₁) (F₂ : ψ ≫ f ≅ s₂) (G₂ : ψ ≫ g ≅ r₂)
    (d₁ : s₁ ≫ v ⟶ r₁ ≫ p) (d₂ : s₂ ≫ v ⟶ r₂ ≫ p)
    (h₁ : (α_ φ f v).hom ≫ φ ◁ J ≫ (α_ φ g p).inv ≫ G₁.hom ▷ p = F₁.hom ▷ v ≫ d₁)
    (h₂ : (α_ ψ f v).hom ≫ ψ ◁ J ≫ (α_ ψ g p).inv ≫ G₂.hom ▷ p = F₂.hom ▷ v ≫ d₂)
    (τ : s₁ ≅ s₂) (ω : r₁ ≅ r₂) (hd : d₁ ≫ ω.hom ▷ p = τ.hom ▷ v ≫ d₂) :
    (F₁ ≪≫ τ ≪≫ F₂.symm).hom ▷ v ≫ (α_ ψ f v).hom ≫ ψ ◁ J ≫ (α_ ψ g p).inv =
      (α_ φ f v).hom ≫ φ ◁ J ≫ (α_ φ g p).inv ≫ (G₁ ≪≫ ω ≪≫ G₂.symm).hom ▷ p := by
  rw [← cancel_mono (G₂.hom ▷ p)]
  simp only [Iso.trans_hom, Iso.symm_hom, comp_whiskerRight, Category.assoc, inv_hom_whiskerRight,
    Category.comp_id]
  rw [h₂, reassoc_of% h₁, hd, inv_hom_whiskerRight_assoc]

/-- the pasted chart cell, inverted, is what `isoMk_compat_of_cells` needs -/
@[blueprint "cotangent_smooth_exact_pasted_cell_inv"]
theorem pastedCell_inv_compat {S P P' Q Q' V : 𝓑}
    {p : P ⟶ S} {p' : P' ⟶ S} {q : P' ⟶ P} {r : Q ⟶ P} {r' : Q' ⟶ P'} {w : Q' ⟶ Q}
    {s : Q ⟶ V} {v : V ⟶ S} {t : Q' ⟶ V}
    (η : p' ≅ q ≫ p) (c : r ≫ p ≅ s ≫ v) (ω : r' ≫ q ≅ w ≫ r) (τ : t ≅ w ≫ s)
    (c' : r' ≫ p' ≅ t ≫ v)
    (hc : c' = whiskerLeftIso r' η ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v) :
    (c'.inv ≫ r' ◁ η.hom ≫ (α_ r' q p).inv) ≫ ω.hom ▷ p =
      τ.hom ▷ v ≫ (α_ w s v).hom ≫ w ◁ c.inv ≫ (α_ w r p).inv := by
  subst hc
  simp
end Abstract

/-- all four steps at once, for abstract 1-cells -/
@[blueprint "cotangent_smooth_exact_chart_pullback_compat"]
theorem chartPullback_compat {𝓑 : Type*} [Bicategory 𝓑] {S P P' V T T' U U' Q Q' : 𝓑}
    {p : P ⟶ S} {p' : P' ⟶ S} {q : P' ⟶ P} {v : V ⟶ S}
    {f : T ⟶ P} {g : T ⟶ V} {f' : T' ⟶ P'} {g' : T' ⟶ V}
    {k : U ⟶ V} {l : U ⟶ P} {k' : U' ⟶ V} {l' : U' ⟶ P'}
    {sw : T ⟶ U} {sw' : T' ⟶ U'} {Φ : U' ⟶ U}
    (I : f ≫ p ≅ g ≫ v) (I' : f' ≫ p' ≅ g' ≫ v) (J : k ≫ v ≅ l ≫ p) (J' : k' ≫ v ≅ l' ≫ p')
    (η : p' ≅ q ≫ p)
    (sF : sw ≫ k ≅ g) (sS : sw ≫ l ≅ f)
    (hsw : sw ◁ J.hom = (α_ sw k v).inv ≫ sF.hom ▷ v ≫ I.inv ≫ sS.inv ▷ p ≫ (α_ sw l p).hom)
    (sF' : sw' ≫ k' ≅ g') (sS' : sw' ≫ l' ≅ f')
    (hsw' : sw' ◁ J'.hom =
      (α_ sw' k' v).inv ≫ sF'.hom ▷ v ≫ I'.inv ≫ sS'.inv ▷ p' ≫ (α_ sw' l' p').hom)
    (lF : Φ ≫ k ≅ k') (lS : Φ ≫ l ≅ l' ≫ q)
    (hΦ : Φ ◁ J.hom = (α_ Φ k v).inv ≫ lF.hom ▷ v ≫
      (J' ≪≫ whiskerLeftIso l' η ≪≫ (α_ l' q p).symm).hom ≫ lS.inv ▷ p ≫ (α_ Φ l p).hom)
    {x : Q ⟶ T} {r : Q ⟶ P} {s : Q ⟶ V} (er : x ≫ f ≅ r) (es : x ≫ g ≅ s)
    {x' : Q' ⟶ T'} {r' : Q' ⟶ P'} {t : Q' ⟶ V} (er' : x' ≫ f' ≅ r') (es' : x' ≫ g' ≅ t)
    {w : Q' ⟶ Q} (τ : t ≅ w ≫ s) (ω : r' ≫ q ≅ w ≫ r)
    (c : r ≫ p ≅ s ≫ v) (c' : r' ≫ p' ≅ t ≫ v)
    (hcQ : whiskerRightIso er.symm p ≪≫ α_ x f p ≪≫ whiskerLeftIso x I ≪≫ (α_ x g v).symm ≪≫
      whiskerRightIso es v = c)
    (hcQ' : whiskerRightIso er'.symm p' ≪≫ α_ x' f' p' ≪≫ whiskerLeftIso x' I' ≪≫
      (α_ x' g' v).symm ≪≫ whiskerRightIso es' v = c')
    (hc : c' = whiskerLeftIso r' η ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v) :
    ∃ (a : ((x' ≫ sw') ≫ Φ) ≫ k ≅ (w ≫ x ≫ sw) ≫ k)
      (b : ((x' ≫ sw') ≫ Φ) ≫ l ≅ (w ≫ x ≫ sw) ≫ l),
      a.hom ▷ v ≫ (α_ (w ≫ x ≫ sw) k v).hom ≫ (w ≫ x ≫ sw) ◁ J.hom ≫
          (α_ (w ≫ x ≫ sw) l p).inv =
        (α_ ((x' ≫ sw') ≫ Φ) k v).hom ≫ ((x' ≫ sw') ≫ Φ) ◁ J.hom ≫
          (α_ ((x' ≫ sw') ≫ Φ) l p).inv ≫ b.hom ▷ p := by
  have hQ := swapCell_eq I J sF sS hsw er es c hcQ
  have hQ' := swapCell_eq I' J' sF' sS' hsw' er' es' c' hcQ'
  let eF := α_ x sw k ≪≫ whiskerLeftIso x sF ≪≫ es
  let eS := α_ x sw l ≪≫ whiskerLeftIso x sS ≪≫ er
  let eF' := α_ x' sw' k' ≪≫ whiskerLeftIso x' sF' ≪≫ es'
  let eS' := α_ x' sw' l' ≪≫ whiskerLeftIso x' sS' ≪≫ er'
  have h₁ := liftCell_eq J J' η lF lS hΦ eF' eS' c'.inv hQ'
  have h₂ := precompCell_eq (w := w) J.hom eF eS c.inv hQ
  exact ⟨_, _, isoMk_compat_of_cells J.hom
    (α_ (x' ≫ sw') Φ k ≪≫ whiskerLeftIso (x' ≫ sw') lF ≪≫ eF')
    (α_ (x' ≫ sw') Φ l ≪≫ whiskerLeftIso (x' ≫ sw') lS ≪≫ (α_ (x' ≫ sw') l' q).symm ≪≫
      whiskerRightIso eS' q)
    (α_ w (x ≫ sw) k ≪≫ whiskerLeftIso w eF) (α_ w (x ≫ sw) l ≪≫ whiskerLeftIso w eS)
    _ _ h₁ h₂ τ ω (pastedCell_inv_compat η c ω τ c' hc)⟩


/-- The comparison cell of the swapped 2-fibre product, restricted along the swap. -/
@[blueprint "cotangent_smooth_exact_whisker_left_swap"]
theorem whiskerLeft_swap_iso_hom {F G H : SchPseudofunctor.{u}} (α : F ⟶ H) (β : G ⟶ H) :
    TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β ◁
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} β α).hom =
      (α_ _ _ _).inv ≫ (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} α β).hom ▷ β ≫
        (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} α β).inv ≫
        (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} α β).inv ▷ α ≫ (α_ _ _ _).hom :=
  TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} β α _ _ _


/-- The comparison 2-cell for a chart pulled back along `q`, for arbitrary pseudofunctors. -/
@[blueprint "cotangent_smooth_exact_chart_pullback_iso"]
theorem nonempty_chartPullback_iso {S P P' V Q Q' : SchPseudofunctor.{u}}
    (p : P ⟶ S) (p' : P' ⟶ S) (q : P' ⟶ P) (v : V ⟶ S) (η : p' ≅ q ≫ p)
    (x : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p v) (r : Q ⟶ P) (s : Q ⟶ V)
    (er : x ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p v ≅ r)
    (es : x ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p v ≅ s)
    (x' : Q' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p' v) (r' : Q' ⟶ P') (t : Q' ⟶ V)
    (er' : x' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p' v ≅ r')
    (es' : x' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p' v ≅ t)
    (w : Q' ⟶ Q) (τ : t ≅ w ≫ s) (ω : r' ≫ q ≅ w ≫ r)
    (c : r ≫ p ≅ s ≫ v) (c' : r' ≫ p' ≅ t ≫ v)
    (hcQ : whiskerRightIso er.symm p ≪≫ α_ x _ p ≪≫
      whiskerLeftIso x (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p v) ≪≫
      (α_ x _ v).symm ≪≫ whiskerRightIso es v = c)
    (hcQ' : whiskerRightIso er'.symm p' ≪≫ α_ x' _ p' ≪≫
      whiskerLeftIso x' (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' v) ≪≫
      (α_ x' _ v).symm ≪≫ whiskerRightIso es' v = c')
    (hc : c' = whiskerLeftIso r' η ≪≫ (α_ r' q p).symm ≪≫ whiskerRightIso ω p ≪≫
      α_ w r p ≪≫ whiskerLeftIso w c ≪≫ (α_ w s v).symm ≪≫ whiskerRightIso τ.symm v) :
    Nonempty ((x' ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p' v) ≫
        TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} v p
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} v p')
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p' ≫ q)
          (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p' ≪≫
            whiskerLeftIso (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') η ≪≫
            (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} v p') q p).symm) ≅
      w ≫ x ≫ TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p v) := by
  obtain ⟨a, b, hab⟩ := chartPullback_compat (w := w)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p v)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} p' v)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p)
    (TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} v p') η
    (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} p v)
    (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} p v) (whiskerLeft_swap_iso_hom p v)
    (TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} p' v)
    (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} p' v) (whiskerLeft_swap_iso_hom p' v)
    (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} v p _ _ _)
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} v p _ _ _)
    (TauCeti.Stack.twoFiberProduct.whiskerLeft_lift_iso_hom.{u + 1, u} v p _ _ _)
    er es er' es' τ ω c c' hcQ hcQ' hc
  exact ⟨TauCeti.Stack.twoFiberProduct.isoMk.{u + 1, u} v p a b hab⟩

/-- A lift of an étale chart through a 2-cartesian square over a scheme pullback is étale. -/
@[blueprint "cotangent_smooth_exact_chart_etale_lift"]
theorem isRepresentableWith_etale_of_pullbackLift
    {T M : StackInGroupoids.{u}} {P P' Q Q' : Scheme.{u}}
    {n : StackInGroupoids.Hom T M} {m : StackInGroupoids.Hom T (schemeStack P')}
    {sM : StackInGroupoids.Hom M (schemeStack P)} {q : P' ⟶ P}
    (hRight : IsTwoCartesian n m sM (schemeStackMap q))
    (rA : StackInGroupoids.Hom (schemeStack Q) M)
    (hrA : IsRepresentableWith (HoldsViaSome @Etale) rA)
    {r : Q ⟶ P}
    (er : @Iso ((schemeStack Q).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) _
      (rA.vcomp sM) (schemeStackMap r))
    {r' : Q' ⟶ P'} {w : Q' ⟶ Q} (hpb : IsPullback r' w q r)
    (t : StackInGroupoids.Hom (schemeStack Q') T)
    (e₁ : @Iso ((schemeStack Q').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor) _
      (t.vcomp m) (schemeStackMap r'))
    (e₂ : @Iso ((schemeStack Q').toSchPseudofunctor ⟶ M.toSchPseudofunctor) _
      (t.vcomp n) ((schemeStackMap w).vcomp rA)) :
    IsRepresentableWith (HoldsViaSome @Etale) t := by
  have : ∀ X, CategoryTheory.IsDiscrete ((schemeStack P').toSchPseudofunctor.obj X) := fun X => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have : ∀ X, CategoryTheory.IsDiscrete ((schemeStack P).toSchPseudofunctor.obj X) := fun X => by
    rw [schemeStack_toSchPseudofunctor]
    infer_instance
  have htop : schemeStackMap r' = t.vcomp m :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete e₁.symm
  have hbot : schemeStackMap r = rA.vcomp sM :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete er.symm
  have hcart := isTwoCartesian_paste_cancel_scheme P htop hbot (isTwoCartesian_swap hRight)
    (schemePullbackIsTwoCartesian hpb) e₂
  exact isRepresentableWith_etale_of_twoCartesian w n t rA hrA hcart

/-- Étaleness passes to the pulled back chart, for arbitrary stacks: `sw`, `sw'` are equivalences
and `Φ` is the base change of `q`. -/
@[blueprint "cotangent_smooth_exact_chart_etale_swapped"]
theorem isRepresentableWith_etale_of_swapped
    {A A' M T : StackInGroupoids.{u}} {P P' Q Q' : Scheme.{u}}
    (sw : StackInGroupoids.Hom A M) (sw' : StackInGroupoids.Hom A' T)
    [∀ a, (sw.app a).toFunctor.IsEquivalence] [∀ a, (sw'.app a).toFunctor.IsEquivalence]
    {Φ : StackInGroupoids.Hom T M} {m : StackInGroupoids.Hom T (schemeStack P')}
    {sM : StackInGroupoids.Hom M (schemeStack P)} {q : P' ⟶ P}
    (hRight : IsTwoCartesian Φ m sM (schemeStackMap q))
    (chart : StackInGroupoids.Hom (schemeStack Q) A)
    (hchart : IsRepresentableWith (HoldsViaSome @Etale) chart)
    (chart' : StackInGroupoids.Hom (schemeStack Q') A')
    {r : Q ⟶ P} {r' : Q' ⟶ P'} {w : Q' ⟶ Q} (hpb : IsPullback r' w q r)
    (er : @Iso ((schemeStack Q).toSchPseudofunctor ⟶ (schemeStack P).toSchPseudofunctor) _
      ((chart.vcomp sw).vcomp sM) (schemeStackMap r))
    (e₁ : @Iso ((schemeStack Q').toSchPseudofunctor ⟶ (schemeStack P').toSchPseudofunctor) _
      ((chart'.vcomp sw').vcomp m) (schemeStackMap r'))
    (e₂ : @Iso ((schemeStack Q').toSchPseudofunctor ⟶ M.toSchPseudofunctor) _
      ((chart'.vcomp sw').vcomp Φ) ((schemeStackMap w).vcomp (chart.vcomp sw))) :
    IsRepresentableWith (HoldsViaSome @Etale) chart' := by
  let esw : Bicategory.Equivalence A.toSchPseudofunctor M.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence sw
  let esw' : Bicategory.Equivalence A'.toSchPseudofunctor T.toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence sw'
  have hrA : IsRepresentableWith (HoldsViaSome @Etale) (chart.vcomp sw) :=
    (isRepresentableWith_vcomp_equivalence_hom_iff _ esw chart).1 hchart
  exact (isRepresentableWith_vcomp_equivalence_hom_iff _ esw' chart').2
    (isRepresentableWith_etale_of_pullbackLift hRight _ hrA er hpb _ e₁ e₂)

end HodgeAtoms.Stack
