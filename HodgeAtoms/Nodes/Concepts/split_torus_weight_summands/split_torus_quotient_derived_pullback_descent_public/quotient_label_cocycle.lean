module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.coherent_group_presheaf_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.CoherentActionTrivialization
public import HodgeAtoms.Nodes.def.stack_layer.coherent_stack_action_quotient
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.Combinatorics.Quiver.Basic
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProjectionPseudofunctor
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import Mathlib.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.Iso
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientAtlas
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.quotient_labelled_inertia_public.quotientLabelledInertia_exists
import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_group_points
public import HodgeAtoms.Nodes.def.chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_support

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.quotient_label_components

public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- The label 2-cell of the quotient stack is multiplicative on the action groupoid: the
whiskering along the multiplication face is the cocycle composite of the whiskerings along
the two degeneracy-like faces. Concretely, conjugating the label by the canonical
comparison `πY ≫ q ≅ dᵢ ≫ (p ≫ q)` for each action-groupoid face `dᵢ` and the projection
`πY` of the triple fibre product, the face `d₁` (multiplication) is the composite of the
faces `d₂` (act on the inner factor) and `d₀` (drop the outer factor). -/
theorem quotientLabel_cocycle_whisker {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    {A : CoherentGroupPresheafAction (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))) Y.val}
    (triv : CoherentActionTrivialization A)
    (Q : CoherentStackActionQuotient A) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let X : StackInGroupoids.{u} := YOver.X
    let Z : StackInGroupoids.{u} := (StackOver.ofSlice Q.stack.val Q.stack.property.1 Q.stack.property.2).X
    let P : StackInGroupoids.{u} := (groupSchemeActionProduct T.X YOver).X
    let W : StackInGroupoids.{u} := tripDom (S := S) (G := T.X) YOver.toBase
    let q : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor :=
      (coherentStackQuotientAtlas T Q).left
    let p : P.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      groupSchemeActionProjectionPseudofunctor T.X YOver
    let action := trivialDmStackGroupAction T Y
    let label := (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose
    let πY : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (gSqToS (S := S) (G := T.X))
        YOver.toBase
    let d₀ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.faceDrop
    let d₁ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.mulWhisker
    let d₂ : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor := action.assoc.vcomp action.actWhisker
    let σ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY),
        (πY ≫ q) ≅ (d ≫ (p ≫ q)) :=
      fun d h => eqToIso (congrArg (· ≫ q) h.symm) ≪≫ Bicategory.associator d p q
    let τ : ∀ (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY),
        (πY ≫ q) ≅ (πY ≫ q) :=
      fun d h => σ d h ≪≫ Bicategory.whiskerLeftIso d label ≪≫ (σ d h).symm
    τ d₁ (show action.mulWhisker ≫ p = πY from action.mulWhisker_snd) =
      τ d₂ ((trivialAction_actWhisker_snd T Y).trans action.faceDrop_snd) ≪≫
        τ d₀ (show action.faceDrop ≫ p = πY from action.faceDrop_snd) := by
  intro T YOver X Z P W q p action
  have H := quotientLabel_multiplicative_components T Y triv Q
  generalize (quotientLabelledInertia_exists T triv Q).choose_spec.choose_spec.choose = ℓ at H ⊢
  intro label πY d₀ d₁ d₂ σ τ
  let h₁' : d₁ ≫ p = πY := action.mulWhisker_snd
  let h₂' : d₂ ≫ p = πY := (trivialAction_actWhisker_snd T Y).trans action.faceDrop_snd
  let h₀' : d₀ ≫ p = πY := action.faceDrop_snd
  refine strongTrans_iso_ext (τ d₁ h₁') (τ d₂ h₂' ≪≫ τ d₀ h₀') ?_
  intro V w
  rcases V with ⟨⟨V₀⟩⟩
  let G := yonedaGrp.obj T
  let B (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) := (q.app ⟨op V₀⟩).toFunctor.obj y
  let pt (x : P.toSchPseudofunctor.obj ⟨op V₀⟩) :=
    sliceExtensionActionGroupPoint Y.property.1 Y.property.2 V₀ x
  let m (x : P.toSchPseudofunctor.obj ⟨op V₀⟩) :=
    (StrongTrans.isoApp label ⟨op V₀⟩).hom.toNatTrans.app x
  obtain ⟨D, L, C, hmul, hx, cancel⟩ := H V₀
  let β {y y' : X.toSchPseudofunctor.obj ⟨op V₀⟩} (h : y = y') : y.1.base ⟶ y'.1.base :=
    eqToHom (congrArg (fun t => t.1.base) h)
  have lift {y y' : X.toSchPseudofunctor.obj ⟨op V₀⟩} (h : y = y') :
      (Over.forget S).IsHomLift (𝟙 V₀) (β h) := by
    cases h
    exact IsHomLift.id (p := Over.forget S) (R := V₀) (a := y.1.base) y.2
  have transport (x : P.toSchPseudofunctor.obj ⟨op V₀⟩)
      (y : X.toSchPseudofunctor.obj ⟨op V₀⟩) (h : y = x.snd) :
      C y (eqToHom (congrArg B h) ≫ m x ≫ eqToHom (congrArg B h).symm) =
        L y (G.map (β h).op (pt x)) := by
    subst y
    have hi : G.map (β (rfl : x.snd = x.snd)).op = 𝟙 (G.obj (op x.snd.1.base)) :=
      G.map_id _
    have hpt (R : GrpCat.{u}) (a : R) : ConcreteCategory.hom (𝟙 R) a = a := by
      change (GrpCat.Hom.hom (𝟙 R)) a = a
      rw [GrpCat.hom_id]
      rfl
    rw [hi, hpt, eqToHom_refl, Category.id_comp]
    exact (congrArg (C x.snd) (Category.comp_id (m x))).trans (hx x)
  let y := (πY.app ⟨op V₀⟩).toFunctor.obj w
  let x (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) :=
    (d.app ⟨op V₀⟩).toFunctor.obj w
  have proj (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY) :
      y = (x d).snd :=
    congrArg (fun k : W.toSchPseudofunctor ⟶ X.toSchPseudofunctor =>
      (k.app ⟨op V₀⟩).toFunctor.obj w) h.symm
  let g (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY) :=
    G.map (β (proj d h)).op (pt (x d))
  let ev (α : (πY ≫ q) ≅ (πY ≫ q)) : B y ⟶ B y :=
    (α.hom.as.app ⟨op V₀⟩).toNatTrans.app w
  have evcomp (α γ : (πY ≫ q) ≅ (πY ≫ q)) : ev (α ≪≫ γ) = ev α ≫ ev γ := rfl
  let t (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY) : B y ⟶ B y :=
    ev (τ d h)
  have face (d : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor) (h : d ≫ p = πY) :
      C y (t d h) = L y (g d h) := by
    refine Eq.trans (congrArg (C y) ?_) (transport (x d) y (proj d h))
    change ((σ d h).hom.as.app ⟨op V₀⟩).toNatTrans.app w ≫
      ((Bicategory.whiskerLeftIso d label).hom.as.app ⟨op V₀⟩).toNatTrans.app w ≫
        ((σ d h).inv.as.app ⟨op V₀⟩).toNatTrans.app w = _
    have hh : ((σ d h).hom.as.app ⟨op V₀⟩).toNatTrans.app w =
        eqToHom (congrArg B (proj d h)) := sigma_component_eqToHom p q d πY h ⟨op V₀⟩ w
    have hi : ((σ d h).inv.as.app ⟨op V₀⟩).toNatTrans.app w =
        eqToHom (congrArg B (proj d h)).symm := sigma_inv_component_eqToHom p q d πY h ⟨op V₀⟩ w
    rw [hh, hi, whiskerLeftIso_component d label ⟨op V₀⟩ w,
      ← StrongTrans.isoApp_hom label ⟨op V₀⟩]
  have hg :=
    actionGroupPoint_mul (G := T) (V := V₀) (b := y.1.base) Y d₂ (eqToIso (trivialAction_actWhisker_fst T Y)) w
      (β (proj d₂ h₂')) (β (proj d₀ h₀')) (β (proj d₁ h₁'))
      (lift (proj d₂ h₂')) (lift (proj d₀ h₀')) (lift (proj d₁ h₁'))
  have assemble (a b c : W.toSchPseudofunctor ⟶ P.toSchPseudofunctor)
      (ha : a ≫ p = πY) (hb : b ≫ p = πY) (hc : c ≫ p = πY)
      (h : g a ha = g b hb * g c hc) :
      ev (τ a ha) = ev (τ b hb ≪≫ τ c hc) := by
    have both := congrArg₂ (fun l k : D y ⟶ D y => l ≫ k) (face b hb) (face c hc)
    have key := (face a ha).trans ((congrArg (L y) h).trans
      ((hmul y (g b hb) (g c hc)).trans both.symm))
    have result := cancel y (t a ha) (t b hb) (t c hc) key
    exact result.trans (evcomp (τ b hb) (τ c hc)).symm
  have mult : g d₁ h₁' = g d₂ h₂' * g d₀ h₀' := by
    dsimp only [g, pt, x, d₁, d₀, action, G]
    exact hg
  have answer := assemble d₁ d₂ d₀ h₁' h₂' h₀' mult
  exact answer

end HodgeAtoms.Stack
