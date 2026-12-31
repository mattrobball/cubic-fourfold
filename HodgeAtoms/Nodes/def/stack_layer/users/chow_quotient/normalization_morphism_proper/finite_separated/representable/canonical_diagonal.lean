module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_morphism_proper.finite_separated.representable.finite_sections_classify_lifts

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- Each base change of a coherent relative diagonal, for a morphism representable by finite
scheme morphisms, is equivalent to the base change of the diagonal of that finite scheme
morphism. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable.canonical_diagonal"]
theorem coherentRelativeDiagonal_baseChange_finiteDiagonal {B : Scheme.{u}} {X Y : StackOver B}
    (p : StackOver.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p.left)
    (δ : X.X.toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left)
    (eA : δ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (eB : δ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 X.X.toSchPseudofunctor)
    (hcompat : eA.hom ▷ p.left =
      (α_ δ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left) p.left).hom ≫
        δ ◁ (twoFibreProductComm.{u, u + 1} p.left p.left).hom ≫
          (α_ δ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left) p.left).inv ≫ eB.hom ▷ p.left)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ T) (_hφ : IsFinite φ) (g : T ⟶ pullback φ φ),
      ∃ e : CategoryTheory.Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ t)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
          (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))),
        Nonempty (e.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
            (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) ≅
          TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} δ t) := by
  obtain ⟨U, φ, hφ, g₁, g₂, hg₁, hg₂, hiff, alpha_unique⟩ :=
    finite_sections_classify_lifts p.left hp T t
  let g : T ⟶ pullback φ φ := pullback.lift g₁ g₂ (hg₁.trans hg₂.symm)
  refine ⟨U, φ, hφ, g, ?_⟩
  let FX : SchPseudofunctor.{u} := X.toOver.left.toSchPseudofunctor
  let δ' : FX ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p.left p.left := δ
  let eA' : δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left ≅ 𝟙 FX := eA
  let eB' : δ' ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left p.left ≅ 𝟙 FX := eB
  have thinT : ∀ (b : Scheme.{u}ᵒᵖ)
      (x₁ x₂ : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) (k l : x₁ ⟶ x₂), k = l := by
    intro b x₁ x₂ k l
    let x₁' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x₁
    let x₂' : ULift.{u + 1} (Discrete ((yoneda.obj T).obj b)) := x₂
    exact Subsingleton.elim (α := x₁'.down ⟶ x₂'.down) k l
  have thinU : ∀ (b : Scheme.{u}ᵒᵖ)
      (x₁ x₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)).obj ⟨b⟩) (k l : x₁ ⟶ x₂), k = l := by
    intro b x₁ x₂ k l
    let x₁' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := x₁
    let x₂' : ULift.{u + 1} (Discrete ((yoneda.obj U).obj b)) := x₂
    exact Subsingleton.elim (α := x₁'.down ⟶ x₂'.down) k l
  have thinDiag : ∀ (b : Scheme.{u}ᵒᵖ)
      (x₁ x₂ : (schemeStack (pullback φ φ)).toSchPseudofunctor.obj ⟨b⟩) (k l : x₁ ⟶ x₂),
      k = l := by
    intro b x₁ x₂ k l
    let x₁' : ULift.{u + 1} (Discrete ((yoneda.obj (pullback φ φ)).obj b)) := x₁
    let x₂' : ULift.{u + 1} (Discrete ((yoneda.obj (pullback φ φ)).obj b)) := x₂
    exact Subsingleton.elim (α := x₁'.down ⟶ x₂'.down) k l
  have thinRHS : ∀ (b : Scheme.{u}ᵒᵖ)
      (z₁ z₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).obj ⟨b⟩) (k l : z₁ ⟶ z₂),
      k = l := fun b _ _ k l =>
    CategoricalPullback.hom_ext (thinU b _ _ k.fst l.fst) (thinT b _ _ k.snd l.snd)
  let eA_iso (b : Scheme.{u}ᵒᵖ) (x : FX.obj ⟨b⟩) :
      ((δ'.app ⟨b⟩).toFunctor.obj x).fst ≅ x :=
    { hom := (eA'.hom.as.app ⟨b⟩).toNatTrans.app x
      inv := (eA'.inv.as.app ⟨b⟩).toNatTrans.app x
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app x) eA'.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app x) eA'.inv_hom_id }
  let eB_iso (b : Scheme.{u}ᵒᵖ) (x : FX.obj ⟨b⟩) :
      ((δ'.app ⟨b⟩).toFunctor.obj x).snd ≅ x :=
    { hom := (eB'.hom.as.app ⟨b⟩).toNatTrans.app x
      inv := (eB'.inv.as.app ⟨b⟩).toNatTrans.app x
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app x) eB'.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app x) eB'.inv_hom_id }
  have thinLHS : ∀ (b : Scheme.{u}ᵒᵖ) (z₁ z₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩) (k l : z₁ ⟶ z₂),
      k = l := by
    intro b z₁ z₂ k l
    have hsnd : k.snd = l.snd := thinT b _ _ k.snd l.snd
    have hδ : (δ'.app ⟨b⟩).toFunctor.map k.fst = (δ'.app ⟨b⟩).toFunctor.map l.fst := by
      have hk := k.w
      have hl := l.w
      rw [hsnd] at hk
      exact (Iso.cancel_iso_hom_right _ _ z₂.iso).mp (hk.trans hl.symm)
    have hδfst : ((δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).app ⟨b⟩).toFunctor.map k.fst =
        ((δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).app ⟨b⟩).toFunctor.map l.fst :=
      congrArg CategoricalPullback.Hom.fst hδ
    have hnat_k : ((δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).app ⟨b⟩).toFunctor.map k.fst ≫
        (eA_iso b z₂.fst).hom = (eA_iso b z₁.fst).hom ≫ k.fst :=
      (eA'.hom.as.app ⟨b⟩).toNatTrans.naturality k.fst
    have hnat_l : ((δ' ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left p.left).app ⟨b⟩).toFunctor.map l.fst ≫
        (eA_iso b z₂.fst).hom = (eA_iso b z₁.fst).hom ≫ l.fst :=
      (eA'.hom.as.app ⟨b⟩).toNatTrans.naturality l.fst
    have hfst : k.fst = l.fst := ((eA_iso b z₁.fst).cancel_iso_hom_left k.fst l.fst).mp <|
      hnat_k.symm.trans ((congrArg (· ≫ (eA_iso b z₂.fst).hom) hδfst).trans hnat_l)
    exact CategoricalPullback.hom_ext hfst hsnd
  have hcompat_app : ∀ (b : Scheme.{u}ᵒᵖ) (x : FX.obj ⟨b⟩),
      (p.left.app ⟨b⟩).toFunctor.map (eA_iso b x).hom =
        ((δ'.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ (p.left.app ⟨b⟩).toFunctor.map (eB_iso b x).hom := by
    intro b x
    have h := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app x) hcompat
    change (p.left.app ⟨b⟩).toFunctor.map (eA_iso b x).hom =
      𝟙 _ ≫ ((δ'.app ⟨b⟩).toFunctor.obj x).iso.hom ≫ 𝟙 _ ≫
        (p.left.app ⟨b⟩).toFunctor.map (eB_iso b x).hom at h
    simpa only [Category.id_comp] using h
  let β₁ : ∀ (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      z.fst ≅ ((t.app ⟨b⟩).toFunctor.obj z.snd).fst :=
    fun b z => (eA_iso b z.fst).symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso z.iso
  let β₂ : ∀ (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      z.fst ≅ ((t.app ⟨b⟩).toFunctor.obj z.snd).snd :=
    fun b z => (eB_iso b z.fst).symm ≪≫ (CategoricalPullback.π₂ _ _).mapIso z.iso
  have hβ_compat : ∀ (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      (p.left.app ⟨b⟩).toFunctor.map (β₁ b z).hom ≫ ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
        (p.left.app ⟨b⟩).toFunctor.map (β₂ b z).hom := by
    intro b z
    have hδinv : (p.left.app ⟨b⟩).toFunctor.map (eA_iso b z.fst).inv ≫
        ((δ'.app ⟨b⟩).toFunctor.obj z.fst).iso.hom =
        (p.left.app ⟨b⟩).toFunctor.map (eB_iso b z.fst).inv := by
      have hc := hcompat_app b z.fst
      calc (p.left.app ⟨b⟩).toFunctor.map (eA_iso b z.fst).inv ≫
            ((δ'.app ⟨b⟩).toFunctor.obj z.fst).iso.hom
          = (p.left.app ⟨b⟩).toFunctor.map (eA_iso b z.fst).inv ≫
              (((δ'.app ⟨b⟩).toFunctor.obj z.fst).iso.hom ≫
                (p.left.app ⟨b⟩).toFunctor.map (eB_iso b z.fst).hom) ≫
              (p.left.app ⟨b⟩).toFunctor.map (eB_iso b z.fst).inv := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id]
        _ = (p.left.app ⟨b⟩).toFunctor.map (eA_iso b z.fst).inv ≫
              (p.left.app ⟨b⟩).toFunctor.map (eA_iso b z.fst).hom ≫
              (p.left.app ⟨b⟩).toFunctor.map (eB_iso b z.fst).inv := by rw [← hc]
        _ = (p.left.app ⟨b⟩).toFunctor.map (eB_iso b z.fst).inv := by
            rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp]
    change (p.left.app ⟨b⟩).toFunctor.map ((eA_iso b z.fst).inv ≫ z.iso.hom.fst) ≫
        ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom =
      (p.left.app ⟨b⟩).toFunctor.map ((eB_iso b z.fst).inv ≫ z.iso.hom.snd)
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    erw [z.iso.hom.w]
    rw [← Category.assoc, hδinv]
  have hα_z : ∀ (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      (p.left.app ⟨b⟩).toFunctor.map ((β₁ b z).symm ≪≫ β₂ b z).hom =
        ((t.app ⟨b⟩).toFunctor.obj z.snd).iso.hom := by
    intro b z
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp]
    rw [← hβ_compat b z, ← Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have lhs_eq_g : ∀ (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      z.snd.down.as ≫ g₁ = z.snd.down.as ≫ g₂ :=
    fun b z => (hiff b z.snd).mp ⟨(β₁ b z).symm ≪≫ β₂ b z, hα_z b z⟩
  let lhs_iso_of_snd_eq : ∀ (b : Scheme.{u}ᵒᵖ) (z₁ z₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩),
      z₁.snd = z₂.snd → (z₁ ≅ z₂) := by
    intro b z₁ z₂ h
    rcases z₁ with ⟨x₁, f₁, i₁⟩
    rcases z₂ with ⟨x₂, f₂, i₂⟩
    dsimp at h
    subst h
    let z₁ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩ := ⟨x₁, f₁, i₁⟩
    let z₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩ := ⟨x₂, f₁, i₂⟩
    have hα_eq : (β₁ b z₁).inv ≫ (β₂ b z₁).hom = (β₁ b z₂).inv ≫ (β₂ b z₂).hom :=
      alpha_unique b f₁ ((β₁ b z₁).symm ≪≫ β₂ b z₁) ((β₁ b z₂).symm ≪≫ β₂ b z₂)
        (hα_z b z₁) (hα_z b z₂)
    let μ : x₁ ≅ x₂ := β₁ b z₁ ≪≫ (β₁ b z₂).symm
    have hμ₁ : μ.hom ≫ (β₁ b z₂).hom = (β₁ b z₁).hom := by
      simp only [μ, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hμ₂ : μ.hom ≫ (β₂ b z₂).hom = (β₂ b z₁).hom := by
      calc μ.hom ≫ (β₂ b z₂).hom
          = (β₁ b z₁).hom ≫ ((β₁ b z₂).inv ≫ (β₂ b z₂).hom) := by
              simp only [μ, Iso.trans_hom, Iso.symm_hom, Category.assoc]
        _ = (β₁ b z₁).hom ≫ ((β₁ b z₁).inv ≫ (β₂ b z₁).hom) := by
              rw [hα_eq]
        _ = (β₂ b z₁).hom := by
              rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    refine CategoricalPullback.mkIso μ (Iso.refl f₁) ?_
    rw [Iso.refl_hom, CategoryTheory.Functor.map_id, Category.comp_id]
    apply CategoricalPullback.hom_ext
    · have hnat : ((δ'.app ⟨b⟩).toFunctor.map μ.hom).fst ≫ (eA_iso b x₂).hom =
          (eA_iso b x₁).hom ≫ μ.hom :=
        (eA'.hom.as.app ⟨b⟩).toNatTrans.naturality μ.hom
      have h1 : (eA_iso b x₁).inv ≫ ((δ'.app ⟨b⟩).toFunctor.map μ.hom).fst ≫ i₂.hom.fst =
          (eA_iso b x₁).inv ≫ i₁.hom.fst := by
        calc (eA_iso b x₁).inv ≫ ((δ'.app ⟨b⟩).toFunctor.map μ.hom).fst ≫ i₂.hom.fst
            = (eA_iso b x₁).inv ≫
                (((δ'.app ⟨b⟩).toFunctor.map μ.hom).fst ≫ (eA_iso b x₂).hom) ≫
                (eA_iso b x₂).inv ≫ i₂.hom.fst := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = (eA_iso b x₁).inv ≫ ((eA_iso b x₁).hom ≫ μ.hom) ≫
                (eA_iso b x₂).inv ≫ i₂.hom.fst := by rw [hnat]
          _ = μ.hom ≫ (β₁ b z₂).hom := by
              change ((eA_iso b x₁).inv ≫ ((eA_iso b x₁).hom ≫ μ.hom) ≫
                (eA_iso b x₂).inv ≫ i₂.hom.fst) = μ.hom ≫ ((eA_iso b x₂).inv ≫ i₂.hom.fst)
              simp only [Iso.inv_hom_id_assoc, Category.assoc]
          _ = (β₁ b z₁).hom := hμ₁
          _ = (eA_iso b x₁).inv ≫ i₁.hom.fst := rfl
      exact ((eA_iso b x₁).cancel_iso_inv_left _ _).mp h1
    · have hnat : ((δ'.app ⟨b⟩).toFunctor.map μ.hom).snd ≫ (eB_iso b x₂).hom =
          (eB_iso b x₁).hom ≫ μ.hom :=
        (eB'.hom.as.app ⟨b⟩).toNatTrans.naturality μ.hom
      have h2 : (eB_iso b x₁).inv ≫ ((δ'.app ⟨b⟩).toFunctor.map μ.hom).snd ≫ i₂.hom.snd =
          (eB_iso b x₁).inv ≫ i₁.hom.snd := by
        calc (eB_iso b x₁).inv ≫ ((δ'.app ⟨b⟩).toFunctor.map μ.hom).snd ≫ i₂.hom.snd
            = (eB_iso b x₁).inv ≫
                (((δ'.app ⟨b⟩).toFunctor.map μ.hom).snd ≫ (eB_iso b x₂).hom) ≫
                (eB_iso b x₂).inv ≫ i₂.hom.snd := by
              simp only [Category.assoc, Iso.hom_inv_id_assoc]
          _ = (eB_iso b x₁).inv ≫ ((eB_iso b x₁).hom ≫ μ.hom) ≫
                (eB_iso b x₂).inv ≫ i₂.hom.snd := by rw [hnat]
          _ = μ.hom ≫ (β₂ b z₂).hom := by
              change ((eB_iso b x₁).inv ≫ ((eB_iso b x₁).hom ≫ μ.hom) ≫
                (eB_iso b x₂).inv ≫ i₂.hom.snd) = μ.hom ≫ ((eB_iso b x₂).inv ≫ i₂.hom.snd)
              simp only [Iso.inv_hom_id_assoc, Category.assoc]
          _ = (β₂ b z₁).hom := hμ₂
          _ = (eB_iso b x₁).inv ≫ i₁.hom.snd := rfl
      exact ((eB_iso b x₁).cancel_iso_inv_left _ _).mp h2
  let vApp (b : Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u}
          (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
          (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).obj ⟨b⟩ :=
    { obj := fun z =>
        { fst := ULift.up (Discrete.mk (z.snd.down.as ≫ g₁))
          snd := z.snd
          iso := eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            change (z.snd.down.as ≫ g₁) ≫ pullback.diagonal φ = z.snd.down.as ≫ g
            apply pullback.hom_ext
            · simp [g]
            · simp [g, lhs_eq_g b z]) }
      map := fun {z₁ z₂} k =>
        have hsnd : z₁.snd = z₂.snd := by
          rcases z₁ with ⟨_, ⟨⟨f₁⟩⟩, _⟩
          rcases z₂ with ⟨_, ⟨⟨f₂⟩⟩, _⟩
          exact congrArg (fun x => ULift.up (Discrete.mk x)) (Discrete.eq_of_hom k.snd)
        { fst := eqToHom (congrArg (fun f => ULift.up (Discrete.mk (f.down.as ≫ g₁))) hsnd)
          snd := k.snd
          w := thinDiag b _ _ _ _ }
      map_id := fun _ => thinRHS b _ _ _ _
      map_comp := fun _ _ => thinRHS b _ _ _ _ }
  let v : TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) :=
    { app := fun b => (vApp b.as).toCatHom
      naturality := fun {a b} u => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun z => CategoricalPullback.mkIso
          (eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            change (u.as.unop ≫ z.snd.down.as) ≫ g₁ = u.as.unop ≫ z.snd.down.as ≫ g₁
            exact Category.assoc _ _ _))
          (Iso.refl _)
          (thinDiag b.as _ _ _ _))
        (fun _ => thinRHS b.as _ _ _ _)
      naturality_naturality := by intros; ext z; exact thinRHS _ _ _ _ _
      naturality_id := by intros; ext z; exact thinRHS _ _ _ _ _
      naturality_comp := by intros; ext z; exact thinRHS _ _ _ _ _ }
  have rhs_eq_g : ∀ (b : Scheme.{u}ᵒᵖ)
      (r : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).obj ⟨b⟩),
      r.fst.down.as = r.snd.down.as ≫ g₁ ∧ r.fst.down.as = r.snd.down.as ≫ g₂ := by
    intro b r
    have hdiag : r.fst.down.as ≫ pullback.diagonal φ = r.snd.down.as ≫ g :=
      hom_eq (yoneda.obj (pullback φ φ)) r.iso.hom
    constructor
    · have h1 := congrArg (· ≫ pullback.fst φ φ) hdiag
      simpa [g] using h1
    · have h2 := congrArg (· ≫ pullback.snd φ φ) hdiag
      simpa [g] using h2
  let wObj (b : Scheme.{u}ᵒᵖ)
      (r : (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).obj ⟨b⟩) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩ :=
    have h12 : r.snd.down.as ≫ g₁ = r.snd.down.as ≫ g₂ :=
      (rhs_eq_g b r).1.symm.trans (rhs_eq_g b r).2
    have hα_ex : ∃ α : ((t.app ⟨b⟩).toFunctor.obj r.snd).fst ≅
        ((t.app ⟨b⟩).toFunctor.obj r.snd).snd,
        (p.left.app ⟨b⟩).toFunctor.map α.hom = ((t.app ⟨b⟩).toFunctor.obj r.snd).iso.hom :=
      (hiff b r.snd).mpr h12
    let α := Classical.choose hα_ex
    { fst := ((t.app ⟨b⟩).toFunctor.obj r.snd).fst
      snd := r.snd
      iso := CategoricalPullback.mkIso
        (eA_iso b ((t.app ⟨b⟩).toFunctor.obj r.snd).fst)
        (eB_iso b ((t.app ⟨b⟩).toFunctor.obj r.snd).fst ≪≫ α)
        (by
          simp only [Iso.trans_hom, CategoryTheory.Functor.map_comp, ← Category.assoc]
          rw [← hcompat_app b ((t.app ⟨b⟩).toFunctor.obj r.snd).fst, Classical.choose_spec hα_ex]) }
  let wApp (b : Scheme.{u}ᵒᵖ) :
      (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))).obj ⟨b⟩ ⥤
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t).obj ⟨b⟩ :=
    { obj := wObj b
      map := fun {r₁ r₂} k =>
        have hsnd : r₁.snd = r₂.snd := by
          rcases r₁ with ⟨_, ⟨⟨f₁⟩⟩, _⟩
          rcases r₂ with ⟨_, ⟨⟨f₂⟩⟩, _⟩
          exact congrArg (fun x => ULift.up (Discrete.mk x)) (Discrete.eq_of_hom k.snd)
        (lhs_iso_of_snd_eq b (wObj b r₁) (wObj b r₂) hsnd).hom
      map_id := fun _ => thinLHS b _ _ _ _
      map_comp := fun _ _ => thinLHS b _ _ _ _ }
  let w : TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g)) ⟶
      TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t :=
    { app := fun b => (wApp b.as).toCatHom
      naturality := fun {a b} u => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun r => lhs_iso_of_snd_eq b.as _ _ rfl)
        (fun _ => thinLHS b.as _ _ _ _)
      naturality_naturality := by intros; ext r; exact thinLHS _ _ _ _ _
      naturality_id := by intros; ext r; exact thinLHS _ _ _ _ _
      naturality_comp := by intros; ext r; exact thinLHS _ _ _ _ _ }
  let η : 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u} δ' t) ≅ v ≫ w :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun z => lhs_iso_of_snd_eq b.as z ((wApp b.as).obj ((vApp b.as).obj z)) rfl)
        (fun _ => thinLHS b.as _ _ _ _))
      (fun _ => by ext z; exact thinLHS _ _ _ _ _)
  let ε : w ≫ v ≅ 𝟙 (TauCeti.Stack.twoFiberProduct.{u + 1, u}
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map (pullback.diagonal φ)))
        (Pseudofunctor.ofPresheafMap.{u + 1} (yoneda.map g))) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
        (fun r => CategoricalPullback.mkIso
          (eqToIso (by
            apply ULift.ext
            apply Discrete.ext
            exact (rhs_eq_g b.as r).1.symm))
          (Iso.refl _)
          (thinDiag b.as _ _ _ _))
        (fun _ => thinRHS b.as _ _ _ _))
      (fun _ => by ext r; exact thinRHS _ _ _ _ _)
  refine ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε, ⟨?_⟩⟩
  -- `v` keeps the `h_T`-component of every object and morphism, so it lies over `h_T` on the nose
  exact Pseudofunctor.StrongTrans.isoMk
    (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
      (fun z => Iso.refl _)
      (fun _ => thinT b.as _ _ _ _))
    (fun _ => by ext z; exact thinT _ _ _ _ _)

end HodgeAtoms.Stack
