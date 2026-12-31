module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import TauCeti.CategoryTheory.Bicategory.Adjunction.Basic
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A morphism of stacks that is representable with finite base changes classifies
isomorphisms lifting its comparison isomorphism by equality of two sections of a finite
scheme morphism. This is the `StackInGroupoids.Hom`-general form of the former private
lemma in `canonical_diagonal`; its proof never used the base-scheme or `StackOver`
structure, only the underlying stack morphism. -/
@[blueprint "normalization_morphism_proper.finite_separated.representable.finite_sections_classify_lifts"]
theorem finite_sections_classify_lifts {X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom X Y)
    (hp : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q)
      p)
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p p) :
    ∃ (U : Scheme.{u}) (φ : U ⟶ T) (_hφ : IsFinite φ) (g₁ g₂ : T ⟶ U),
      g₁ ≫ φ = 𝟙 T ∧ g₂ ≫ φ = 𝟙 T ∧
      (∀ (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
        (∃ α : ((t.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).snd,
          (p.app ⟨b⟩).toFunctor.map α.hom = ((t.app ⟨b⟩).toFunctor.obj f).iso.hom) ↔
          f.down.as ≫ g₁ = f.down.as ≫ g₂) ∧
      (∀ (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
        (α₁ α₂ : ((t.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).snd),
        (p.app ⟨b⟩).toFunctor.map α₁.hom = ((t.app ⟨b⟩).toFunctor.obj f).iso.hom →
        (p.app ⟨b⟩).toFunctor.map α₂.hom = ((t.app ⟨b⟩).toFunctor.obj f).iso.hom →
        α₁.hom = α₂.hom) := by
  let t₁ := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p
  let t₂ := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p
  let y := t₁ ≫ p
  obtain ⟨R, U, T', φ', hφ', ⟨isoArr⟩⟩ := hp.2.2 T y
  let eU : yoneda.obj U ≅ R.space := Arrow.leftFunc.mapIso isoArr
  let eT_yo : yoneda.obj T' ≅ yoneda.obj T := Arrow.rightFunc.mapIso isoArr
  let eT : T' ≅ T := yoneda.preimageIso eT_yo
  let φ : U ⟶ T := φ' ≫ eT.hom
  have hφ : IsFinite φ := by
    have : IsFinite φ' := hφ'
    infer_instance
  have heU_base : eU.hom ≫ R.toBase = yoneda.map φ := by
    calc eU.hom ≫ R.toBase
        = yoneda.map φ' ≫ eT_yo.hom := isoArr.hom.w
      _ = yoneda.map φ' ≫ yoneda.map eT.hom := by simp [eT]
      _ = yoneda.map φ := by rw [← CategoryTheory.Functor.map_comp]
  let eU_ps : Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
      (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) := by
    let mapHom : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eU.hom
    let mapInv : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U) :=
      CategoryTheory.Pseudofunctor.ofPresheafMap eU.inv
    let unit : 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U)) ≅ mapHom ≫ mapInv :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eU.inv.app b.as (eU.hom.app b.as s.down.as) = s.down.as := by simp
            exact h.symm)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by
          ext s
          exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    let counit : mapInv ≫ mapHom ≅ 𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      Pseudofunctor.StrongTrans.isoMk
        (fun b => Cat.Hom.isoMk <| NatIso.ofComponents
          (fun s => eqToIso (congrArg (fun r => ULift.up (Discrete.mk r)) (by
            have h : eU.hom.app b.as (eU.inv.app b.as s.down.as) = s.down.as := by simp
            exact h)))
          (fun _ => Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _))
        (fun _ => by
          ext s
          exact Subsingleton.elim (α := (_ : Discrete _) ⟶ (_ : Discrete _)) _ _)
    exact Bicategory.Equivalence.mkOfAdjointifyCounit unit counit
  let E : Bicategory.Equivalence (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj U))
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} p y) := eU_ps.trans R.bicategoricalEquivalence
  have hE_toBase : homOfStrongTrans (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) =
      yoneda.map φ := by
    have h1 : E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y ≅
        eU_ps.hom ≫ (R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) :=
      α_ eU_ps.hom R.bicategoricalEquivalence.hom (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)
    have h2 : eU_ps.hom ≫
        (R.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) ≅
        eU_ps.hom ≫ CategoryTheory.Pseudofunctor.ofPresheafMap R.toBase :=
      Bicategory.whiskerLeftIso eU_ps.hom R.bicategoricalEquivalenceToBase
    have h3 : homOfStrongTrans (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) =
        homOfStrongTrans
          (eU_ps.hom ≫ CategoryTheory.Pseudofunctor.ofPresheafMap R.toBase) :=
      homOfStrongTrans_functorial.2.2 (h1 ≪≫ h2)
    exact h3.trans ((homOfStrongTrans_functorial.2.1 eU_ps.hom
      (CategoryTheory.Pseudofunctor.ofPresheafMap R.toBase)).trans heU_base)
  have hs₁_ex : ∃ (s₁ : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p y)
      (e₁A : s₁ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p y ≅ t₁)
      (e₁B : s₁ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y ≅ 𝟙 _),
      e₁A.hom ▷ p ≫ (λ_ y).inv =
        (α_ s₁ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p y) p).hom ≫
          s₁ ◁ (twoFibreProductComm.{u, u + 1} p y).hom ≫
            (α_ s₁ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) y).inv ≫ e₁B.hom ▷ y := by
    exact (twoFibreProduct_universal p y (schemeStack T).toSchPseudofunctor).1
      t₁ (𝟙 _) (λ_ y).symm
  obtain ⟨s₁, e₁A, e₁B, hcompat₁⟩ := hs₁_ex
  let θt : t₁ ≫ p ≅ t₂ ≫ p :=
    α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p p) p ≪≫
      Bicategory.whiskerLeftIso t (twoFibreProductComm.{u, u + 1} p p) ≪≫
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p p) p).symm
  have hs₂_ex : ∃ (s₂ : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} p y)
      (e₂A : s₂ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p y ≅ t₂)
      (e₂B : s₂ ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y ≅ 𝟙 _),
      e₂A.hom ▷ p ≫ (θt.symm ≪≫ (λ_ y).symm).hom =
        (α_ s₂ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p y) p).hom ≫
          s₂ ◁ (twoFibreProductComm.{u, u + 1} p y).hom ≫
            (α_ s₂ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) y).inv ≫ e₂B.hom ▷ y := by
    exact (twoFibreProduct_universal p y (schemeStack T).toSchPseudofunctor).1
      t₂ (𝟙 _) (θt.symm ≪≫ (λ_ y).symm)
  obtain ⟨s₂, e₂A, e₂B, hcompat₂⟩ := hs₂_ex
  let g₁ : T ⟶ U := yoneda.preimage (homOfStrongTrans (s₁ ≫ E.inv))
  let g₂ : T ⟶ U := yoneda.preimage (homOfStrongTrans (s₂ ≫ E.inv))
  have hg₁ : g₁ ≫ φ = 𝟙 T := by
    have hcomp : (s₁ ≫ E.inv) ≫ (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) ≅
        𝟙 (schemeStack T).toSchPseudofunctor :=
      (α_ s₁ E.inv _).trans <|
        (Bicategory.whiskerLeftIso s₁ (α_ E.inv E.hom _).symm).trans <|
          (Bicategory.whiskerLeftIso s₁ (Bicategory.whiskerRightIso E.counit _)).trans <|
            (Bicategory.whiskerLeftIso s₁ (λ_ _)).trans e₁B
    apply yoneda.map_injective
    calc yoneda.map (g₁ ≫ φ)
        = yoneda.map g₁ ≫ yoneda.map φ := CategoryTheory.Functor.map_comp _ _ _
      _ = homOfStrongTrans (s₁ ≫ E.inv) ≫
            homOfStrongTrans (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) := by
          rw [yoneda.map_preimage, ← hE_toBase]
      _ = homOfStrongTrans
            ((s₁ ≫ E.inv) ≫ (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)) :=
          (homOfStrongTrans_functorial.2.1 (s₁ ≫ E.inv)
            (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)).symm
      _ = homOfStrongTrans (𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T))) :=
          homOfStrongTrans_functorial.2.2 hcomp
      _ = 𝟙 (yoneda.obj T) := homOfStrongTrans_functorial.1 _
      _ = yoneda.map (𝟙 T) := (CategoryTheory.Functor.map_id _ _).symm
  have hg₂ : g₂ ≫ φ = 𝟙 T := by
    have hcomp : (s₂ ≫ E.inv) ≫ (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) ≅
        𝟙 (schemeStack T).toSchPseudofunctor :=
      (α_ s₂ E.inv _).trans <|
        (Bicategory.whiskerLeftIso s₂ (α_ E.inv E.hom _).symm).trans <|
          (Bicategory.whiskerLeftIso s₂ (Bicategory.whiskerRightIso E.counit _)).trans <|
            (Bicategory.whiskerLeftIso s₂ (λ_ _)).trans e₂B
    apply yoneda.map_injective
    calc yoneda.map (g₂ ≫ φ)
        = yoneda.map g₂ ≫ yoneda.map φ := CategoryTheory.Functor.map_comp _ _ _
      _ = homOfStrongTrans (s₂ ≫ E.inv) ≫
            homOfStrongTrans (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y) := by
          rw [yoneda.map_preimage, ← hE_toBase]
      _ = homOfStrongTrans
            ((s₂ ≫ E.inv) ≫ (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)) :=
          (homOfStrongTrans_functorial.2.1 (s₂ ≫ E.inv)
            (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p y)).symm
      _ = homOfStrongTrans (𝟙 (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T))) :=
          homOfStrongTrans_functorial.2.2 hcomp
      _ = 𝟙 (yoneda.obj T) := homOfStrongTrans_functorial.1 _
      _ = yoneda.map (𝟙 T) := (CategoryTheory.Functor.map_id _ _).symm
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
  let e₁A_iso (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      ((s₁.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).fst :=
    { hom := (e₁A.hom.as.app ⟨b⟩).toNatTrans.app f
      inv := (e₁A.inv.as.app ⟨b⟩).toNatTrans.app f
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₁A.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₁A.inv_hom_id }
  let e₁B_iso (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      ((s₁.app ⟨b⟩).toFunctor.obj f).snd ≅ f :=
    { hom := (e₁B.hom.as.app ⟨b⟩).toNatTrans.app f
      inv := (e₁B.inv.as.app ⟨b⟩).toNatTrans.app f
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₁B.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₁B.inv_hom_id }
  let e₂A_iso (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      ((s₂.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).snd :=
    { hom := (e₂A.hom.as.app ⟨b⟩).toNatTrans.app f
      inv := (e₂A.inv.as.app ⟨b⟩).toNatTrans.app f
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₂A.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₂A.inv_hom_id }
  let e₂B_iso (b : Scheme.{u}ᵒᵖ) (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩) :
      ((s₂.app ⟨b⟩).toFunctor.obj f).snd ≅ f :=
    { hom := (e₂B.hom.as.app ⟨b⟩).toNatTrans.app f
      inv := (e₂B.inv.as.app ⟨b⟩).toNatTrans.app f
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₂B.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) e₂B.inv_hom_id }
  let counit_iso (b : Scheme.{u}ᵒᵖ) (z : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p y).obj ⟨b⟩) :
      (E.hom.app ⟨b⟩).toFunctor.obj ((E.inv.app ⟨b⟩).toFunctor.obj z) ≅ z :=
    { hom := (E.counit.hom.as.app ⟨b⟩).toNatTrans.app z
      inv := (E.counit.inv.as.app ⟨b⟩).toNatTrans.app z
      hom_inv_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app z) E.counit.hom_inv_id
      inv_hom_id := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app z) E.counit.inv_hom_id }
  have thinP : ∀ (b : Scheme.{u}ᵒᵖ)
      (z₁ z₂ : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p y).obj ⟨b⟩) (k l : z₁ ⟶ z₂), k = l := by
    intro b z₁ z₂ k l
    have hmap : ((E.inv ≫ E.hom).app ⟨b⟩).toFunctor.map k =
        ((E.inv ≫ E.hom).app ⟨b⟩).toFunctor.map l :=
      congrArg (E.hom.app ⟨b⟩).toFunctor.map (thinU b _ _ _ _)
    have hnat_k : ((E.inv ≫ E.hom).app ⟨b⟩).toFunctor.map k ≫ (counit_iso b z₂).hom =
        (counit_iso b z₁).hom ≫ k :=
      (E.counit.hom.as.app ⟨b⟩).toNatTrans.naturality k
    have hnat_l : ((E.inv ≫ E.hom).app ⟨b⟩).toFunctor.map l ≫ (counit_iso b z₂).hom =
        (counit_iso b z₁).hom ≫ l :=
      (E.counit.hom.as.app ⟨b⟩).toNatTrans.naturality l
    have heq : (counit_iso b z₁).hom ≫ k = (counit_iso b z₁).hom ≫ l :=
      hnat_k.symm.trans ((congrArg (· ≫ (counit_iso b z₂).hom) hmap).trans hnat_l)
    exact ((counit_iso b z₁).cancel_iso_hom_left k l).mp heq
  have hcompat₁_app : ∀ (b : Scheme.{u}ᵒᵖ)
      (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      (p.app ⟨b⟩).toFunctor.map (e₁A_iso b f).hom =
        ((s₁.app ⟨b⟩).toFunctor.obj f).iso.hom ≫ (y.app ⟨b⟩).toFunctor.map (e₁B_iso b f).hom := by
    intro b f
    have h := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) hcompat₁
    change (p.app ⟨b⟩).toFunctor.map (e₁A_iso b f).hom ≫ 𝟙 _ =
      𝟙 _ ≫ ((s₁.app ⟨b⟩).toFunctor.obj f).iso.hom ≫ 𝟙 _ ≫
        (y.app ⟨b⟩).toFunctor.map (e₁B_iso b f).hom at h
    simpa only [Category.id_comp, Category.comp_id] using h
  have hcompat₂_app : ∀ (b : Scheme.{u}ᵒᵖ)
      (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩),
      (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).hom ≫ ((t.app ⟨b⟩).toFunctor.obj f).iso.inv =
        ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom ≫ (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom := by
    intro b f
    have h := congrArg (fun τ => (τ.as.app ⟨b⟩).toNatTrans.app f) hcompat₂
    change (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).hom ≫
        ((𝟙 _ ≫ ((t.app ⟨b⟩).toFunctor.obj f).iso.inv) ≫ 𝟙 _) ≫ 𝟙 _ =
      𝟙 _ ≫ ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom ≫ 𝟙 _ ≫
        (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom at h
    simpa only [Category.id_comp, Category.comp_id] using h
  let gammaOfAlpha : ∀ (b : Scheme.{u}ᵒᵖ)
      (f : (schemeStack T).toSchPseudofunctor.obj ⟨b⟩)
      (α : ((t.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).snd),
      (p.app ⟨b⟩).toFunctor.map α.hom = ((t.app ⟨b⟩).toFunctor.obj f).iso.hom →
      ((s₁.app ⟨b⟩).toFunctor.obj f ≅ (s₂.app ⟨b⟩).toFunctor.obj f) := by
    intro b f α hα
    refine CategoricalPullback.mkIso
      (e₁A_iso b f ≪≫ α ≪≫ (e₂A_iso b f).symm)
      (e₁B_iso b f ≪≫ (e₂B_iso b f).symm) ?_
    have h2 : ((t.app ⟨b⟩).toFunctor.obj f).iso.inv ≫ (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).inv =
        (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).inv ≫ ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom := by
      have hc := hcompat₂_app b f
      calc ((t.app ⟨b⟩).toFunctor.obj f).iso.inv ≫ (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).inv
          = ((p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).inv ≫
              (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).hom) ≫
              ((t.app ⟨b⟩).toFunctor.obj f).iso.inv ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).inv := by
            erw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
              CategoryTheory.Functor.map_id, Category.id_comp]
        _ = (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).inv ≫
              ((p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).hom ≫
                ((t.app ⟨b⟩).toFunctor.obj f).iso.inv) ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).inv := by
            erw [Category.assoc, Category.assoc]
        _ = (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).inv ≫
              (((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom ≫
                (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom) ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).inv := by
            rw [hc]; rfl
        _ = (p.app ⟨b⟩).toFunctor.map (e₂A_iso b f).inv ≫
              ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom := by
            rw [Category.assoc, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
              CategoryTheory.Functor.map_id, Category.comp_id]
    simp only [Iso.trans_hom, Iso.symm_hom, CategoryTheory.Functor.map_comp, Category.assoc]
    rw [hcompat₁_app b f, hα, ← h2]
    erw [Iso.hom_inv_id_assoc, Category.assoc]
    rfl
  refine ⟨U, φ, hφ, g₁, g₂, hg₁, hg₂, ?_, ?_⟩
  · intro b f
    constructor
    · rintro ⟨α, hα⟩
      let γ := gammaOfAlpha b f α hα
      have hEq := hom_eq (yoneda.obj U) ((E.inv.app ⟨b⟩).toFunctor.map γ.hom)
      have hg₁_app : (yoneda.map g₁).app b f.down.as =
          (homOfStrongTrans (s₁ ≫ E.inv)).app b f.down.as := by
        rw [yoneda.map_preimage]
      have hg₂_app : (yoneda.map g₂).app b f.down.as =
          (homOfStrongTrans (s₂ ≫ E.inv)).app b f.down.as := by
        rw [yoneda.map_preimage]
      calc f.down.as ≫ g₁
          = (yoneda.map g₁).app b f.down.as := rfl
        _ = (homOfStrongTrans (s₁ ≫ E.inv)).app b f.down.as := hg₁_app
        _ = (homOfStrongTrans (s₂ ≫ E.inv)).app b f.down.as := hEq
        _ = (yoneda.map g₂).app b f.down.as := hg₂_app.symm
        _ = f.down.as ≫ g₂ := rfl
    · intro h12
      have hEinv : ((s₁ ≫ E.inv).app ⟨b⟩).toFunctor.obj f =
          ((s₂ ≫ E.inv).app ⟨b⟩).toFunctor.obj f := by
        apply ULift.ext
        apply Discrete.ext
        have hg₁_app : (yoneda.map g₁).app b f.down.as =
            (homOfStrongTrans (s₁ ≫ E.inv)).app b f.down.as := by
          rw [yoneda.map_preimage]
        have hg₂_app : (yoneda.map g₂).app b f.down.as =
            (homOfStrongTrans (s₂ ≫ E.inv)).app b f.down.as := by
          rw [yoneda.map_preimage]
        exact hg₁_app.symm.trans (h12.trans hg₂_app)
      let γ : (s₁.app ⟨b⟩).toFunctor.obj f ≅ (s₂.app ⟨b⟩).toFunctor.obj f :=
        (counit_iso b ((s₁.app ⟨b⟩).toFunctor.obj f)).symm ≪≫
          (E.hom.app ⟨b⟩).toFunctor.mapIso (eqToIso hEinv) ≪≫
            counit_iso b ((s₂.app ⟨b⟩).toFunctor.obj f)
      let α : ((t.app ⟨b⟩).toFunctor.obj f).fst ≅ ((t.app ⟨b⟩).toFunctor.obj f).snd :=
        (e₁A_iso b f).symm ≪≫ (CategoricalPullback.π₁ _ _).mapIso γ ≪≫ e₂A_iso b f
      refine ⟨α, ?_⟩
      have hγsnd : γ.hom.snd = (e₁B_iso b f).hom ≫ (e₂B_iso b f).inv :=
        thinT b _ _ _ _
      have hw : (p.app ⟨b⟩).toFunctor.map γ.hom.fst ≫
            ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom ≫
            (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom =
          ((s₁.app ⟨b⟩).toFunctor.obj f).iso.hom ≫
            (y.app ⟨b⟩).toFunctor.map (e₁B_iso b f).hom := by
        calc (p.app ⟨b⟩).toFunctor.map γ.hom.fst ≫
              ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom
            = ((p.app ⟨b⟩).toFunctor.map γ.hom.fst ≫
                ((s₂.app ⟨b⟩).toFunctor.obj f).iso.hom) ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom := (Category.assoc _ _ _).symm
          _ = (((s₁.app ⟨b⟩).toFunctor.obj f).iso.hom ≫ (y.app ⟨b⟩).toFunctor.map γ.hom.snd) ≫
              (y.app ⟨b⟩).toFunctor.map (e₂B_iso b f).hom := by erw [γ.hom.w]
          _ = ((s₁.app ⟨b⟩).toFunctor.obj f).iso.hom ≫
              (y.app ⟨b⟩).toFunctor.map (e₁B_iso b f).hom := by
              rw [Category.assoc, hγsnd, CategoryTheory.Functor.map_comp, Category.assoc,
                ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
                Category.comp_id]
      have hinv : (p.app ⟨b⟩).toFunctor.map α.hom ≫
          ((t.app ⟨b⟩).toFunctor.obj f).iso.inv = 𝟙 _ := by
        change (p.app ⟨b⟩).toFunctor.map ((e₁A_iso b f).inv ≫ γ.hom.fst ≫ (e₂A_iso b f).hom) ≫
            ((t.app ⟨b⟩).toFunctor.obj f).iso.inv = 𝟙 _
        simp only [CategoryTheory.Functor.map_comp, Category.assoc]
        rw [hcompat₂_app b f]
        erw [hw]
        rw [← hcompat₁_app b f, ← CategoryTheory.Functor.map_comp,
          Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      calc (p.app ⟨b⟩).toFunctor.map α.hom
          = ((p.app ⟨b⟩).toFunctor.map α.hom ≫
              ((t.app ⟨b⟩).toFunctor.obj f).iso.inv) ≫ ((t.app ⟨b⟩).toFunctor.obj f).iso.hom := by
            rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
        _ = ((t.app ⟨b⟩).toFunctor.obj f).iso.hom := by rw [hinv, Category.id_comp]
  · intro b f α₁ α₂ h₁ h₂
    have hγ := thinP b _ _ (gammaOfAlpha b f α₁ h₁).hom (gammaOfAlpha b f α₂ h₂).hom
    have hfst := congrArg CategoricalPullback.Hom.fst hγ
    change (e₁A_iso b f).hom ≫ α₁.hom ≫ (e₂A_iso b f).inv =
      (e₁A_iso b f).hom ≫ α₂.hom ≫ (e₂A_iso b f).inv at hfst
    exact (Iso.cancel_iso_inv_right α₁.hom α₂.hom (e₂A_iso b f)).mp
      (((e₁A_iso b f).cancel_iso_hom_left _ _).mp hfst)

end HodgeAtoms.Stack
