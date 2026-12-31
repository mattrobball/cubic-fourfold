module

public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import TauCeti.CategoryTheory.Sites.Descent.Discrete
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProduct_universal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Transport the bicategorical equivalence of a space representation `R` along an equality
`X = ⟨R.space, R.isAlgebraicSpace⟩` identifying `r` with `R.bicategoricalEquivalence.hom`. -/
theorem spaceRep_exists_bicategoricalEquivalence
    {E Base : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    {T : Scheme.{u}}
    (g : StackInGroupoids.Hom (schemeStack T) Base)
    (R : SpaceRep f g) (X : AlgSpace.{u})
    (hX : X = ⟨R.space, R.isAlgebraicSpace⟩)
    (r : StackInGroupoids.Hom (ofAlgSpace X) (twoFibreProductStack f g))
    (hr : r = (by
      have h : (ofAlgSpace X).toSchPseudofunctor =
          CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
        cases hX
        rfl
      exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
        Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct f g))
        R.bicategoricalEquivalence.hom h.symm)) :
    ∃ e : Bicategory.Equivalence (ofAlgSpace X).toSchPseudofunctor
      (twoFibreProductStack f g).toSchPseudofunctor, r = e.hom := by
  cases hX
  exact ⟨R.bicategoricalEquivalence, hr⟩

/-- Abstract bicategorical pasting identity for a 2-fibre-product base-change morphism:
transporting the 2-universal property equation of a lift `L` across a 2-isomorphism
`γL : cS ≫ r₂ ≅ L` yields the base-change pasting equation for the induced projection cells
`ecE` and `ecT`. -/
theorem bicategory_twoFibreProductBaseChange_paste
    {𝓑 : Type (u + 2)} [Bicategory 𝓑]
    {X₁ X₂ P₁ P₂ E Base T₁ T₂ : 𝓑}
    {cS : X₁ ⟶ X₂} {r₁ : X₁ ⟶ P₁} {r₂ : X₂ ⟶ P₂} {L : X₁ ⟶ P₂}
    {rP₁ : P₁ ⟶ E} {πP₁ : P₁ ⟶ T₁} {rP₂ : P₂ ⟶ E} {πP₂ : P₂ ⟶ T₂}
    {f : E ⟶ Base} {g₁ : T₁ ⟶ Base} {g₂ : T₂ ⟶ Base} {sa : T₁ ⟶ T₂}
    (comm₁ : rP₁ ≫ f ≅ πP₁ ≫ g₁)
    (comm₂ : rP₂ ≫ f ≅ πP₂ ≫ g₂)
    (α : sa ≫ g₂ ≅ g₁)
    (γL : cS ≫ r₂ ≅ L)
    (eA : L ≫ rP₂ ≅ r₁ ≫ rP₁)
    (eB : L ≫ πP₂ ≅ (r₁ ≫ πP₁) ≫ sa)
    (hL : eA.hom ▷ f ≫
        ((α_ r₁ rP₁ f) ≪≫ Bicategory.whiskerLeftIso r₁ comm₁ ≪≫
          (α_ r₁ πP₁ g₁).symm ≪≫ Bicategory.whiskerLeftIso (r₁ ≫ πP₁) α.symm ≪≫
          (α_ (r₁ ≫ πP₁) sa g₂).symm).hom =
      (α_ L rP₂ f).hom ≫ L ◁ comm₂.hom ≫ (α_ L πP₂ g₂).inv ≫ eB.hom ▷ g₂) :
    (Bicategory.whiskerRightIso ((α_ cS r₂ rP₂).symm ≪≫
          Bicategory.whiskerRightIso γL rP₂ ≪≫ eA) f ≪≫
        α_ r₁ rP₁ f ≪≫ Bicategory.whiskerLeftIso r₁ comm₁ ≪≫
        (α_ r₁ πP₁ g₁).symm).hom =
      (α_ cS (r₂ ≫ rP₂) f ≪≫ Bicategory.whiskerLeftIso cS (α_ r₂ rP₂ f) ≪≫
        Bicategory.whiskerLeftIso cS (Bicategory.whiskerLeftIso r₂ comm₂) ≪≫
        Bicategory.whiskerLeftIso cS (α_ r₂ πP₂ g₂).symm ≪≫
        (α_ cS (r₂ ≫ πP₂) g₂).symm ≪≫
        Bicategory.whiskerRightIso ((α_ cS r₂ πP₂).symm ≪≫
          Bicategory.whiskerRightIso γL πP₂ ≪≫ eB) g₂ ≪≫
        α_ (r₁ ≫ πP₁) sa g₂ ≪≫ Bicategory.whiskerLeftIso (r₁ ≫ πP₁) α).hom := by
  have hstep1 :
      (α_ cS (r₂ ≫ rP₂) f).hom ≫ cS ◁ (α_ r₂ rP₂ f).hom ≫
          cS ◁ (r₂ ◁ comm₂.hom) ≫ cS ◁ (α_ r₂ πP₂ g₂).inv ≫
          (α_ cS (r₂ ≫ πP₂) g₂).inv ≫ (α_ cS r₂ πP₂).inv ▷ g₂ =
        (α_ cS r₂ rP₂).inv ▷ f ≫ (α_ (cS ≫ r₂) rP₂ f).hom ≫
          (cS ≫ r₂) ◁ comm₂.hom ≫ (α_ (cS ≫ r₂) πP₂ g₂).inv := by
    bicategory
  have hstep2 :
      (α_ (cS ≫ r₂) rP₂ f).hom ≫ (cS ≫ r₂) ◁ comm₂.hom ≫
          (α_ (cS ≫ r₂) πP₂ g₂).inv ≫ (γL.hom ▷ πP₂) ▷ g₂ =
        (γL.hom ▷ rP₂) ▷ f ≫ (α_ L rP₂ f).hom ≫
          L ◁ comm₂.hom ≫ (α_ L πP₂ g₂).inv := by
    calc (α_ (cS ≫ r₂) rP₂ f).hom ≫ (cS ≫ r₂) ◁ comm₂.hom ≫
            (α_ (cS ≫ r₂) πP₂ g₂).inv ≫ (γL.hom ▷ πP₂) ▷ g₂
        = (α_ (cS ≫ r₂) rP₂ f).hom ≫ (cS ≫ r₂) ◁ comm₂.hom ≫
            γL.hom ▷ (πP₂ ≫ g₂) ≫ (α_ L πP₂ g₂).inv := by
          simp only [Bicategory.associator_inv_naturality_left]
      _ = (α_ (cS ≫ r₂) rP₂ f).hom ≫ γL.hom ▷ (rP₂ ≫ f) ≫
            L ◁ comm₂.hom ≫ (α_ L πP₂ g₂).inv := by
          rw [← Bicategory.whisker_exchange_assoc]
      _ = (γL.hom ▷ rP₂) ▷ f ≫ (α_ L rP₂ f).hom ≫
            L ◁ comm₂.hom ≫ (α_ L πP₂ g₂).inv := by
          rw [← Bicategory.associator_naturality_left_assoc]
  simp only [Iso.trans_hom, Iso.symm_hom, Bicategory.whiskerLeftIso_hom,
    Bicategory.whiskerRightIso_hom, Bicategory.comp_whiskerRight, Category.assoc] at hL ⊢
  rw [reassoc_of% hstep1, reassoc_of% hstep2, ← reassoc_of% hL]
  simp only [Iso.inv_hom_id_assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id,
    Bicategory.whiskerLeft_id, Category.comp_id]

/-- Given algebraic-space models `X₁` and `X₂` of the 2-fibre products `E ×_Base T₁` and
`E ×_Base T₂` over a morphism of schemes `a : T₁ ⟶ T₂` and a 2-isomorphism
`α : (schemeStackMap a).vcomp g₂ ≅ g₁`, where `r₂ : ofAlgSpace X₂ ⟶ E ×_Base T₂` is a
bicategorical equivalence, there exist a morphism of algebraic spaces `c : X₁ ⟶ X₂` over `a`
and a 2-isomorphism `ecE` on the `E`-projection satisfying the 2-fibre-product base-change
pasting equation. -/
theorem twoFibreProductSpaceBaseChange_exists
    {E Base : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    {T₁ T₂ : Scheme.{u}}
    (g₁ : StackInGroupoids.Hom (schemeStack T₁) Base)
    (g₂ : StackInGroupoids.Hom (schemeStack T₂) Base)
    (a : T₁ ⟶ T₂)
    (α : Cell(schemeStack T₁, Base; (schemeStackMap a).vcomp g₂, g₁))
    {X₁ X₂ : AlgSpace.{u}}
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (r₁ : StackInGroupoids.Hom (ofAlgSpace X₁) (twoFibreProductStack f g₁))
    (r₂ : StackInGroupoids.Hom (ofAlgSpace X₂) (twoFibreProductStack f g₂))
    (e₂ : Bicategory.Equivalence (ofAlgSpace X₂).toSchPseudofunctor
      (twoFibreProductStack f g₂).toSchPseudofunctor)
    (hr₂ : r₂ = e₂.hom)
    (eπ₁ : Cell(ofAlgSpace X₁, schemeStack T₁;
      r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁),
      algebraicSpaceStackMap π₁))
    (eπ₂ : Cell(ofAlgSpace X₂, schemeStack T₂;
      r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂),
      algebraicSpaceStackMap π₂)) :
    ∃ (c : X₁ ⟶ X₂)
      (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a)
      (ecE : Cell(ofAlgSpace X₁, E;
        (algebraicSpaceStackMap c).vcomp
          (r₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂)),
        r₁.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁))),
      let rP₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁
      let πP₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁
      let rP₂ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂
      let πP₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂
      let cS := algebraicSpaceStackMap c
      let ecT : Cell(ofAlgSpace X₁, schemeStack T₂;
          cS.vcomp (r₂.vcomp πP₂), (r₁.vcomp πP₁).vcomp (schemeStackMap a)) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS eπ₂ ≪≫
          (CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom π₂.hom).symm ≪≫
          eqToIso (congrArg algebraicSpaceStackMap hcπ) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp π₁.hom (AlgSpace.ofScheme.map a).hom ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁.symm (schemeStackMap a)
      let lhs : Cell(ofAlgSpace X₁, Base;
          (cS.vcomp (r₂.vcomp rP₂)).vcomp f, (r₁.vcomp πP₁).vcomp g₁) :=
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ecE f ≪≫
          Pseudofunctor.StrongTrans.associator r₁ rP₁ f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁
            (twoFibreProductComm.{u, u + 1} f g₁) ≪≫
          (Pseudofunctor.StrongTrans.associator r₁ πP₁ g₁).symm
      let rhs : Cell(ofAlgSpace X₁, Base;
          (cS.vcomp (r₂.vcomp rP₂)).vcomp f, (r₁.vcomp πP₁).vcomp g₁) :=
        Pseudofunctor.StrongTrans.associator cS (r₂.vcomp rP₂) f ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
            (Pseudofunctor.StrongTrans.associator r₂ rP₂ f) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
            (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂
              (twoFibreProductComm.{u, u + 1} f g₂)) ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
            (Pseudofunctor.StrongTrans.associator r₂ πP₂ g₂).symm ≪≫
          (Pseudofunctor.StrongTrans.associator cS (r₂.vcomp πP₂) g₂).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ecT g₂ ≪≫
          Pseudofunctor.StrongTrans.associator (r₁.vcomp πP₁) (schemeStackMap a) g₂ ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r₁.vcomp πP₁) α
      lhs.hom = rhs.hom := by
  subst hr₂
  let f' : E.toSchPseudofunctor ⟶ Base.toSchPseudofunctor := f
  let g₁' : (schemeStack T₁).toSchPseudofunctor ⟶ Base.toSchPseudofunctor := g₁
  let g₂' : (schemeStack T₂).toSchPseudofunctor ⟶ Base.toSchPseudofunctor := g₂
  let sa : (schemeStack T₁).toSchPseudofunctor ⟶ (schemeStack T₂).toSchPseudofunctor :=
    schemeStackMap a
  let rP₁ : (twoFibreProductStack f g₁).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁
  let πP₁ : (twoFibreProductStack f g₁).toSchPseudofunctor ⟶ (schemeStack T₁).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁
  let rP₂ : (twoFibreProductStack f g₂).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂
  let πP₂ : (twoFibreProductStack f g₂).toSchPseudofunctor ⟶ (schemeStack T₂).toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂
  let r₁' : (ofAlgSpace X₁).toSchPseudofunctor ⟶ (twoFibreProductStack f g₁).toSchPseudofunctor := r₁
  let θ : (r₁' ≫ rP₁) ≫ f' ≅ ((r₁' ≫ πP₁) ≫ sa) ≫ g₂' :=
    Pseudofunctor.StrongTrans.associator r₁' rP₁ f' ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁'
        (twoFibreProductComm.{u, u + 1} f g₁) ≪≫
      (Pseudofunctor.StrongTrans.associator r₁' πP₁ g₁').symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r₁' ≫ πP₁) α.symm ≪≫
      (Pseudofunctor.StrongTrans.associator (r₁' ≫ πP₁) sa g₂').symm
  obtain ⟨L, eA, eB, hL⟩ :=
    (twoFibreProduct_universal.{u, u + 1} (F := E.toSchPseudofunctor) (G := Base.toSchPseudofunctor)
      (H := (schemeStack T₂).toSchPseudofunctor) f g₂ (ofAlgSpace X₁).toSchPseudofunctor).1
      (r₁' ≫ rP₁) ((r₁' ≫ πP₁) ≫ sa) θ
  obtain ⟨cHom, hcHom⟩ := CategoryTheory.Pseudofunctor.exists_eq_ofPresheafMap
    (P := X₁.obj) (Q := X₂.obj) (L ≫ e₂.inv)
  obtain ⟨c, hcS⟩ : ∃ c : X₁ ⟶ X₂,
      (algebraicSpaceStackMap c : (ofAlgSpace X₁).toSchPseudofunctor ⟶
        (ofAlgSpace X₂).toSchPseudofunctor) = L ≫ e₂.inv :=
    ⟨ObjectProperty.homMk cHom, hcHom.symm⟩
  let cS : (ofAlgSpace X₁).toSchPseudofunctor ⟶ (ofAlgSpace X₂).toSchPseudofunctor :=
    algebraicSpaceStackMap c
  let γL : cS ≫ e₂.hom ≅ L :=
    eqToIso (congrArg (fun u => u ≫ e₂.hom) hcS) ≪≫
      Pseudofunctor.StrongTrans.associator L e₂.inv e₂.hom ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) L e₂.counit ≪≫
      Bicategory.rightUnitor (B := SchPseudofunctor.{u}) L
  let ecE : cS ≫ (e₂.hom ≫ rP₂) ≅ r₁' ≫ rP₁ :=
    (Pseudofunctor.StrongTrans.associator cS e₂.hom rP₂).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γL rP₂ ≪≫ eA
  let ecT' : cS ≫ (e₂.hom ≫ πP₂) ≅ (r₁' ≫ πP₁) ≫ sa :=
    (Pseudofunctor.StrongTrans.associator cS e₂.hom πP₂).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) γL πP₂ ≪≫ eB
  let ξ : Cell(ofAlgSpace X₁, schemeStack T₂;
      algebraicSpaceStackMap (c ≫ π₂),
      algebraicSpaceStackMap (π₁ ≫ AlgSpace.ofScheme.map a)) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom π₂.hom ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS eπ₂.symm ≪≫
      ecT' ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁ sa ≪≫
      (CategoryTheory.Pseudofunctor.ofPresheafMapComp π₁.hom (AlgSpace.ofScheme.map a).hom).symm
  have hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a :=
    ObjectProperty.hom_ext _
      (CategoryTheory.Pseudofunctor.eq_of_ofPresheafMap_modification ξ.hom.as)
  refine ⟨c, hcπ, ecE, ?_⟩
  dsimp only
  have hecT :
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (algebraicSpaceStackMap c) eπ₂ ≪≫
        (CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom π₂.hom).symm ≪≫
        eqToIso (congrArg algebraicSpaceStackMap hcπ) ≪≫
        CategoryTheory.Pseudofunctor.ofPresheafMapComp π₁.hom (AlgSpace.ofScheme.map a).hom ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁.symm (schemeStackMap a) :
        Cell(ofAlgSpace X₁, schemeStack T₂;
          (algebraicSpaceStackMap c).vcomp (e₂.hom.vcomp πP₂),
          (r₁.vcomp πP₁).vcomp (schemeStackMap a))) = ecT' := by
    apply Iso.ext
    ext V x
    exact Discrete.hom_eq
      (X := (((cS.vcomp (e₂.hom.vcomp πP₂)).app V).toFunctor.obj x).down)
      (Y := ((((r₁'.vcomp πP₁).vcomp sa).app V).toFunctor.obj x).down)
  rw [hecT]
  exact bicategory_twoFibreProductBaseChange_paste
    (𝓑 := SchPseudofunctor.{u})
    (cS := cS) (r₁ := r₁') (r₂ := e₂.hom) (L := L)
    (rP₁ := rP₁) (πP₁ := πP₁) (rP₂ := rP₂) (πP₂ := πP₂)
    (f := f') (g₁ := g₁') (g₂ := g₂') (sa := sa)
    (twoFibreProductComm.{u, u + 1} f g₁)
    (twoFibreProductComm.{u, u + 1} f g₂) α γL eA eB hL

/-- Two morphisms from an algebraic-space model `X₁` into a scheme `Y` agree when `c : X₁ ⟶ X₂`
intertwines the first projections of 2-fibre-product models `r₁` and `r₂` up to a 2-isomorphism
`ecE`, and `f₁, f₂` are compatible with a stack morphism `F : E ⟶ schemeStack Y`. -/
theorem twoFibreProductSpaceBaseChange_comp_target_eq
    {E Base : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    {T₁ T₂ Y : Scheme.{u}}
    (g₁ : StackInGroupoids.Hom (schemeStack T₁) Base)
    (g₂ : StackInGroupoids.Hom (schemeStack T₂) Base)
    (F : StackInGroupoids.Hom E (schemeStack Y))
    {X₁ X₂ : AlgSpace.{u}}
    (r₁ : StackInGroupoids.Hom (ofAlgSpace X₁) (twoFibreProductStack f g₁))
    (r₂ : StackInGroupoids.Hom (ofAlgSpace X₂) (twoFibreProductStack f g₂))
    (f₁ : X₁ ⟶ AlgSpace.ofScheme.obj Y) (f₂ : X₂ ⟶ AlgSpace.ofScheme.obj Y)
    (ef₁ : Cell(ofAlgSpace X₁, schemeStack Y;
      r₁.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁).vcomp F),
      algebraicSpaceStackMap f₁))
    (ef₂ : Cell(ofAlgSpace X₂, schemeStack Y;
      r₂.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂).vcomp F),
      algebraicSpaceStackMap f₂))
    (c : X₁ ⟶ X₂)
    (ecE : Cell(ofAlgSpace X₁, E;
      (algebraicSpaceStackMap c).vcomp
        (r₂.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂)),
      r₁.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁))) :
    c ≫ f₂ = f₁ := by
  let cS : (ofAlgSpace X₁).toSchPseudofunctor ⟶ (ofAlgSpace X₂).toSchPseudofunctor :=
    algebraicSpaceStackMap c
  let rP₁ : (twoFibreProductStack f g₁).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁
  let rP₂ : (twoFibreProductStack f g₂).toSchPseudofunctor ⟶ E.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂
  let r₁' : (ofAlgSpace X₁).toSchPseudofunctor ⟶ (twoFibreProductStack f g₁).toSchPseudofunctor := r₁
  let r₂' : (ofAlgSpace X₂).toSchPseudofunctor ⟶ (twoFibreProductStack f g₂).toSchPseudofunctor := r₂
  let F' : E.toSchPseudofunctor ⟶ (schemeStack Y).toSchPseudofunctor := F
  let ξ : Cell(ofAlgSpace X₁, schemeStack Y;
      algebraicSpaceStackMap (c ≫ f₂),
      algebraicSpaceStackMap f₁) :=
    CategoryTheory.Pseudofunctor.ofPresheafMapComp c.hom f₂.hom ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS ef₂.symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
        (Pseudofunctor.StrongTrans.associator r₂' rP₂ F').symm ≪≫
      (Pseudofunctor.StrongTrans.associator cS (r₂'.vcomp rP₂) F').symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ecE F' ≪≫
      Pseudofunctor.StrongTrans.associator r₁' rP₁ F' ≪≫
      ef₁
  exact ObjectProperty.hom_ext _
    (CategoryTheory.Pseudofunctor.eq_of_ofPresheafMap_modification ξ.hom.as)

end HodgeAtoms.Stack
