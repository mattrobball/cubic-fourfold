module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

open Bicategory in
/-- The A-side pasting in an arbitrary bicategory: from the coherence `hC` of `c` with the
commutation modification `φ`, and the coherence `hL` of `PQ` with `ψ`, the pasting of `φ`
whiskered by `(PQ ≫ E⁻¹) ≫ c` factors through `isoY`. -/
private theorem coherentFibreAPasting_aux {B : Type*} [Bicategory B]
    {P A Q X Y Z W U V : B}
    (f : X ⟶ Y) (g : Z ⟶ Y) (a : U ⟶ X) (b : V ⟶ Z)
    (pX : Q ⟶ X) (pZ : Q ⟶ Z) (φ : pX ≫ f ≅ pZ ≫ g)
    (p1 : W ⟶ U) (p2 : W ⟶ V) (ψ : p1 ≫ (a ≫ f) ≅ p2 ≫ (b ≫ g))
    (E : Bicategory.Equivalence A W) (c : A ⟶ Q)
    (e1 : c ≫ pX ≅ E.hom ≫ (p1 ≫ a)) (e2 : c ≫ pZ ≅ E.hom ≫ (p2 ≫ b))
    (hC : e1.hom ▷ f ≫ ((α_ E.hom (p1 ≫ a) f) ≪≫
        whiskerLeftIso E.hom ((α_ p1 a f) ≪≫ ψ ≪≫ (α_ p2 b g).symm) ≪≫
        (α_ E.hom (p2 ≫ b) g).symm).hom =
      (α_ c pX f).hom ≫ c ◁ φ.hom ≫ (α_ c pZ g).inv ≫ e2.hom ▷ g)
    (PU : P ⟶ U) (PV : P ⟶ V) (isoY : PU ≫ (a ≫ f) ≅ PV ≫ (b ≫ g)) (PQ : P ⟶ W)
    (pqFst : PQ ≫ p1 ≅ PU) (pqSnd : PQ ≫ p2 ≅ PV)
    (hL : pqFst.hom ▷ (a ≫ f) ≫ isoY.hom =
      (α_ PQ p1 (a ≫ f)).hom ≫ PQ ◁ ψ.hom ≫ (α_ PQ p2 (b ≫ g)).inv ≫ pqSnd.hom ▷ (b ≫ g)) :
    (α_ ((PQ ≫ E.inv) ≫ c) pX f).hom ≫ ((PQ ≫ E.inv) ≫ c) ◁ φ.hom ≫
        (α_ ((PQ ≫ E.inv) ≫ c) pZ g).inv =
      ((α_ (PQ ≫ E.inv) c pX ≪≫ whiskerLeftIso (PQ ≫ E.inv) e1 ≪≫
          α_ PQ E.inv (E.hom ≫ (p1 ≫ a)) ≪≫
          whiskerLeftIso PQ (α_ E.inv E.hom (p1 ≫ a)).symm ≪≫
          whiskerLeftIso PQ (whiskerRightIso E.counit (p1 ≫ a)) ≪≫
          whiskerLeftIso PQ (λ_ (p1 ≫ a)) ≪≫ (α_ PQ p1 a).symm ≪≫
          whiskerRightIso pqFst a).hom ▷ f) ≫
        ((α_ PU a f).hom ≫ isoY.hom ≫ (α_ PV b g).inv) ≫
        ((α_ (PQ ≫ E.inv) c pZ ≪≫ whiskerLeftIso (PQ ≫ E.inv) e2 ≪≫
          α_ PQ E.inv (E.hom ≫ (p2 ≫ b)) ≪≫
          whiskerLeftIso PQ (α_ E.inv E.hom (p2 ≫ b)).symm ≪≫
          whiskerLeftIso PQ (whiskerRightIso E.counit (p2 ≫ b)) ≪≫
          whiskerLeftIso PQ (λ_ (p2 ≫ b)) ≪≫ (α_ PQ p2 b).symm ≪≫
          whiskerRightIso pqSnd b).inv ▷ g) := by
  have hφ : c ◁ φ.hom = (α_ c pX f).inv ≫ e1.hom ▷ f ≫ (α_ E.hom (p1 ≫ a) f).hom ≫
      E.hom ◁ ((α_ p1 a f).hom ≫ ψ.hom ≫ (α_ p2 b g).inv) ≫ (α_ E.hom (p2 ≫ b) g).inv ≫
      e2.inv ▷ g ≫ (α_ c pZ g).hom := by
    simp only [Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom] at hC
    rw [reassoc_of% hC]
    simp
  have hψ : PQ ◁ ψ.hom = (α_ PQ p1 (a ≫ f)).inv ≫ pqFst.hom ▷ (a ≫ f) ≫ isoY.hom ≫
      pqSnd.inv ▷ (b ≫ g) ≫ (α_ PQ p2 (b ≫ g)).hom := by
    rw [reassoc_of% hL]
    simp
  have hε : (E.inv ≫ E.hom) ◁ ψ.hom = E.counit.hom ▷ (p1 ≫ (a ≫ f)) ≫
      (𝟙 W ◁ ψ.hom ≫ E.counit.inv ▷ (p2 ≫ (b ≫ g))) := by
    rw [← whisker_exchange_assoc]
    simp
  have h1 : E.inv ◁ E.hom ◁ ψ.hom = (α_ E.inv E.hom _).inv ≫ (E.inv ≫ E.hom) ◁ ψ.hom ≫
      (α_ E.inv E.hom _).hom := by
    simp [comp_whiskerLeft]
  have hKey : (PQ ≫ E.inv) ◁ E.hom ◁ ψ.hom = (α_ PQ E.inv _).hom ≫
      PQ ◁ ((α_ E.inv E.hom _).inv ≫ (E.counit.hom ▷ (p1 ≫ (a ≫ f)) ≫
      ((λ_ _).hom ≫ ψ.hom ≫ (λ_ _).inv) ≫ E.counit.inv ▷ (p2 ≫ (b ≫ g))) ≫
      (α_ E.inv E.hom _).hom) ≫ (α_ PQ E.inv _).inv := by
    rw [comp_whiskerLeft, h1, hε, id_whiskerLeft]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom, whiskerLeftIso_inv,
    whiskerRightIso_hom, whiskerRightIso_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc]
  rw [comp_whiskerLeft (PQ ≫ E.inv) c φ.hom, hφ]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hKey]
  simp only [whiskerLeft_comp, Category.assoc]
  rw [hψ]
  bicategory

/-- The A-side compatibility pasting for the coherent fibre reassociation equivalence.

`e₂` compares `c` followed by the projection `X ×_Y Z → Z` with `E` followed by `π₂ ≫ b`.
Y-coherence uses the forward associator `(π₁ ≫ a) ≫ f ≅ π₁ ≫ (a ≫ f)` on the source side
and inverts only the target associator `(π₂ ≫ b) ≫ g ≅ π₂ ≫ (b ≫ g)`.
`L₁` begins with the associator of `P_A`, `c` and `π_X`.

Given any pseudofunctor `P` on schemes with maps to `h_U` and `h_V` and a 2-isomorphism over `Y`,
the map `P → h_{R.space}` obtained from the canonical lift into `h_U ×_Y h_V` followed by `E^{-1}`
satisfies the square pasting through that Y-coherence. -/
@[blueprint "coherent_fibre_A_pasting"]
theorem coherentFibreAPasting
    {X Y Z : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X Y)
    (g : StackInGroupoids.Hom Z Y)
    {U V : Scheme.{u}} (a : StackInGroupoids.Hom (schemeStack U) X)
    (b : StackInGroupoids.Hom (schemeStack V) Z)
    (R : SpaceRep (a.vcomp f) (b.vcomp g))
    (c : CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space ⟶ (twoFibreProductStack f g).toSchPseudofunctor)
    (e₁ : c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a))
    (e₂ : c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
      R.bicategoricalEquivalence.hom ≫
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b))
    (hCoherence :
      let θ := (α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a) f) ≪≫
        Bicategory.whiskerLeftIso R.bicategoricalEquivalence.hom
          ((α_ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)) a f) ≪≫
            twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫
              (α_ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)) b g).symm) ≪≫
        (α_ R.bicategoricalEquivalence.hom
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b) g).symm
      e₁.hom ▷ f ≫ θ.hom =
        (α_ c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
          c ◁ (twoFibreProductComm.{u, u + 1} f g).hom ≫
            (α_ c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv ≫ e₂.hom ▷ g)
    (P : SchPseudofunctor.{u})
    (PU : P ⟶ (schemeStack U).toSchPseudofunctor)
    (PV : P ⟶ (schemeStack V).toSchPseudofunctor)
    (isoY : PU ≫ (a.vcomp f) ≅ PV ≫ (b.vcomp g)) :
    let PQ : P ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (a.vcomp f) (b.vcomp g) :=
      twoFibreProductLift (a.vcomp f) (b.vcomp g) PU PV isoY
    let PA : P ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      PQ ≫ R.bicategoricalEquivalence.inv
    let W := TauCeti.Stack.twoFiberProduct.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let pqFst : PQ ≫ fstW ≅ PU :=
      twoFibreProductLift_fstIso (a.vcomp f) (b.vcomp g) PU PV isoY
    let pqSnd : PQ ≫ sndW ≅ PV :=
      twoFibreProductLift_sndIso (a.vcomp f) (b.vcomp g) PU PV isoY
    let l1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
        PA ≫ (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
      α_ PA c (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
    let l2 : PA ≫ (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) ≅
        PA ≫ (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a)) :=
      Bicategory.whiskerLeftIso PA e₁
    let l3a : PA ≫ (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a)) ≅
        PQ ≫ (R.bicategoricalEquivalence.inv ≫ (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a))) :=
      α_ PQ R.bicategoricalEquivalence.inv (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a))
    let l3b : PQ ≫ (R.bicategoricalEquivalence.inv ≫ (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a))) ≅
        PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (fstW ≫ a)) :=
      Bicategory.whiskerLeftIso PQ (α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (fstW ≫ a)).symm
    let l3c : PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (fstW ≫ a)) ≅
        PQ ≫ ((𝟙 W) ≫ (fstW ≫ a)) :=
      Bicategory.whiskerLeftIso PQ
        (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit (fstW ≫ a))
    let l3d : PQ ≫ ((𝟙 W) ≫ (fstW ≫ a)) ≅ PQ ≫ (fstW ≫ a) :=
      Bicategory.whiskerLeftIso PQ (Bicategory.leftUnitor (fstW ≫ a))
    let l4a : PQ ≫ (fstW ≫ a) ≅ (PQ ≫ fstW) ≫ a :=
      (α_ PQ fstW a).symm
    let l4b : (PQ ≫ fstW) ≫ a ≅ PU ≫ a :=
      Bicategory.whiskerRightIso pqFst a
    let m1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
        PA ≫ (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) :=
      α_ PA c (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
    let m2 : PA ≫ (c ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) ≅
        PA ≫ (R.bicategoricalEquivalence.hom ≫ (sndW ≫ b)) :=
      Bicategory.whiskerLeftIso PA e₂
    let m3a : PA ≫ (R.bicategoricalEquivalence.hom ≫ (sndW ≫ b)) ≅
        PQ ≫ (R.bicategoricalEquivalence.inv ≫ (R.bicategoricalEquivalence.hom ≫ (sndW ≫ b))) :=
      α_ PQ R.bicategoricalEquivalence.inv (R.bicategoricalEquivalence.hom ≫ (sndW ≫ b))
    let m3b : PQ ≫ (R.bicategoricalEquivalence.inv ≫ (R.bicategoricalEquivalence.hom ≫ (sndW ≫ b))) ≅
        PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (sndW ≫ b)) :=
      Bicategory.whiskerLeftIso PQ (α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (sndW ≫ b)).symm
    let m3c : PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (sndW ≫ b)) ≅
        PQ ≫ ((𝟙 W) ≫ (sndW ≫ b)) :=
      Bicategory.whiskerLeftIso PQ
        (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit (sndW ≫ b))
    let m3d : PQ ≫ ((𝟙 W) ≫ (sndW ≫ b)) ≅ PQ ≫ (sndW ≫ b) :=
      Bicategory.whiskerLeftIso PQ (Bicategory.leftUnitor (sndW ≫ b))
    let m4a : PQ ≫ (sndW ≫ b) ≅ (PQ ≫ sndW) ≫ b :=
      (α_ PQ sndW b).symm
    let m4b : (PQ ≫ sndW) ≫ b ≅ PV ≫ b :=
      Bicategory.whiskerRightIso pqSnd b
    let L1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅ PU ≫ a :=
      l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b
    let M1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b
    let MID : (PU ≫ a) ≫ f ⟶ (PV ≫ b) ≫ g :=
      (α_ PU a f).hom ≫ isoY.hom ≫ (α_ PV b g).inv
    (α_ (PA ≫ c) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
        ((PA ≫ c) ◁ (twoFibreProductComm.{u, u + 1} f g).hom) ≫
          (α_ (PA ≫ c) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv =
      (L1.hom ▷ f) ≫ MID ≫ (M1.inv ▷ g) := by
  intro PQ PA W fstW sndW pqFst pqSnd l1 l2 l3a l3b l3c l3d l4a l4b m1 m2 m3a m3b m3c m3d m4a m4b
    L1 M1 MID
  have hL := twoFibreProductLift_comm.{u, u + 1, u, u + 1} (a.vcomp f) (b.vcomp g) PU PV isoY
  have key := coherentFibreAPasting_aux (B := SchPseudofunctor.{u}) f g a b _ _
    (twoFibreProductComm.{u, u + 1} f g) fstW sndW
    (twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g)) R.bicategoricalEquivalence c e₁ e₂
    hCoherence PU PV isoY PQ pqFst pqSnd hL
  exact key

end HodgeAtoms.Stack
