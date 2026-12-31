module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_forward_full_second_component_m1_components
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_forward_full_second_component_n1_components
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_forward_full_second_component_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For every scheme S, objects x and y of P(S), and morphism between their images under the forward comparison, there is a morphism from x.snd to y.snd in B(S). -/
@[blueprint "coherent_fibre_forward_full_second_component"]
theorem coherentFibreForwardFullSecondComponent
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
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g) :
    let tX := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
    let tZ := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
    let A := TauCeti.Stack.twoFiberProduct.{u + 1, u} a tX
    let B := TauCeti.Stack.twoFiberProduct.{u + 1, u} b tZ
    let pA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a tX
    let pB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b tZ
    let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB
    let fstP := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB
    let sndP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB
    let fstA := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} a tX
    let fstB := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} b tZ
    let PU : P ⟶ (schemeStack U).toSchPseudofunctor := fstP ≫ fstA
    let PV : P ⟶ (schemeStack V).toSchPseudofunctor := sndP ≫ fstB
    let s1 : PU ≫ (a.vcomp f) ≅ fstP ≫ (fstA ≫ (a.vcomp f)) := α_ fstP fstA (a.vcomp f)
    let s2 : fstP ≫ (fstA ≫ (a.vcomp f)) ≅ fstP ≫ ((fstA ≫ a) ≫ f) :=
      Bicategory.whiskerLeftIso fstP (α_ fstA a f).symm
    let s3 : fstP ≫ ((fstA ≫ a) ≫ f) ≅ fstP ≫ ((pA ≫ tX) ≫ f) :=
      Bicategory.whiskerLeftIso fstP
        (Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} a tX) f)
    let s4 : fstP ≫ ((pA ≫ tX) ≫ f) ≅ fstP ≫ (pA ≫ (tX ≫ f)) :=
      Bicategory.whiskerLeftIso fstP (α_ pA tX f)
    let s5 : fstP ≫ (pA ≫ (tX ≫ f)) ≅ (fstP ≫ pA) ≫ (tX ≫ f) := (α_ fstP pA (tX ≫ f)).symm
    let s6 : (fstP ≫ pA) ≫ (tX ≫ f) ≅ (fstP ≫ pA) ≫ (t ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≫ f)) :=
      Bicategory.whiskerLeftIso (fstP ≫ pA)
        (α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f)
    let s7 : (fstP ≫ pA) ≫ (t ≫ (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≫ f)) ≅
        (fstP ≫ pA) ≫ (t ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≫ g)) :=
      Bicategory.whiskerLeftIso (fstP ≫ pA)
        (Bicategory.whiskerLeftIso t (twoFibreProductComm.{u, u + 1} f g))
    let t7 : (fstP ≫ pA) ≫ (t ≫ (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≫ g)) ≅
        (fstP ≫ pA) ≫ (tZ ≫ g) :=
      (Bicategory.whiskerLeftIso (fstP ≫ pA)
        (α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g)).symm
    let t6 : (fstP ≫ pA) ≫ (tZ ≫ g) ≅ (sndP ≫ pB) ≫ (tZ ≫ g) :=
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pA pB) (tZ ≫ g)
    let t5 : (sndP ≫ pB) ≫ (tZ ≫ g) ≅ sndP ≫ (pB ≫ (tZ ≫ g)) := α_ sndP pB (tZ ≫ g)
    let t4 : sndP ≫ (pB ≫ (tZ ≫ g)) ≅ sndP ≫ ((pB ≫ tZ) ≫ g) :=
      (Bicategory.whiskerLeftIso sndP (α_ pB tZ g)).symm
    let t3 : sndP ≫ ((pB ≫ tZ) ≫ g) ≅ sndP ≫ ((fstB ≫ b) ≫ g) :=
      (Bicategory.whiskerLeftIso sndP
        (Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} b tZ) g)).symm
    let t2 : sndP ≫ ((fstB ≫ b) ≫ g) ≅ sndP ≫ (fstB ≫ (b.vcomp g)) :=
      Bicategory.whiskerLeftIso sndP (α_ fstB b g)
    let t1 : sndP ≫ (fstB ≫ (b.vcomp g)) ≅ PV ≫ (b.vcomp g) := (α_ sndP fstB (b.vcomp g)).symm
    let isoY : PU ≫ (a.vcomp f) ≅ PV ≫ (b.vcomp g) :=
      s1 ≪≫ s2 ≪≫ s3 ≪≫ s4 ≪≫ s5 ≪≫ s6 ≪≫ s7 ≪≫ t7 ≪≫ t6 ≪≫ t5 ≪≫ t4 ≪≫ t3 ≪≫ t2 ≪≫ t1
    let PQ : P ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (a.vcomp f) (b.vcomp g) :=
      twoFibreProductLift (a.vcomp f) (b.vcomp g) PU PV isoY
    let PA : P ⟶ CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space :=
      PQ ≫ R.bicategoricalEquivalence.inv
    let PB : P ⟶ (schemeStack T).toSchPseudofunctor := fstP ≫ pA
    let W := TauCeti.Stack.twoFiberProduct.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let fstW := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let sndW := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g)
    let thW : (fstW ≫ a) ≫ f ≅ (sndW ≫ b) ≫ g :=
      α_ fstW a f ≪≫
        twoFibreProductComm.{u, u + 1} (a.vcomp f) (b.vcomp g) ≪≫
        (α_ sndW b g).symm
    let c' : W ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} f g :=
      twoFibreProductLift f g (fstW ≫ a) (sndW ≫ b) thW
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
    let r1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
        PB ≫ (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
      α_ PB t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
    let r2 : PB ≫ (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) ≅
        fstP ≫ (pA ≫ tX) :=
      α_ fstP pA tX
    let r3 : fstP ≫ (pA ≫ tX) ≅ fstP ≫ (fstA ≫ a) :=
      Bicategory.whiskerLeftIso fstP (twoFibreProductComm.{u, u + 1} a tX).symm
    let r4 : fstP ≫ (fstA ≫ a) ≅ PU ≫ a := (α_ fstP fstA a).symm
    let n1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
        PB ≫ tZ :=
      α_ PB t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
    let n2 : PB ≫ tZ ≅ sndP ≫ (pB ≫ tZ) :=
      Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pA pB) tZ ≪≫
        α_ sndP pB tZ
    let n3 : sndP ≫ (pB ≫ tZ) ≅ sndP ≫ (fstB ≫ b) :=
      Bicategory.whiskerLeftIso sndP (twoFibreProductComm.{u, u + 1} b tZ).symm
    let n4 : sndP ≫ (fstB ≫ b) ≅ PV ≫ b := (α_ sndP fstB b).symm
    let eC1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
        (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g :=
      l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b ≪≫
        (r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).symm
    let eC2 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
        (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g :=
      m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b ≪≫
        (n1 ≪≫ n2 ≪≫ n3 ≪≫ n4).symm
    let L1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅ PU ≫ a :=
      l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b
    let R1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅ PU ≫ a :=
      r1 ≪≫ r2 ≪≫ r3 ≪≫ r4
    let M1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b
    let N1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      n1 ≪≫ n2 ≪≫ n3 ≪≫ n4
    let MID : (PU ≫ a) ≫ f ⟶ (PV ≫ b) ≫ g :=
      (α_ PU a f).hom ≫ isoY.hom ≫ (α_ PV b g).inv
    (isoC : PA ≫ c ≅ PB ≫ t) →
    (hProjFst : isoC.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g = eC1.hom) →
    (hProjSnd : isoC.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g = eC2.hom) →
    ∀ (S : Scheme.{u}ᵒᵖ) (x y : P.obj ⟨S⟩)
      (φ : ((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj x ⟶
        ((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj y),
      Nonempty (x.snd ⟶ y.snd) := by
  intros tX tZ A B pA pB P fstP sndP fstA fstB PU PV s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY PQ PA PB W fstW sndW thW cPrime pqFst pqSnd l1 l2 l3a l3b l3c l3d l4a l4b m1 m2 m3a m3b m3c m3d m4a m4b r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID isoC hProjFst hProjSnd S x y phi
  let mW := (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map phi.fst
  letI : (R.equiv S).IsEquivalence := R.isEquivalence S
  let E := (R.equiv S).asEquivalence
  let c_x := E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj x)
  let c_xV := (sndW.app ⟨S⟩).toFunctor.mapIso c_x
  let c_y := E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj y)
  let c_yV := (sndW.app ⟨S⟩).toFunctor.mapIso c_y
  let p_x := (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app x
  let p_y := (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app y
  let p_x_inv := (pqSnd.inv.as.app ⟨S⟩).toNatTrans.app x
  let p_y_inv := (pqSnd.inv.as.app ⟨S⟩).toNatTrans.app y
  let i_x := c_xV.hom ≫ p_x
  let i_y := c_yV.hom ≫ p_y
  let i_x_inv := p_x_inv ≫ c_xV.inv
  let i_y_inv := p_y_inv ≫ c_yV.inv
  let mV := i_x_inv ≫ mW.snd ≫ i_y
  let mT := x.iso.inv ≫ phi.snd ≫ y.iso.hom
  let mB : x.snd ⟶ y.snd := {
    fst := mV
    snd := mT
    w := by
      have hphi := phi.w
      have hphiS := congrArg (fun q => q.snd) hphi
      have hProjX := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app x) hProjSnd
      have hProjY := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app y) hProjSnd
      have he₂ := (e₂.hom.as.app ⟨S⟩).toNatTrans.naturality phi.fst
      have he₂prime :
          ((c.app ⟨S⟩).toFunctor.map phi.fst).snd ≫
              (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) =
            (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
              (b.app ⟨S⟩).toFunctor.map mW.snd := by
        change
          ((c.app ⟨S⟩).toFunctor.map phi.fst).snd ≫
              (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) =
            (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
              (b.app ⟨S⟩).toFunctor.map mW.snd at he₂
        exact he₂
      have hM1Pair := coherentFibreForwardFullSecondComponentM1Components.{u}
        f g a b R c e₁ e₂ hCoherence t S x y
      rcases hM1Pair with ⟨hM1xRaw, hM1yRaw⟩
      have hM1x :
          (M1.hom.as.app ⟨S⟩).toNatTrans.app x =
            (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
              (b.app ⟨S⟩).toFunctor.map i_x := by
        exact hM1xRaw
      have hM1y :
          (M1.hom.as.app ⟨S⟩).toNatTrans.app y =
            (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) ≫
              (b.app ⟨S⟩).toFunctor.map i_y := by
        exact hM1yRaw
      have hIsoX :
          (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj x).iso.hom.snd =
            (eC2.hom.as.app ⟨S⟩).toNatTrans.app x := by
        change ((isoC.hom.as.app ⟨S⟩).toNatTrans.app x).snd = _
        exact hProjX
      have hIsoY :
          (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj y).iso.hom.snd =
            (eC2.hom.as.app ⟨S⟩).toNatTrans.app y := by
        change ((isoC.hom.as.app ⟨S⟩).toNatTrans.app y).snd = _
        exact hProjY
      change
        (((c.app ⟨S⟩).toFunctor.map phi.fst).snd ≫
            ((((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj y).iso.hom).snd) =
          ((((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj x).iso.hom).snd ≫
            (((t.app ⟨S⟩).toFunctor.map phi.snd).snd) at hphiS
      rw [hIsoY, hIsoX] at hphiS
      have hN1Pair := coherentFibreForwardFullSecondComponentN1Components.{u}
        f g a b t S x y
      rcases hN1Pair with ⟨hN1x, hN1y⟩
      have hE2x :
          (eC2.hom.as.app ⟨S⟩).toNatTrans.app x =
            (M1.hom.as.app ⟨S⟩).toNatTrans.app x ≫
              (N1.inv.as.app ⟨S⟩).toNatTrans.app x := by
        simp only [eC2, M1, N1, CategoryTheory.Iso.trans_hom,
          CategoryTheory.Iso.symm_hom,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, Category.assoc]
      have hE2y :
          (eC2.hom.as.app ⟨S⟩).toNatTrans.app y =
            (M1.hom.as.app ⟨S⟩).toNatTrans.app y ≫
              (N1.inv.as.app ⟨S⟩).toNatTrans.app y := by
        simp only [eC2, M1, N1, CategoryTheory.Iso.trans_hom,
          CategoryTheory.Iso.symm_hom,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, Category.assoc]
      rw [hE2y, hE2x, hM1y, hN1y, hM1x, hN1x] at hphiS
      have hCompat :
          ((c.app ⟨S⟩).toFunctor.map phi.fst).snd ≫
              ((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) ≫
                (b.app ⟨S⟩).toFunctor.map i_y) ≫
              y.snd.iso.hom ≫ (tZ.app ⟨S⟩).toFunctor.map y.iso.inv =
            (((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
                (b.app ⟨S⟩).toFunctor.map i_x) ≫
              x.snd.iso.hom ≫ (tZ.app ⟨S⟩).toFunctor.map x.iso.inv) ≫
              (tZ.app ⟨S⟩).toFunctor.map phi.snd := by
        have hTphi :
            ((t.app ⟨S⟩).toFunctor.map phi.snd).snd =
              (tZ.app ⟨S⟩).toFunctor.map phi.snd := by
          rfl
        rw [hTphi] at hphiS
        exact hphiS
      have hp_x : p_x_inv ≫ p_x = 𝟙 _ := by
        have h := congrArg (fun q => (q.as.app ⟨S⟩).toNatTrans.app x)
          pqSnd.inv_hom_id
        simpa only [p_x_inv, p_x,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app,
          Category.id_comp, Category.comp_id] using h
      have hi_x : i_x_inv ≫ i_x = 𝟙 _ := by
        change (p_x_inv ≫ c_xV.inv) ≫ (c_xV.hom ≫ p_x) = _
        calc
          (p_x_inv ≫ c_xV.inv) ≫ (c_xV.hom ≫ p_x) =
              p_x_inv ≫ (c_xV.inv ≫ (c_xV.hom ≫ p_x)) := Category.assoc _ _ _
          _ = p_x_inv ≫ ((c_xV.inv ≫ c_xV.hom) ≫ p_x) := by
            exact congrArg (fun q => p_x_inv ≫ q)
              (Category.assoc c_xV.inv c_xV.hom p_x).symm
          _ = (p_x_inv ≫ (c_xV.inv ≫ c_xV.hom)) ≫ p_x :=
            (Category.assoc _ _ _).symm
          _ = p_x_inv ≫ p_x := by
            calc
              (p_x_inv ≫ (c_xV.inv ≫ c_xV.hom)) ≫ p_x =
                  (p_x_inv ≫ 𝟙 _) ≫ p_x :=
                    congrArg (fun q => (p_x_inv ≫ q) ≫ p_x) c_xV.inv_hom_id
              _ = p_x_inv ≫ p_x := by rw [Category.comp_id]
          _ = 𝟙 _ := hp_x
      have he₂xInv :
          (e₂.inv.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
            (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) = 𝟙 _ := by
        have h := congrArg
          (fun q => (q.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x))
          e₂.inv_hom_id
        simpa only [CategoryTheory.Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          CategoryTheory.Pseudofunctor.StrongTrans.homCategory_id_as_app,
          CategoryTheory.Cat.Hom₂.comp_app, CategoryTheory.Cat.Hom₂.id_app,
          Category.id_comp, Category.comp_id] using h
      exact coherentFibreForwardFullSecondComponentTransport
        (b.app ⟨S⟩).toFunctor (tZ.app ⟨S⟩).toFunctor
        ((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x))
        ((e₂.inv.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x))
        ((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y))
        i_x i_x_inv mW.snd i_y x.iso y.iso x.snd.iso.hom y.snd.iso.hom
        ((c.app ⟨S⟩).toFunctor.map phi.fst).snd phi.snd
        he₂xInv
        hi_x he₂prime hCompat }
  exact ⟨mB⟩

end HodgeAtoms.Stack
