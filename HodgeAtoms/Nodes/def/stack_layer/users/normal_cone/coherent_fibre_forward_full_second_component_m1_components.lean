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

/-- The canonical comparison isomorphism M1 has the pointwise component obtained from e₂, the equivalence counit, and the second lift projection. -/
@[blueprint "coherent_fibre_forward_full_second_component_m1_components"]
theorem coherentFibreForwardFullSecondComponentM1Components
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
    ∀ (S : Scheme.{u}ᵒᵖ) (x y : P.obj ⟨S⟩),
      letI : (R.equiv S).IsEquivalence := R.isEquivalence S
      let E := (R.equiv S).asEquivalence
      ((M1.hom.as.app ⟨S⟩).toNatTrans.app x =
        (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
          (b.app ⟨S⟩).toFunctor.map
            (((sndW.app ⟨S⟩).toFunctor.mapIso
                (E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj x))).hom ≫
              (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app x)) ∧
      ((M1.hom.as.app ⟨S⟩).toNatTrans.app y =
        (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) ≫
          (b.app ⟨S⟩).toFunctor.map
            (((sndW.app ⟨S⟩).toFunctor.mapIso
                (E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj y))).hom ≫
              (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app y)) := by
  extract_lets tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY
    PQ PA PB W fstW sndW thW c' pqFst pqSnd
    l1 l2 l3a l3b l3c l3d l4a l4b
    m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID
  intro S x y
  extract_lets E
  have hcomp (z : P.obj ⟨S⟩) :
      (M1.hom.as.app ⟨S⟩).toNatTrans.app z =
        (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj z) ≫
          (b.app ⟨S⟩).toFunctor.map
            (((sndW.app ⟨S⟩).toFunctor.mapIso
                (E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj z))).hom ≫
              (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app z) := by
    have hm1 : (m1.hom.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by rfl
    have hm2 : (m2.hom.as.app ⟨S⟩).toNatTrans.app z =
        (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj z) := by
      have e1 : (m2.hom.as.app ⟨S⟩) = (PA.app ⟨S⟩) ◁ (e₂.hom.as.app ⟨S⟩) := by rfl
      rw [e1]
      simp only [Cat.whiskerLeft_app]
      rfl
    have hm3a : (m3a.hom.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by rfl
    have hm3b : (m3b.hom.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by
      have e1 : (m3b.hom.as.app ⟨S⟩) =
          (PQ.app ⟨S⟩) ◁
            ((α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (sndW ≫ b)).inv.as.app
              ⟨S⟩) := by rfl
      rw [e1]
      simp
    have hm3c : (m3c.hom.as.app ⟨S⟩).toNatTrans.app z =
        ((sndW ≫ b).app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
            ((PQ.app ⟨S⟩).toFunctor.obj z)) := by
      have e1 : (m3c.hom.as.app ⟨S⟩) =
          (PQ.app ⟨S⟩) ◁
            ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩ ▷ ((sndW ≫ b).app ⟨S⟩))) := by rfl
      rw [e1]
      simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
      rfl
    have hm3d : (m3d.hom.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by
      have e1 : (m3d.hom.as.app ⟨S⟩) =
          (PQ.app ⟨S⟩) ◁ ((Bicategory.leftUnitor (sndW ≫ b)).hom.as.app ⟨S⟩) := by rfl
      rw [e1]
      simp
      rfl
    have hm4a : (m4a.hom.as.app ⟨S⟩).toNatTrans.app z = 𝟙 _ := by rfl
    have hm4b : (m4b.hom.as.app ⟨S⟩).toNatTrans.app z =
        (b.app ⟨S⟩).toFunctor.map ((pqSnd.hom.as.app ⟨S⟩).toNatTrans.app z) := by
      have e1 : (m4b.hom.as.app ⟨S⟩) = (pqSnd.hom.as.app ⟨S⟩ ▷ (b.app ⟨S⟩)) := by rfl
      rw [e1]
      simp only [Cat.whiskerRight_app]
      rfl
    simp only [M1, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app,
      Cat.Hom₂.comp_app]
    rw [hm1, hm2, hm3a, hm3b, hm3c, hm3d, hm4a, hm4b]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    have hmap :
        ((sndW ≫ b).app ⟨S⟩).toFunctor.map
            ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
              ((PQ.app ⟨S⟩).toFunctor.obj z)) =
          (b.app ⟨S⟩).toFunctor.map
            (((sndW.app ⟨S⟩).toFunctor).map
              ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
                ((PQ.app ⟨S⟩).toFunctor.obj z))) := by
      rfl
    have hcounit :
        ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
            ((PQ.app ⟨S⟩).toFunctor.obj z)) =
          (E.counitIso.app ((PQ.app ⟨S⟩).toFunctor.obj z)).hom := by
      refine Functor.map_injective E.inverse ?_
      exact Subsingleton.elim _ _
    rw [hmap, hcounit]
    erw [← CategoryTheory.Functor.map_comp]
    erw [CategoryTheory.Functor.mapIso_hom]
    erw [Category.comp_id]
    rfl
  exact ⟨hcomp x, hcomp y⟩

end HodgeAtoms.Stack
