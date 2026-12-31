module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_forward_full_first_component
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.coherent_fibre_forward_full_second_component
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Under the same hypotheses as the forward comparison theorem, its fibre functor over each scheme is full. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_forward_fully_faithful.0.HodgeAtoms.Stack.coherentFibreForwardFull"]
private theorem coherentFibreForwardFull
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
    ∀ S : Scheme.{u}ᵒᵖ, Nonempty (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor).Full := by
  intro tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY PQ PA PB W fstW sndW thW c'
    pqFst pqSnd l1 l2 l3a l3b l3c l3d l4a l4b m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID isoC hProjFst hProjSnd S
  let FwdS := ((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor
  refine ⟨?_⟩
  constructor
  intro X Y φ
  rcases X with ⟨xA, xB, xIso⟩
  rcases Y with ⟨yA, yB, yIso⟩
  rcases φ with ⟨φA, φB, hφ⟩
  let x : P.obj ⟨S⟩ := ⟨xA, xB, xIso⟩
  let y : P.obj ⟨S⟩ := ⟨yA, yB, yIso⟩
  letI : IsDiscrete ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨S⟩) :=
    inferInstance
  letI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨S⟩) :=
    StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  let φ0 : FwdS.obj x ⟶ FwdS.obj y := ⟨φA, φB, hφ⟩
  have hA : Nonempty (x.fst ⟶ y.fst) :=
    coherentFibreForwardFullFirstComponent.{u} f g a b R c e₁ e₂ hCoherence t
      isoC hProjFst hProjSnd S x y φ0
  have hB : Nonempty (x.snd ⟶ y.snd) :=
    coherentFibreForwardFullSecondComponent.{u} f g a b R c e₁ e₂ hCoherence t
      isoC hProjFst hProjSnd S x y φ0
  let ψA : xA ⟶ yA := Classical.choice hA
  let ψB : xB ⟶ yB := Classical.choice hB
  have hOuter : (pA.app ⟨S⟩).toFunctor.map ψA ≫ yIso.hom =
      xIso.hom ≫ (pB.app ⟨S⟩).toFunctor.map ψB := Subsingleton.elim _ _
  let ψ : x ⟶ y := ⟨ψA, ψB, hOuter⟩
  have hmap : FwdS.map ψ = φ0 := by
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · exact Subsingleton.elim _ _
    · exact Subsingleton.elim _ _
  exact ⟨ψ, hmap⟩

/-- Under the same hypotheses as the forward comparison theorem, its fibre functor over each scheme is faithful. -/
@[blueprint "_private.HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_forward_fully_faithful.0.HodgeAtoms.Stack.coherentFibreForwardFaithful"]
private theorem coherentFibreForwardFaithful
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
    ∀ S : Scheme.{u}ᵒᵖ, Nonempty (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor).Faithful := by
  intro tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY PQ PA PB W fstW sndW thW c'
    pqFst pqSnd l1 l2 l3a l3b l3c l3d l4a l4b m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID isoC hProjFst hProjSnd S
  let FwdS := ((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor
  letI : IsDiscrete ((schemeStack U).toSchPseudofunctor.obj ⟨S⟩) :=
    StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  letI : IsDiscrete ((schemeStack V).toSchPseudofunctor.obj ⟨S⟩) :=
    StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  letI : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨S⟩) :=
    StackInGroupoids.isDiscrete_ofSheaf_obj _ _
  have hPthin : ∀ {X Y : P.obj ⟨S⟩} (φ ψ : X ⟶ Y), φ = ψ := by
    intro X Y φ ψ
    apply CategoryTheory.Limits.CategoricalPullback.hom_ext
    · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
    · apply CategoryTheory.Limits.CategoricalPullback.hom_ext
      · exact Subsingleton.elim _ _
      · exact Subsingleton.elim _ _
  refine ⟨?_⟩
  constructor
  intro X Y φ ψ h
  exact hPthin φ ψ

/-- The forward comparison functor for the coherent fibre reassociation, assuming the
Y-coherence and that the common 2-isomorphism projects to the canonical `eC1` and `eC2`. -/
@[blueprint "coherent_fibre_forward_fully_faithful"]
theorem coherentFibreForwardFullyFaithful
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
    ∀ S : Scheme.{u}ᵒᵖ, Nonempty (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor).FullyFaithful := by
  intro tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY PQ PA PB W fstW sndW thW c'
    pqFst pqSnd l1 l2 l3a l3b l3c l3d l4a l4b m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID isoC hProjFst hProjSnd S
  let FwdS := ((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor
  have hFull : Nonempty FwdS.Full :=
    coherentFibreForwardFull.{u} f g a b R c e₁ e₂ hCoherence t isoC hProjFst hProjSnd S
  have hFaithful : Nonempty FwdS.Faithful :=
    coherentFibreForwardFaithful.{u} f g a b R c e₁ e₂ hCoherence t isoC hProjFst hProjSnd S
  letI : FwdS.Full := Classical.choice hFull
  letI : FwdS.Faithful := Classical.choice hFaithful
  exact ⟨Functor.FullyFaithful.ofFullyFaithful FwdS⟩

end HodgeAtoms.Stack
