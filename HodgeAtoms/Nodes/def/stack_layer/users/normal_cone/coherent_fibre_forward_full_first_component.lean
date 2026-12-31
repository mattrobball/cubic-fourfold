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

/-- For every scheme S, objects x and y of P(S), and morphism between their images under the forward comparison, there is a morphism from x.fst to y.fst in A(S). -/
@[blueprint "coherent_fibre_forward_full_first_component"]
theorem coherentFibreForwardFullFirstComponent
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
      Nonempty (x.fst ⟶ y.fst) := by
  intro tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY
    PQ PA PB W fstW sndW thW c' pqFst pqSnd
    l1 l2 l3a l3b l3c l3d l4a l4b
    m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 eC1 eC2 L1 R1 M1 N1 MID
    isoC hProjFst hProjSnd S x y φ
  obtain ⟨φR, φT, φw⟩ := φ
  -- `εz z`: the counit component of the equivalence of `R` at `z` in the fibre of `W` over `S`
  set εz : ∀ z : (W.obj ⟨S⟩),
      ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj z ≅
        z :=
    fun z => { hom := (R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app z
               inv := (R.bicategoricalEquivalence.counit.inv.as.app ⟨S⟩).toNatTrans.app z
               hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app z)
                 R.bicategoricalEquivalence.counit.hom_inv_id
               inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app z)
                 R.bicategoricalEquivalence.counit.inv_hom_id } with hεz
  -- the morphism of the fibre of `W` over `S` obtained from `φR` through the equivalence of `R`
  set step1 : (PQ.app ⟨S⟩).toFunctor.obj x ⟶
      ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj
        ((PQ.app ⟨S⟩).toFunctor.obj x) :=
    (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).inv with hstep1
  set step2 : ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj
        ((PQ.app ⟨S⟩).toFunctor.obj x) ⟶
      ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj
        ((PQ.app ⟨S⟩).toFunctor.obj y) :=
    (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map φR with hstep2
  set step3 : ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj
        ((PQ.app ⟨S⟩).toFunctor.obj y) ⟶
      (PQ.app ⟨S⟩).toFunctor.obj y :=
    (εz ((PQ.app ⟨S⟩).toFunctor.obj y)).hom with hstep3
  set ψ : (PQ.app ⟨S⟩).toFunctor.obj x ⟶ (PQ.app ⟨S⟩).toFunctor.obj y :=
    step1 ≫ step2 ≫ step3 with hψ
  -- the identification of the `X`-component of the image under `isoC` with `e_x`
  have hproj : ∀ k : P.obj ⟨S⟩,
      (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj k).iso.hom.fst =
      ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) ≫
        (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst) ≫
        k.fst.iso.hom := by
    intro k
    -- the component of `hProjFst` at `k`
    have h := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app k) hProjFst
    have h' : ((isoC.hom.as.app ⟨S⟩).toNatTrans.app k).fst =
        (eC1.hom.as.app ⟨S⟩).toNatTrans.app k := h
    -- the first projection of the fibre of `P` over `S`
    have hπ : ∀ z : (P.obj ⟨S⟩), ((fstP.app ⟨S⟩).toFunctor.obj z) = z.fst := fun _ => rfl
    -- the first projection of the fibre of `W` over `S`
    have hπW : ∀ ⦃z₁ z₂ : (W.obj ⟨S⟩)⦄ (m : z₁ ⟶ z₂),
        ((fstW.app ⟨S⟩).toFunctor.map m) = m.fst := fun _ _ _ => rfl
    -- the component of `R1.hom` at `k` is the inverse of the structure isomorphism of `k.fst`
    have hr1 : (r1.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
    have hr2 : (r2.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
    have hr4 : (r4.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
    have hr3 : (r3.hom.as.app ⟨S⟩).toNatTrans.app k =
        ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a tX).inv.as.app ⟨S⟩).toNatTrans.app (k.fst) := rfl
    have hR1 : (R1.hom.as.app ⟨S⟩).toNatTrans.app k = k.fst.iso.inv := by
      show ((r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).hom.as.app ⟨S⟩).toNatTrans.app k = _
      rw [show (r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).hom = r1.hom ≫ (r2.hom ≫ (r3.hom ≫ r4.hom)) from rfl]
      show ((r1.hom.as.app ⟨S⟩).toNatTrans.app k ≫
        ((r2.hom.as.app ⟨S⟩).toNatTrans.app k ≫
          ((r3.hom.as.app ⟨S⟩).toNatTrans.app k ≫ (r4.hom.as.app ⟨S⟩).toNatTrans.app k))) = _
      rw [hr1, hr2, hr3, hr4, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    -- the component of `L1.hom` at `k`
    have hpqFst : (pqFst.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ :=
      twoFibreProductLift_fstIso_hom_app (a.vcomp f) (b.vcomp g) PU PV isoY ⟨S⟩ k
    have hL1 : (L1.hom.as.app ⟨S⟩).toNatTrans.app k =
        (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst := by
      have hl1 : (l1.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl2 : (l2.hom.as.app ⟨S⟩).toNatTrans.app k =
          (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) := rfl
      have hl3a : (l3a.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl3b : (l3b.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl3c : (l3c.hom.as.app ⟨S⟩).toNatTrans.app k =
          (a.app ⟨S⟩).toFunctor.map ((fstW.app ⟨S⟩).toFunctor.map
            ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
              ((PQ.app ⟨S⟩).toFunctor.obj k))) := rfl
      have hcounitfst : ((fstW.app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
            ((PQ.app ⟨S⟩).toFunctor.obj k))) =
        (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst := by
        rw [show (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom =
          (R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app
            ((PQ.app ⟨S⟩).toFunctor.obj k) from rfl]
        exact hπW _
      have hl3d : (l3d.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl4a : (l4a.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl4b : (l4b.hom.as.app ⟨S⟩).toNatTrans.app k =
          (a.app ⟨S⟩).toFunctor.map ((pqFst.hom.as.app ⟨S⟩).toNatTrans.app k) := rfl
      show ((l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b).hom.as.app ⟨S⟩).toNatTrans.app k = _
      rw [show (l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b).hom =
        l1.hom ≫ (l2.hom ≫ (l3a.hom ≫ (l3b.hom ≫ (l3c.hom ≫ (l3d.hom ≫ (l4a.hom ≫ l4b.hom)))))) from rfl]
      show ((l1.hom.as.app ⟨S⟩).toNatTrans.app k ≫
        ((l2.hom.as.app ⟨S⟩).toNatTrans.app k ≫
          ((l3a.hom.as.app ⟨S⟩).toNatTrans.app k ≫
            ((l3b.hom.as.app ⟨S⟩).toNatTrans.app k ≫
              ((l3c.hom.as.app ⟨S⟩).toNatTrans.app k ≫
                ((l3d.hom.as.app ⟨S⟩).toNatTrans.app k ≫
                  ((l4a.hom.as.app ⟨S⟩).toNatTrans.app k ≫
                    (l4b.hom.as.app ⟨S⟩).toNatTrans.app k))))))) = _
      rw [hl1, hl2, hl3a, hl3b, hl3c, hcounitfst, hl3d, hl4a, hl4b, hpqFst]
      erw [Category.id_comp]
      erw [Category.id_comp]
      erw [Category.id_comp]
      erw [Category.id_comp]
      erw [Category.id_comp]
      erw [CategoryTheory.Functor.map_id ((a.app ⟨S⟩).toFunctor)
        (((PQ ≫ fstW).app ⟨S⟩).toFunctor.obj k)]
      conv =>
        lhs
        erw [Category.comp_id]
      exact Eq.refl _
    have h5 : (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj k).iso.hom.fst ≫
        k.fst.iso.inv =
        (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst := by
      show ((isoC.hom.as.app ⟨S⟩).toNatTrans.app k).fst ≫ k.fst.iso.inv = _
      rw [h']
      -- Cancel `R1⁻¹ ≫ R1` in the hom-category, then evaluate at `k`.
      have hEC : eC1 = L1 ≪≫ R1.symm := by
        rw [show eC1 = l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b ≪≫ R1.symm from rfl]
        rw [show L1 = l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b from rfl]
        simp only [Iso.trans_assoc]
      have h2 : eC1.hom ≫ R1.hom = L1.hom := by
        rw [hEC]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      have h2app := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app k) h2
      rw [← hR1]
      exact h2app.trans hL1
    have h7 : (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj k).iso.hom.fst =
        ((((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj k).iso.hom.fst ≫
          k.fst.iso.inv) ≫ k.fst.iso.hom := by
      conv =>
        rhs
        erw [Category.assoc]
      erw [Iso.inv_hom_id, Category.comp_id]
    rw [h7, h5]
    rfl
  have hprojx := hproj x
  have hprojy := hproj y
  -- the square in the fibre of `X` over `S`
  have hsquare : (((c.app ⟨S⟩).toFunctor.map φR).fst ≫
        ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj y)).hom.fst)) =
      (((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst)) ≫
        (a.app ⟨S⟩).toFunctor.map ψ.fst := by
    -- the naturality of the component of `e₁` at `φR`
    have hnat := (e₁.hom.as.app ⟨S⟩).toNatTrans.naturality φR
    have hn : ((c.app ⟨S⟩).toFunctor.map φR).fst ≫
        (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y) =
      (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
        (a.app ⟨S⟩).toFunctor.map ((R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map φR).fst :=
      hnat
    -- the first component of `ψ` is the transport of the first component of `hom(φR)`
    have hid : (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst ≫
        (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).inv.fst = 𝟙 _ := by
      show (((εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom ≫
        (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).inv).fst) =
        (𝟙 ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj
          ((PQ.app ⟨S⟩).toFunctor.obj x)).fst
      exact congrArg (CategoryTheory.Limits.CategoricalPullback.Hom.fst)
        (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom_inv_id
    have hkey : (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst ≫ ψ.fst =
        ((R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map φR).fst ≫
          (εz ((PQ.app ⟨S⟩).toFunctor.obj y)).hom.fst := by
      rw [hψ, hstep1, hstep2, hstep3]
      show ((εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst ≫
        (((εz ((PQ.app ⟨S⟩).toFunctor.obj x)).inv.fst ≫
          (((R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map φR).fst ≫
            (εz ((PQ.app ⟨S⟩).toFunctor.obj y)).hom.fst)))) = _
      rw [← Category.assoc, hid, Category.id_comp]
      rfl
    erw [(Category.assoc _ _ _).symm, hn]
    conv =>
      lhs
      erw [Category.assoc, ← Functor.map_comp, ← hkey, Functor.map_comp]
    exact (Category.assoc _ _ _).symm
  refine ⟨⟨ψ.fst, φT, ?_⟩⟩
  have hφw0 := congrArg (fun m => m.fst) φw
  have hφw : ((c.app ⟨S⟩).toFunctor.map φR).fst ≫
      (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj y).iso.hom.fst =
    (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj x).iso.hom.fst ≫
      ((t.app ⟨S⟩).toFunctor.map φT).fst := hφw0
  rw [hproj y, hproj x] at hφw
  -- both sides now start with the same `X`-component `σx`; reassociate and paste the square
  conv at hφw =>
    lhs
    erw [← Category.assoc, hsquare, Category.assoc]
  conv at hφw =>
    rhs
    erw [Category.assoc]
  set σx :=
      (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj x) ≫
        (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst
  -- `σx` is an isomorphism, so it cancels on the left
  let eComp : (c ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨S⟩ ≅
      (R.bicategoricalEquivalence.hom ≫ (fstW ≫ a)).app ⟨S⟩ :=
    { hom := e₁.hom.as.app ⟨S⟩
      inv := e₁.inv.as.app ⟨S⟩
      hom_inv_id := by
        have h := congrArg (fun m => m.as.app ⟨S⟩) e₁.hom_inv_id
        rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
        exact h
      inv_hom_id := by
        have h := congrArg (fun m => m.as.app ⟨S⟩) e₁.inv_hom_id
        rw [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
          Pseudofunctor.StrongTrans.homCategory_id_as_app] at h
        exact h }
  haveI hE : IsIso ((Cat.Hom.toNatIso eComp).hom.app ((PA.app ⟨S⟩).toFunctor.obj x)) := by
    infer_instance
  haveI hFst : IsIso (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst := by
    haveI : IsIso (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom := Iso.isIso_hom _
    exact Functor.map_isIso ((fstW.app ⟨S⟩).toFunctor)
      (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom
  haveI hA : IsIso ((a.app ⟨S⟩).toFunctor.map
      (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst) :=
    Functor.map_isIso ((a.app ⟨S⟩).toFunctor)
      (εz ((PQ.app ⟨S⟩).toFunctor.obj x)).hom.fst
  haveI hσ : IsIso σx := by
    dsimp [σx]
    exact IsIso.comp_isIso' hE hA
  exact (cancel_epi σx).mp hφw