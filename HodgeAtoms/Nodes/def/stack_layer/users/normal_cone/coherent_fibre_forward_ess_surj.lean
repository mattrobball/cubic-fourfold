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

/-- The forward comparison lift from `P = A ×_{h_T} B` to
`h_{R.space} ×_{X ×_Y Z} h_T` is fibrewise essentially surjective when the common
2-isomorphism into the fibre product is compatible with both projections. -/
@[blueprint "coherent_fibre_forward_ess_surj"]
theorem coherentFibreForwardEssSurj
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
    let L1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅ PU ≫ a :=
      l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b
    let M1 : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b
    let R1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅ PU ≫ a :=
      r1 ≪≫ r2 ≪≫ r3 ≪≫ r4
    let N1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅ PV ≫ b :=
      n1 ≪≫ n2 ≪≫ n3 ≪≫ n4
    let MID : (PU ≫ a) ≫ f ⟶ (PV ≫ b) ≫ g :=
      (α_ PU a f).hom ≫ isoY.hom ≫ (α_ PV b g).inv
    (isoC : PA ≫ c ≅ PB ≫ t) →
    (hCompatX : (Bicategory.whiskerRightIso isoC (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)).hom =
      (L1 ≪≫ R1.symm).hom) →
    (hCompatZ : (Bicategory.whiskerRightIso isoC (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)).hom =
      (M1 ≪≫ N1.symm).hom) →
    ∀ S : Scheme.{u}ᵒᵖ, Nonempty (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor).EssSurj := by
  intro tX tZ A B pA pB P fstP sndP fstA fstB PU PV
    s1 s2 s3 s4 s5 s6 s7 t7 t6 t5 t4 t3 t2 t1 isoY
    PQ PA PB W fstW sndW thW c' pqFst pqSnd
    l1 l2 l3a l3b l3c l3d l4a l4b
    m1 m2 m3a m3b m3c m3d m4a m4b
    r1 r2 r3 r4 n1 n2 n3 n4 L1 M1 R1 N1 MID
    isoC hCompatX hCompatZ S
  -- Auxiliary: the counit isomorphism of `R.bicategoricalEquivalence` on the fibre over `S`.
  set εz : ∀ z : W.obj ⟨S⟩,
      ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.obj z ≅ z :=
    fun z =>
      { hom := (R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app z
        inv := (R.bicategoricalEquivalence.counit.inv.as.app ⟨S⟩).toNatTrans.app z
        hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app z)
          R.bicategoricalEquivalence.counit.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app z)
          R.bicategoricalEquivalence.counit.inv_hom_id }
  set ηz : ∀ r : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨S⟩,
      r ≅ ((R.bicategoricalEquivalence.hom ≫ R.bicategoricalEquivalence.inv).app ⟨S⟩).toFunctor.obj r :=
    fun r =>
      { hom := (R.bicategoricalEquivalence.unit.hom.as.app ⟨S⟩).toNatTrans.app r
        inv := (R.bicategoricalEquivalence.unit.inv.as.app ⟨S⟩).toNatTrans.app r
        hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r)
          R.bicategoricalEquivalence.unit.hom_inv_id
        inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r)
          R.bicategoricalEquivalence.unit.inv_hom_id }
  have hSubR : ∀ {r₁ r₂ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨S⟩}
      (u₁ u₂ : r₁ ⟶ r₂), u₁ = u₂ :=
    fun u₁ u₂ => @Subsingleton.elim _ (inferInstanceAs (Subsingleton (_ ⟶ _))) u₁ u₂
  have hInvFaithful : ∀ {z₁ z₂ : W.obj ⟨S⟩} (u₁ u₂ : z₁ ⟶ z₂), u₁ = u₂ := by
    intro z₁ z₂ u₁ u₂
    have hnat₁ := (R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.naturality u₁
    have hnat₂ := (R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.naturality u₂
    have hmap : ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.map u₁ =
        ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.map u₂ := by
      change (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.inv.app ⟨S⟩).toFunctor.map u₁) =
        (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.inv.app ⟨S⟩).toFunctor.map u₂)
      exact congrArg _ (hSubR _ _)
    have h1 : (εz z₁).hom ≫ u₁ = (εz z₁).hom ≫ u₂ := by
      calc (εz z₁).hom ≫ u₁
          = ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.map u₁ ≫
              (εz z₂).hom := hnat₁.symm
        _ = ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom).app ⟨S⟩).toFunctor.map u₂ ≫
              (εz z₂).hom := by rw [hmap]
        _ = (εz z₁).hom ≫ u₂ := hnat₂
    exact (cancel_epi (εz z₁).hom).mp h1
  -- Component formula for `(isoC_S k).fst` from `hCompatX`.
  have hprojX : ∀ k : P.obj ⟨S⟩,
      ((isoC.hom.as.app ⟨S⟩).toNatTrans.app k).fst =
        ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst) ≫
          k.fst.iso.hom := by
    intro k
    have h' : ((isoC.hom.as.app ⟨S⟩).toNatTrans.app k).fst =
        ((L1 ≪≫ R1.symm).hom.as.app ⟨S⟩).toNatTrans.app k :=
      congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app k) hCompatX
    have hR1 : (R1.hom.as.app ⟨S⟩).toNatTrans.app k = k.fst.iso.inv := by
      show ((r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).hom.as.app ⟨S⟩).toNatTrans.app k = _
      rw [show (r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).hom = r1.hom ≫ (r2.hom ≫ (r3.hom ≫ r4.hom)) from rfl]
      show ((r1.hom.as.app ⟨S⟩).toNatTrans.app k ≫
        ((r2.hom.as.app ⟨S⟩).toNatTrans.app k ≫
          ((r3.hom.as.app ⟨S⟩).toNatTrans.app k ≫ (r4.hom.as.app ⟨S⟩).toNatTrans.app k))) = _
      have hr1 : (r1.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hr2 : (r2.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hr4 : (r4.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hr3 : (r3.hom.as.app ⟨S⟩).toNatTrans.app k =
          ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a tX).inv.as.app ⟨S⟩).toNatTrans.app k.fst := rfl
      rw [hr1, hr2, hr3, hr4, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      erw [Category.id_comp, Category.id_comp, Category.comp_id]
    have hR1inv : (R1.inv.as.app ⟨S⟩).toNatTrans.app k = k.fst.iso.hom := by
      have hcomp : (R1.hom.as.app ⟨S⟩).toNatTrans.app k ≫ (R1.inv.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app k) R1.hom_inv_id
      rw [hR1] at hcomp
      have hcomp' : k.fst.iso.inv ≫ k.fst.iso.hom = 𝟙 _ := k.fst.iso.inv_hom_id
      exact (cancel_epi k.fst.iso.inv).mp (hcomp.trans hcomp'.symm)
    have hL1 : (L1.hom.as.app ⟨S⟩).toNatTrans.app k =
        (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst := by
      have hl1 : (l1.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl2 : (l2.hom.as.app ⟨S⟩).toNatTrans.app k =
          (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj k) := rfl
      have hl3a : (l3a.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl3b : (l3b.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl3c : (l3c.hom.as.app ⟨S⟩).toNatTrans.app k =
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj k)).hom.fst := rfl
      have hl3d : (l3d.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl4a : (l4a.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ := rfl
      have hl4b : (l4b.hom.as.app ⟨S⟩).toNatTrans.app k =
          (a.app ⟨S⟩).toFunctor.map ((pqFst.hom.as.app ⟨S⟩).toNatTrans.app k) := rfl
      have hpqFst : (pqFst.hom.as.app ⟨S⟩).toNatTrans.app k = 𝟙 _ :=
        twoFibreProductLift_fstIso_hom_app (a.vcomp f) (b.vcomp g) PU PV isoY ⟨S⟩ k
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
      rw [hl1, hl2, hl3a, hl3b, hl3c, hl3d, hl4a, hl4b, hpqFst]
      repeat erw [Category.id_comp]
      erw [CategoryTheory.Functor.map_id ((a.app ⟨S⟩).toFunctor) _, Category.comp_id]
      rfl
    rw [h']
    change (L1.hom.as.app ⟨S⟩).toNatTrans.app k ≫ (R1.inv.as.app ⟨S⟩).toNatTrans.app k = _
    rw [hL1, hR1inv]
    rfl
  -- Now prove `EssSurj` on the fibre over `S`.
  refine ⟨⟨fun q => ?_⟩⟩
  let r := q.fst
  let s := q.snd
  let w : W.obj ⟨S⟩ := (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.obj r
  let e1r : ((c.app ⟨S⟩).toFunctor.obj r).fst ≅ (a.app ⟨S⟩).toFunctor.obj w.fst :=
    { hom := (e₁.hom.as.app ⟨S⟩).toNatTrans.app r
      inv := (e₁.inv.as.app ⟨S⟩).toNatTrans.app r
      hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r) e₁.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r) e₁.inv_hom_id }
  let e2r : ((c.app ⟨S⟩).toFunctor.obj r).snd ≅ (b.app ⟨S⟩).toFunctor.obj w.snd :=
    { hom := (e₂.hom.as.app ⟨S⟩).toNatTrans.app r
      inv := (e₂.inv.as.app ⟨S⟩).toNatTrans.app r
      hom_inv_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r) e₂.hom_inv_id
      inv_hom_id := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r) e₂.inv_hom_id }
  let qFstIso : ((c.app ⟨S⟩).toFunctor.obj r).fst ≅ ((t.app ⟨S⟩).toFunctor.obj s).fst :=
    ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g).app ⟨S⟩).toFunctor.mapIso q.iso
  let qSndIso : ((c.app ⟨S⟩).toFunctor.obj r).snd ≅ ((t.app ⟨S⟩).toFunctor.obj s).snd :=
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g).app ⟨S⟩).toFunctor.mapIso q.iso
  let pA_obj : A.obj ⟨S⟩ := ⟨w.fst, s, e1r.symm ≪≫ qFstIso⟩
  let pB_obj : B.obj ⟨S⟩ := ⟨w.snd, s, e2r.symm ≪≫ qSndIso⟩
  let p : P.obj ⟨S⟩ := ⟨pA_obj, pB_obj, Iso.refl s⟩
  -- Component formula for `(isoC_S p).snd` from `hCompatZ`.
  have hprojZp :
      ((isoC.hom.as.app ⟨S⟩).toNatTrans.app p).snd =
        ((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
          (b.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd) ≫
          pB_obj.iso.hom := by
    have h' : ((isoC.hom.as.app ⟨S⟩).toNatTrans.app p).snd =
        ((M1 ≪≫ N1.symm).hom.as.app ⟨S⟩).toNatTrans.app p :=
      congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app p) hCompatZ
    have hN1 : (N1.hom.as.app ⟨S⟩).toNatTrans.app p = pB_obj.iso.inv := by
      show ((n1 ≪≫ n2 ≪≫ n3 ≪≫ n4).hom.as.app ⟨S⟩).toNatTrans.app p = _
      rw [show (n1 ≪≫ n2 ≪≫ n3 ≪≫ n4).hom = n1.hom ≫ (n2.hom ≫ (n3.hom ≫ n4.hom)) from rfl]
      show ((n1.hom.as.app ⟨S⟩).toNatTrans.app p ≫
        ((n2.hom.as.app ⟨S⟩).toNatTrans.app p ≫
          ((n3.hom.as.app ⟨S⟩).toNatTrans.app p ≫ (n4.hom.as.app ⟨S⟩).toNatTrans.app p))) = _
      have hn1 : (n1.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hn4 : (n4.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hn3 : (n3.hom.as.app ⟨S⟩).toNatTrans.app p =
          ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} b tZ).inv.as.app ⟨S⟩).toNatTrans.app pB_obj := rfl
      have hn2 : (n2.hom.as.app ⟨S⟩).toNatTrans.app p =
          (tZ.app ⟨S⟩).toFunctor.map (𝟙 s) ≫ 𝟙 _ := by
        change (tZ.app ⟨S⟩).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pA pB).hom.as.app ⟨S⟩).toNatTrans.app p) ≫
            𝟙 _ = _
        rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
        rfl
      rw [hn1, hn2, hn3, hn4, TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      erw [CategoryTheory.Functor.map_id (tZ.app ⟨S⟩).toFunctor _, Category.id_comp,
        Category.id_comp, Category.id_comp, Category.comp_id]
    have hN1inv : (N1.inv.as.app ⟨S⟩).toNatTrans.app p = pB_obj.iso.hom := by
      have hcomp : (N1.hom.as.app ⟨S⟩).toNatTrans.app p ≫ (N1.inv.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ :=
        congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app p) N1.hom_inv_id
      rw [hN1] at hcomp
      have hcomp' : pB_obj.iso.inv ≫ pB_obj.iso.hom = 𝟙 _ := pB_obj.iso.inv_hom_id
      exact (cancel_epi pB_obj.iso.inv).mp (hcomp.trans hcomp'.symm)
    have hM1 : (M1.hom.as.app ⟨S⟩).toNatTrans.app p =
        (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
          (b.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd := by
      have hm1 : (m1.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hm2 : (m2.hom.as.app ⟨S⟩).toNatTrans.app p =
          (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) := rfl
      have hm3a : (m3a.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hm3b : (m3b.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hm3c : (m3c.hom.as.app ⟨S⟩).toNatTrans.app p =
          (b.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd := rfl
      have hm3d : (m3d.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hm4a : (m4a.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      have hm4b : (m4b.hom.as.app ⟨S⟩).toNatTrans.app p =
          (b.app ⟨S⟩).toFunctor.map ((pqSnd.hom.as.app ⟨S⟩).toNatTrans.app p) := rfl
      have hpqSnd : (pqSnd.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
      show ((m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b).hom.as.app ⟨S⟩).toNatTrans.app p = _
      rw [show (m1 ≪≫ m2 ≪≫ m3a ≪≫ m3b ≪≫ m3c ≪≫ m3d ≪≫ m4a ≪≫ m4b).hom =
        m1.hom ≫ (m2.hom ≫ (m3a.hom ≫ (m3b.hom ≫ (m3c.hom ≫ (m3d.hom ≫ (m4a.hom ≫ m4b.hom)))))) from rfl]
      show ((m1.hom.as.app ⟨S⟩).toNatTrans.app p ≫
        ((m2.hom.as.app ⟨S⟩).toNatTrans.app p ≫
          ((m3a.hom.as.app ⟨S⟩).toNatTrans.app p ≫
            ((m3b.hom.as.app ⟨S⟩).toNatTrans.app p ≫
              ((m3c.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                ((m3d.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                  ((m4a.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                    (m4b.hom.as.app ⟨S⟩).toNatTrans.app p))))))) = _
      rw [hm1, hm2, hm3a, hm3b, hm3c, hm3d, hm4a, hm4b, hpqSnd]
      repeat erw [Category.id_comp]
      erw [CategoryTheory.Functor.map_id ((b.app ⟨S⟩).toFunctor) _, Category.comp_id]
      rfl
    rw [h']
    change (M1.hom.as.app ⟨S⟩).toNatTrans.app p ≫ (N1.inv.as.app ⟨S⟩).toNatTrans.app p = _
    rw [hM1, hN1inv]
    rfl
  -- Component formula for `isoY` at `p`.
  have hisoYp :
      (isoY.hom.as.app ⟨S⟩).toNatTrans.app p =
        (f.app ⟨S⟩).toFunctor.map pA_obj.iso.hom ≫
          ((t.app ⟨S⟩).toFunctor.obj s).iso.hom ≫
          (g.app ⟨S⟩).toFunctor.map pB_obj.iso.inv := by
    have hs1 : (s1.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have hs2 : (s2.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have hs3 : (s3.hom.as.app ⟨S⟩).toNatTrans.app p = (f.app ⟨S⟩).toFunctor.map pA_obj.iso.hom := by
      change (f.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} a tX).hom.as.app ⟨S⟩).toNatTrans.app pA_obj) = _
      rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      rfl
    have hs4 : (s4.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have hs5 : (s5.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have hs6 : (s6.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have hs7 : (s7.hom.as.app ⟨S⟩).toNatTrans.app p = ((t.app ⟨S⟩).toFunctor.obj s).iso.hom := by
      change ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f g).hom.as.app ⟨S⟩).toNatTrans.app
          ((t.app ⟨S⟩).toFunctor.obj s) = _
      rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
    have ht7 : (t7.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have ht6 : (t6.hom.as.app ⟨S⟩).toNatTrans.app p =
        ((tZ ≫ g).app ⟨S⟩).toFunctor.map (𝟙 s) := by
      change ((tZ ≫ g).app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} pA pB).hom.as.app ⟨S⟩).toNatTrans.app p) = _
      rw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app]
      rfl
    have ht5 : (t5.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have ht4 : (t4.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have ht3 : (t3.hom.as.app ⟨S⟩).toNatTrans.app p = (g.app ⟨S⟩).toFunctor.map pB_obj.iso.inv := by
      change (g.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} b tZ).inv.as.app ⟨S⟩).toNatTrans.app pB_obj) = _
      rw [TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app]
      rfl
    have ht2 : (t2.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    have ht1 : (t1.hom.as.app ⟨S⟩).toNatTrans.app p = 𝟙 _ := rfl
    show ((s1 ≪≫ s2 ≪≫ s3 ≪≫ s4 ≪≫ s5 ≪≫ s6 ≪≫ s7 ≪≫ t7 ≪≫ t6 ≪≫ t5 ≪≫ t4 ≪≫ t3 ≪≫ t2 ≪≫ t1).hom.as.app ⟨S⟩).toNatTrans.app p = _
    rw [show (s1 ≪≫ s2 ≪≫ s3 ≪≫ s4 ≪≫ s5 ≪≫ s6 ≪≫ s7 ≪≫ t7 ≪≫ t6 ≪≫ t5 ≪≫ t4 ≪≫ t3 ≪≫ t2 ≪≫ t1).hom =
      s1.hom ≫ (s2.hom ≫ (s3.hom ≫ (s4.hom ≫ (s5.hom ≫ (s6.hom ≫ (s7.hom ≫
        (t7.hom ≫ (t6.hom ≫ (t5.hom ≫ (t4.hom ≫ (t3.hom ≫ (t2.hom ≫ t1.hom)))))))))))) from rfl]
    show (s1.hom.as.app ⟨S⟩).toNatTrans.app p ≫
      ((s2.hom.as.app ⟨S⟩).toNatTrans.app p ≫
        ((s3.hom.as.app ⟨S⟩).toNatTrans.app p ≫
          ((s4.hom.as.app ⟨S⟩).toNatTrans.app p ≫
            ((s5.hom.as.app ⟨S⟩).toNatTrans.app p ≫
              ((s6.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                ((s7.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                  ((t7.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                    ((t6.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                      ((t5.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                        ((t4.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                          ((t3.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                            ((t2.hom.as.app ⟨S⟩).toNatTrans.app p ≫
                              (t1.hom.as.app ⟨S⟩).toNatTrans.app p)))))))))))) = _
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, ht7, ht6, ht5, ht4, ht3, ht2, ht1]
    erw [CategoryTheory.Functor.map_id ((tZ ≫ g).app ⟨S⟩).toFunctor _]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  -- Show `(PQ_S p).iso = w.iso`, giving `φw : PQ_S p ≅ w` with `fst = 𝟙`, `snd = 𝟙`.
  have hCohR : (f.app ⟨S⟩).toFunctor.map e1r.hom ≫ w.iso.hom =
      ((c.app ⟨S⟩).toFunctor.obj r).iso.hom ≫ (g.app ⟨S⟩).toFunctor.map e2r.hom := by
    have h := congrArg (fun m => (m.as.app ⟨S⟩).toNatTrans.app r) hCoherence
    change (f.app ⟨S⟩).toFunctor.map e1r.hom ≫
        (𝟙 _ ≫ (𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} (a.vcomp f) (b.vcomp g)).hom.as.app ⟨S⟩).toNatTrans.app w ≫ 𝟙 _) ≫ 𝟙 _) =
      𝟙 _ ≫ ((TauCeti.Stack.twoFiberProduct.iso.{u + 1, u} f g).hom.as.app ⟨S⟩).toNatTrans.app ((c.app ⟨S⟩).toFunctor.obj r) ≫
        𝟙 _ ≫ (g.app ⟨S⟩).toFunctor.map e2r.hom at h
    erw [TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app,
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app] at h
    repeat erw [Category.id_comp] at h
    repeat erw [Category.comp_id] at h
    exact h
  have hPQiso : ((PQ.app ⟨S⟩).toFunctor.obj p).iso.hom = w.iso.hom := by
    have h1 : ((PQ.app ⟨S⟩).toFunctor.obj p).iso.hom = (isoY.hom.as.app ⟨S⟩).toNatTrans.app p := by
      erw [twoFibreProductLift_app_obj_iso_hom, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [h1, hisoYp]
    change (f.app ⟨S⟩).toFunctor.map (e1r.inv ≫ qFstIso.hom) ≫
        ((t.app ⟨S⟩).toFunctor.obj s).iso.hom ≫
        (g.app ⟨S⟩).toFunctor.map (qSndIso.inv ≫ e2r.hom) = w.iso.hom
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc]
    have hqw : (f.app ⟨S⟩).toFunctor.map qFstIso.hom ≫ ((t.app ⟨S⟩).toFunctor.obj s).iso.hom =
        ((c.app ⟨S⟩).toFunctor.obj r).iso.hom ≫ (g.app ⟨S⟩).toFunctor.map qSndIso.hom :=
      q.iso.hom.w
    rw [reassoc_of% hqw]
    have hinv : (g.app ⟨S⟩).toFunctor.map qSndIso.hom ≫ (g.app ⟨S⟩).toFunctor.map qSndIso.inv = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp, qSndIso.hom_inv_id, CategoryTheory.Functor.map_id]
    rw [reassoc_of% hinv, ← hCohR]
    erw [← CategoryTheory.Functor.map_comp_assoc, e1r.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  let φw : (PQ.app ⟨S⟩).toFunctor.obj p ≅ w :=
    { hom := ⟨𝟙 _, 𝟙 _, by
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact hPQiso.symm⟩
      inv := ⟨𝟙 _, 𝟙 _, by
        erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
        exact hPQiso⟩
      hom_inv_id := by
        apply Limits.CategoricalPullback.hom_ext
        · exact Category.id_comp _
        · exact Category.id_comp _
      inv_hom_id := by
        apply Limits.CategoricalPullback.hom_ext
        · exact Category.id_comp _
        · exact Category.id_comp _ }
  let k₁Iso : (PA.app ⟨S⟩).toFunctor.obj p ≅ r :=
    (R.bicategoricalEquivalence.inv.app ⟨S⟩).toFunctor.mapIso φw ≪≫ (ηz r).symm
  have hRk₁ : (R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map k₁Iso.hom =
      (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom ≫ φw.hom :=
    hInvFaithful _ _
  have hcomm : (c.app ⟨S⟩).toFunctor.map k₁Iso.hom ≫ q.iso.hom =
      (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj p).iso.hom ≫
        (t.app ⟨S⟩).toFunctor.map (𝟙 s) := by
    erw [(t.app ⟨S⟩).toFunctor.map_id, Category.comp_id]
    have hisoC : (((twoFibreProductLift.{u, u + 1} c t PA PB isoC).app ⟨S⟩).toFunctor.obj p).iso.hom =
        (isoC.hom.as.app ⟨S⟩).toNatTrans.app p := by
      erw [twoFibreProductLift_app_obj_iso_hom, eqToHom_refl, eqToHom_refl,
        Category.id_comp, Category.comp_id]
    rw [hisoC]
    apply Limits.CategoricalPullback.hom_ext
    · -- `.fst` component
      have hnat1 := (e₁.hom.as.app ⟨S⟩).toNatTrans.naturality k₁Iso.hom
      have hnat1' : ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).fst ≫ e1r.hom =
          (e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
            (a.app ⟨S⟩).toFunctor.map ((R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map k₁Iso.hom).fst :=
        hnat1
      rw [hRk₁] at hnat1'
      have hfstφ : ((εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom ≫ φw.hom).fst =
          (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.fst := by
        change (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.fst ≫ 𝟙 _ = _
        exact Category.comp_id _
      rw [hfstφ] at hnat1'
      have hLHS : ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom ≫ q.iso.hom).fst =
          ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).fst ≫ qFstIso.hom := rfl
      rw [hLHS, hprojX p]
      change ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).fst ≫ qFstIso.hom =
        ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
          (a.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.fst) ≫
          (e1r.inv ≫ qFstIso.hom)
      erw [← hnat1', Category.assoc, e1r.hom_inv_id_assoc]
      rfl
    · -- `.snd` component
      have hnat2 := (e₂.hom.as.app ⟨S⟩).toNatTrans.naturality k₁Iso.hom
      have hnat2' : ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).snd ≫ e2r.hom =
          (e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
            (b.app ⟨S⟩).toFunctor.map ((R.bicategoricalEquivalence.hom.app ⟨S⟩).toFunctor.map k₁Iso.hom).snd :=
        hnat2
      rw [hRk₁] at hnat2'
      have hsndφ : ((εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom ≫ φw.hom).snd =
          (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd := by
        change (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd ≫ 𝟙 _ = _
        exact Category.comp_id _
      rw [hsndφ] at hnat2'
      have hLHS : ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom ≫ q.iso.hom).snd =
          ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).snd ≫ qSndIso.hom := rfl
      rw [hLHS, hprojZp]
      change ((c.app ⟨S⟩).toFunctor.map k₁Iso.hom).snd ≫ qSndIso.hom =
        ((e₂.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj p) ≫
          (b.app ⟨S⟩).toFunctor.map (εz ((PQ.app ⟨S⟩).toFunctor.obj p)).hom.snd) ≫
          (e2r.inv ≫ qSndIso.hom)
      erw [← hnat2', Category.assoc, e2r.hom_inv_id_assoc]
      rfl
  refine ⟨p, ⟨{
    hom := ⟨k₁Iso.hom, 𝟙 s, hcomm⟩
    inv := ⟨k₁Iso.inv, 𝟙 s, by
      erw [(t.app ⟨S⟩).toFunctor.map_id, Category.comp_id]
      have h1 := congrArg ((c.app ⟨S⟩).toFunctor.map k₁Iso.inv ≫ ·) hcomm
      erw [← CategoryTheory.Functor.map_comp_assoc, k₁Iso.inv_hom_id,
        CategoryTheory.Functor.map_id, Category.id_comp,
        (t.app ⟨S⟩).toFunctor.map_id, Category.comp_id] at h1
      exact h1.symm⟩
    hom_inv_id := by
      apply Limits.CategoricalPullback.hom_ext
      · exact k₁Iso.hom_inv_id
      · exact Category.id_comp _
    inv_hom_id := by
      apply Limits.CategoricalPullback.hom_ext
      · exact k₁Iso.inv_hom_id
      · exact Category.id_comp _ }⟩⟩

end HodgeAtoms.Stack
