module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_A_pasting
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_compatible_iso
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_forward_ess_surj
import HodgeAtoms.Nodes.def.stack_layer.users.normal_cone.coherent_fibre_forward_fully_faithful
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Let `f : X ⟶ Y` and `g : Z ⟶ Y`, and let `a : h_U ⟶ X` and `b : h_V ⟶ Z`.
`R` represents the 2-fibre product of `a ≫ f` and `b ≫ g`; `c` maps its represented stack to
`X ×_Y Z`. The isomorphisms `e₁` and `e₂` identify the composites of `c` to `X` and `Z` with
the corresponding composites through the projections of the represented atlas fibre product
and then `a` and `b`. The hypothesis `hCoherence` requires these identifications to agree over
`Y` with the canonical 2-fibre-product coherence.

For `t : h_T ⟶ X ×_Y Z`, the two test fibres are `h_U ×_X h_T` and `h_V ×_Z h_T`, formed using
`a` and the `X` projection of `t`, and `b` and the `Z` projection of `t`. Their maps to `h_T`
are paired by the iterated 2-fibre product in the source of `E`. The result is equivalent to
the test fibre of `c` along `t`, and the displayed 2-isomorphism identifies the projections to
`h_T` through the first test fibre. -/
@[blueprint "coherent_fibre_reassociation_equivalence"]
theorem coherentFibreReassociationEquivalence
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
    let pA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a tX
    let pB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b tZ
    ∃ E : Bicategory.Equivalence
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB)
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} c t),
      Nonempty (E.hom ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t ≅
        TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB ≫ pA) := by
  dsimp only
  let tX := t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g
  let tZ := t ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g
  let A := TauCeti.Stack.twoFiberProduct.{u + 1, u} a tX
  let B := TauCeti.Stack.twoFiberProduct.{u + 1, u} b tZ
  let pA := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a tX
  let pB := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} b tZ
  let P := TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB
  let C := TauCeti.Stack.twoFiberProduct.{u + 1, u} c t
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
    Bicategory.whiskerLeftIso PQ
      (α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (fstW ≫ a)).symm
  let l3c : PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (fstW ≫ a)) ≅
      PQ ≫ (𝟙 W ≫ (fstW ≫ a)) :=
    Bicategory.whiskerLeftIso PQ
      (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit (fstW ≫ a))
  let l3d : PQ ≫ (𝟙 W ≫ (fstW ≫ a)) ≅ PQ ≫ (fstW ≫ a) :=
    Bicategory.whiskerLeftIso PQ (Bicategory.leftUnitor (fstW ≫ a))
  let l4a : PQ ≫ (fstW ≫ a) ≅ (PQ ≫ fstW) ≫ a := (α_ PQ fstW a).symm
  let l4b : (PQ ≫ fstW) ≫ a ≅ PU ≫ a := Bicategory.whiskerRightIso pqFst a
  let r1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
      PB ≫ (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
    α_ PB t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g)
  let r2 : PB ≫ (t ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) ≅
      fstP ≫ (pA ≫ tX) :=
    α_ fstP pA tX
  let r3 : fstP ≫ (pA ≫ tX) ≅ fstP ≫ (fstA ≫ a) :=
    Bicategory.whiskerLeftIso fstP (twoFibreProductComm.{u, u + 1} a tX).symm
  let r4 : fstP ≫ (fstA ≫ a) ≅ PU ≫ a := (α_ fstP fstA a).symm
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
    Bicategory.whiskerLeftIso PQ
      (α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (sndW ≫ b)).symm
  let m3c : PQ ≫ ((R.bicategoricalEquivalence.inv ≫ R.bicategoricalEquivalence.hom) ≫ (sndW ≫ b)) ≅
      PQ ≫ (𝟙 W ≫ (sndW ≫ b)) :=
    Bicategory.whiskerLeftIso PQ
      (Bicategory.whiskerRightIso R.bicategoricalEquivalence.counit (sndW ≫ b))
  let m3d : PQ ≫ (𝟙 W ≫ (sndW ≫ b)) ≅ PQ ≫ (sndW ≫ b) :=
    Bicategory.whiskerLeftIso PQ (Bicategory.leftUnitor (sndW ≫ b))
  let m4a : PQ ≫ (sndW ≫ b) ≅ (PQ ≫ sndW) ≫ b := (α_ PQ sndW b).symm
  let m4b : (PQ ≫ sndW) ≫ b ≅ PV ≫ b := Bicategory.whiskerRightIso pqSnd b
  let n1 : (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
      PB ≫ tZ :=
    α_ PB t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g)
  let n2 : PB ≫ tZ ≅ sndP ≫ (pB ≫ tZ) :=
    Bicategory.whiskerRightIso (twoFibreProductComm.{u, u + 1} pA pB) tZ ≪≫
      α_ sndP pB tZ
  let n3 : sndP ≫ (pB ≫ tZ) ≅ sndP ≫ (fstB ≫ b) :=
    Bicategory.whiskerLeftIso sndP (twoFibreProductComm.{u, u + 1} b tZ).symm
  let n4 : sndP ≫ (fstB ≫ b) ≅ PV ≫ b := (α_ sndP fstB b).symm
  let eC₁ : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g ≅
      (PB ≫ t) ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g :=
    l1 ≪≫ l2 ≪≫ l3a ≪≫ l3b ≪≫ l3c ≪≫ l3d ≪≫ l4a ≪≫ l4b ≪≫
      (r1 ≪≫ r2 ≪≫ r3 ≪≫ r4).symm
  let eC₂ : (PA ≫ c) ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g ≅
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
  have hR1 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((R1.hom.as.app ⟨S⟩).toNatTrans.app y) =
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv := by
    intro S y
    change 𝟙 _ ≫ 𝟙 _ ≫ (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv ≫ 𝟙 _ = _
    simp only [Category.id_comp, Category.comp_id]
  have hn4inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((n4.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hn1inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((n1.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hn3inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((n3.inv.as.app ⟨S⟩).toNatTrans.app y) =
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom := by
    intro S y; rfl
  have hn2inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((n2.inv.as.app ⟨S⟩).toNatTrans.app y) =
        ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv) := by
    intro S y
    change 𝟙 _ ≫ ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv) = _
    simp only [Category.id_comp]
  have hN1inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((N1.inv.as.app ⟨S⟩).toNatTrans.app y) =
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom ≫
          ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv) := by
    intro S y
    simp only [N1, Iso.trans_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    rw [hn4inv, hn3inv, hn2inv, hn1inv]
    erw [Category.id_comp, Category.comp_id]
    rfl
  have hs3 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s3.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((f.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom) := by
    intro S y
    have e1 : (s3.hom.as.app ⟨S⟩) =
        (fstP.app ⟨S⟩) ◁ ((twoFibreProductComm.{u, u + 1} a tX).hom.as.app ⟨S⟩ ▷ (f.app ⟨S⟩)) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    have h : ((twoFibreProductComm.{u, u + 1} a tX).hom.as.app ⟨S⟩).toNatTrans.app
        ((fstP.app ⟨S⟩).toFunctor.obj y) =
        (((fstP.app ⟨S⟩).toFunctor.obj y).iso.hom) :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ _ _
    rw [h]
    rfl
  have hs1 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s1.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hs2 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s2.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (s2.hom.as.app ⟨S⟩) = (fstP.app ⟨S⟩) ◁ ((α_ fstA a f).inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
    rfl
  have hs4 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s4.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (s4.hom.as.app ⟨S⟩) = (fstP.app ⟨S⟩) ◁ ((α_ pA tX f).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
  have hs5 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s5.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hs6 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s6.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (s6.hom.as.app ⟨S⟩) = ((fstP ≫ pA).app ⟨S⟩) ◁ ((α_ t (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
    rfl
  have hs7 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((s7.hom.as.app ⟨S⟩).toNatTrans.app y) =
        (((t.app ⟨S⟩).toFunctor.obj ((PB.app ⟨S⟩).toFunctor.obj y))).iso.hom := by
    intro S y
    have e1 : (s7.hom.as.app ⟨S⟩) =
        ((fstP ≫ pA).app ⟨S⟩) ◁
          (t.app ⟨S⟩ ◁ (twoFibreProductComm.{u, u + 1} f g).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    have h : ((twoFibreProductComm.{u, u + 1} f g).hom.as.app ⟨S⟩).toNatTrans.app
        ((t.app ⟨S⟩).toFunctor.obj ((PB.app ⟨S⟩).toFunctor.obj y)) =
        (((t.app ⟨S⟩).toFunctor.obj ((PB.app ⟨S⟩).toFunctor.obj y))).iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ _ _
    rw [h]
  have ht7 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t7.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (t7.hom.as.app ⟨S⟩) = ((fstP ≫ pA).app ⟨S⟩) ◁ ((α_ t (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
    rfl
  have ht6 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t6.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.hom)) := by
    intro S y
    have e1 : (t6.hom.as.app ⟨S⟩) =
        ((twoFibreProductComm.{u, u + 1} pA pB).hom.as.app ⟨S⟩ ▷ ((tZ ≫ g).app ⟨S⟩)) := by rfl
    rw [e1]
    simp only [Cat.whiskerRight_app]
    have h : ((twoFibreProductComm.{u, u + 1} pA pB).hom.as.app ⟨S⟩).toNatTrans.app y =
        y.iso.hom :=
      TauCeti.Stack.twoFiberProduct.iso_hom_as_app_toNatTrans_app _ _ _ _
    rw [h]
    rfl
  have ht5 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t5.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have ht4 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t4.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (t4.hom.as.app ⟨S⟩) = (sndP.app ⟨S⟩) ◁ ((α_ pB tZ g).inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
  have ht3 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t3.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((g.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv) := by
    intro S y
    have e1 : (t3.hom.as.app ⟨S⟩) =
        (sndP.app ⟨S⟩) ◁ ((twoFibreProductComm.{u, u + 1} b tZ).inv.as.app ⟨S⟩ ▷ (g.app ⟨S⟩)) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    have h : ((twoFibreProductComm.{u, u + 1} b tZ).inv.as.app ⟨S⟩).toNatTrans.app
        ((sndP.app ⟨S⟩).toFunctor.obj y) =
        (((sndP.app ⟨S⟩).toFunctor.obj y).iso.inv) :=
      TauCeti.Stack.twoFiberProduct.iso_inv_as_app_toNatTrans_app _ _ _ _
    rw [h]
    rfl
  have ht2 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t2.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (t2.hom.as.app ⟨S⟩) = (sndP.app ⟨S⟩) ◁ ((α_ fstB b g).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
    rfl
  have ht1 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((t1.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hIsoY : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((isoY.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((f.app ⟨S⟩).toFunctor.map
            (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom) ≫
          (((t.app ⟨S⟩).toFunctor.obj ((PB.app ⟨S⟩).toFunctor.obj y))).iso.hom ≫
            ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.hom)) ≫
              ((g.app ⟨S⟩).toFunctor.map
                (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv) := by
    intro S y
    simp only [isoY, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    rw [hs1, hs2, hs3, hs4, hs5, hs6, hs7, ht7, ht6, ht5, ht4, ht3, ht2, ht1]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hB : (α_ (PB ≫ t) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
        ((PB ≫ t) ◁ (twoFibreProductComm.{u, u + 1} f g).hom) ≫
          (α_ (PB ≫ t) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv =
      (R1.hom ▷ f) ≫ MID ≫ (N1.inv ▷ g) := by
    ext ⟨S⟩ y
    have hF1 : ((f.app ⟨S⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv) ≫
        ((f.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      erw [CategoryTheory.Iso.inv_hom_id]
      erw [CategoryTheory.Functor.map_id]
    have hG1 : ((g.app ⟨S⟩).toFunctor.map
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv) ≫
        ((g.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      erw [CategoryTheory.Iso.inv_hom_id]
      erw [CategoryTheory.Functor.map_id]
    have hG2 : ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.hom)) ≫
        ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv)) = 𝟙 _ := by
      rw [← CategoryTheory.Functor.map_comp]
      rw [← CategoryTheory.Functor.map_comp]
      erw [CategoryTheory.Iso.hom_inv_id]
      repeat erw [CategoryTheory.Functor.map_id]
    change 𝟙 _ ≫
        (((t.app ⟨S⟩).toFunctor.obj ((PB.app ⟨S⟩).toFunctor.obj y))).iso.hom ≫ 𝟙 _ =
        ((f.app ⟨S⟩).toFunctor.map ((R1.hom.as.app ⟨S⟩).toNatTrans.app y)) ≫
            (𝟙 _ ≫ ((isoY.hom.as.app ⟨S⟩).toNatTrans.app y) ≫ 𝟙 _) ≫
                ((g.app ⟨S⟩).toFunctor.map ((N1.inv.as.app ⟨S⟩).toNatTrans.app y))
    rw [hR1, hN1inv, hIsoY]
    erw [CategoryTheory.Functor.map_comp]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    repeat erw [← Category.assoc]
    erw [hF1]
    erw [Category.id_comp]
    repeat erw [Category.assoc]
    have hMid : ((g.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.inv) ≫
        (((g.app ⟨S⟩).toFunctor.map
          (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} pA pB).app ⟨S⟩).toFunctor.obj y).iso.hom) ≫
            ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv))) =
        ((g.app ⟨S⟩).toFunctor.map ((tZ.app ⟨S⟩).toFunctor.map y.iso.inv)) := by
      erw [← Category.assoc]
      erw [hG1]
      erw [Category.id_comp]
      rfl
    erw [hMid]
    erw [hG2]
    erw [Category.comp_id]
  have hl1 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l1.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hl2 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l2.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    have e1 : (l2.hom.as.app ⟨S⟩) = (PA.app ⟨S⟩) ◁ (e₁.hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app]
    rfl
  have hl3a : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l3a.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hl3b : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l3b.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (l3b.hom.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (fstW ≫ a)).inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
  have hl3c : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l3c.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a).app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app ((PQ.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    have e1 : (l3c.hom.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩ ▷ ((fstW ≫ a).app ⟨S⟩))) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    rfl
  have hl3d : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l3d.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (l3d.hom.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((Bicategory.leftUnitor (fstW ≫ a)).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp [Cat.whiskerLeft_app, Cat.leftUnitor_hom_app, Cat.leftUnitor_hom_toNatTrans]
    rfl
  have hl4a : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l4a.hom.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hl4b : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((l4b.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((a.app ⟨S⟩).toFunctor.map ((pqFst.hom.as.app ⟨S⟩).toNatTrans.app y)) := by
    intro S y
    have e1 : (l4b.hom.as.app ⟨S⟩) = (pqFst.hom.as.app ⟨S⟩ ▷ (a.app ⟨S⟩)) := by rfl
    rw [e1]
    simp only [Cat.whiskerRight_app]
    rfl
  have hL1 : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((L1.hom.as.app ⟨S⟩).toNatTrans.app y) =
        ((e₁.hom.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y)) ≫
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ a).app ⟨S⟩).toFunctor.map
            ((R.bicategoricalEquivalence.counit.hom.as.app ⟨S⟩).toNatTrans.app ((PQ.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    simp only [L1, Iso.trans_hom, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    rw [hl1, hl2, hl3a, hl3b, hl3c, hl3d, hl4a, hl4b]
    have hpq : (pqFst.hom.as.app ⟨S⟩).toNatTrans.app y = 𝟙 _ := by rfl
    erw [hpq]
    erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hm4binv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m4b.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (m4b.inv.as.app ⟨S⟩) = (pqSnd.inv.as.app ⟨S⟩ ▷ (b.app ⟨S⟩)) := by rfl
    rw [e1]
    simp only [Cat.whiskerRight_app]
    have hpq : (pqSnd.inv.as.app ⟨S⟩).toNatTrans.app y = 𝟙 _ := by rfl
    rw [hpq]
    erw [CategoryTheory.Functor.map_id]
    rfl
  have hm4ainv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m4a.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hm3dinv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m3d.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (m3d.inv.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((Bicategory.leftUnitor (sndW ≫ b)).inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
    rfl
  have hm3cinv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m3c.inv.as.app ⟨S⟩).toNatTrans.app y) =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b).app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.counit.inv.as.app ⟨S⟩).toNatTrans.app ((PQ.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    have e1 : (m3c.inv.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((R.bicategoricalEquivalence.counit.inv.as.app ⟨S⟩ ▷ ((sndW ≫ b).app ⟨S⟩))) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app, Cat.whiskerRight_app]
    rfl
  have hm3binv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m3b.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y
    have e1 : (m3b.inv.as.app ⟨S⟩) = (PQ.app ⟨S⟩) ◁ ((α_ R.bicategoricalEquivalence.inv R.bicategoricalEquivalence.hom (sndW ≫ b)).hom.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp
  have hm3ainv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m3a.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hm2inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m2.inv.as.app ⟨S⟩).toNatTrans.app y) =
        ((e₂.inv.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    have e1 : (m2.inv.as.app ⟨S⟩) = (PA.app ⟨S⟩) ◁ (e₂.inv.as.app ⟨S⟩) := by rfl
    rw [e1]
    simp only [Cat.whiskerLeft_app]
    rfl
  have hm1inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((m1.inv.as.app ⟨S⟩).toNatTrans.app y) = 𝟙 _ := by
    intro S y; rfl
  have hM1inv : ∀ (S : Scheme.{u}ᵒᵖ) (y : (TauCeti.Stack.twoFiberProduct.{u + 1, u} pA pB).obj ⟨S⟩),
      ((M1.inv.as.app ⟨S⟩).toNatTrans.app y) =
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (a.vcomp f) (b.vcomp g) ≫ b).app ⟨S⟩).toFunctor.map
          ((R.bicategoricalEquivalence.counit.inv.as.app ⟨S⟩).toNatTrans.app ((PQ.app ⟨S⟩).toFunctor.obj y)) ≫
            ((e₂.inv.as.app ⟨S⟩).toNatTrans.app ((PA.app ⟨S⟩).toFunctor.obj y)) := by
    intro S y
    simp only [M1, Iso.trans_inv, Pseudofunctor.StrongTrans.homCategory_comp_as_app, Cat.Hom₂.comp_app]
    rw [hm4binv, hm4ainv, hm3dinv, hm3cinv, hm3binv, hm3ainv, hm2inv, hm1inv]
    repeat erw [Category.id_comp]
    repeat erw [Category.comp_id]
    rfl
  have hA : (α_ (PA ≫ c) (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g) f).hom ≫
        ((PA ≫ c) ◁ (twoFibreProductComm.{u, u + 1} f g).hom) ≫
          (α_ (PA ≫ c) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g) g).inv =
      (L1.hom ▷ f) ≫ MID ≫ (M1.inv ▷ g) :=
    coherentFibreAPasting.{u} f g a b R c e₁ e₂ hCoherence P PU PV isoY
  obtain ⟨isoC, hCompatX, hCompatZ⟩ :=
    coherentFibreCompatibleIso f g (PA ≫ c) (PB ≫ t) (PU ≫ a) (PV ≫ b) L1 R1 M1 N1 MID hA hB
  have hChainFst : eC₁ = L1 ≪≫ R1.symm := by
    simp only [eC₁, L1, R1]
    repeat rw [Iso.trans_assoc]
  have hChainSnd : eC₂ = M1 ≪≫ N1.symm := by
    simp only [eC₂, M1, N1]
    repeat rw [Iso.trans_assoc]
  let Fwd : P ⟶ C := twoFibreProductLift c t PA PB isoC
  let fstC := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} c t
  let sndC := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t
  have hEss : ∀ (S : Scheme.{u}ᵒᵖ), Nonempty (((Fwd.app ⟨S⟩).toFunctor).EssSurj) :=
    fun S => coherentFibreForwardEssSurj.{u} f g a b R c e₁ e₂ hCoherence t isoC hCompatX hCompatZ S
  have hProjFst : isoC.hom ▷ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g = eC₁.hom := by
    rw [hChainFst]
    rw [Bicategory.whiskerRightIso_hom] at hCompatX
    exact hCompatX
  have hProjSnd : isoC.hom ▷ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g = eC₂.hom := by
    rw [hChainSnd]
    rw [Bicategory.whiskerRightIso_hom] at hCompatZ
    exact hCompatZ
  have hFF : ∀ (S : Scheme.{u}ᵒᵖ), Nonempty (((Fwd.app ⟨S⟩).toFunctor).FullyFaithful) :=
    fun S => coherentFibreForwardFullyFaithful.{u} f g a b R c e₁ e₂ hCoherence t isoC hProjFst hProjSnd S
  have hEquiv : ∀ (S : Scheme.{u}ᵒᵖ), ((Fwd.app ⟨S⟩).toFunctor).IsEquivalence := by
    intro S
    letI : ((Fwd.app ⟨S⟩).toFunctor).Full := (Classical.choice (hFF S)).full
    letI : ((Fwd.app ⟨S⟩).toFunctor).Faithful := (Classical.choice (hFF S)).faithful
    letI : ((Fwd.app ⟨S⟩).toFunctor).EssSurj := Classical.choice (hEss S)
    exact {}
  letI : ∀ (S : Scheme.{u}ᵒᵖ), ((Fwd.app ⟨S⟩).toFunctor).IsEquivalence := hEquiv
  let E : Bicategory.Equivalence P C := Fwd.equivalenceOfIsEquivalence
  have hProj : Fwd ≫ TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} c t ≅
      TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} pA pB ≫ pA :=
    twoFibreProductLift_sndIso c t PA PB isoC
  refine ⟨E, ?_⟩
  exact ⟨by simpa [E] using hProj⟩

end HodgeAtoms.Stack
