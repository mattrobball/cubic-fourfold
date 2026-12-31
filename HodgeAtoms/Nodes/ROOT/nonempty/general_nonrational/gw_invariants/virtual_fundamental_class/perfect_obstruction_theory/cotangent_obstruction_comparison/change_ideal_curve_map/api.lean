module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data

set_option backward.isDefEq.respectTransparency false

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe u

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

/-- Unfolding of `pushoutSquareZeroLiftingTest` as a structure update. -/
theorem pushoutSquareZeroLiftingTest_eq
    {S : Scheme.{u}} {moduli : StackOver S} {B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom moduli.X B} {b : StackInGroupoids.Hom B (schemeStack S)}
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁') :
    pushoutSquareZeroLiftingTest t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b =
      { t₂ with
        T' := T₁'
        affineT' := ‹IsAffine T₁'›
        i := i₁
        hi := hi₁
        b' := b₁'
        hbT := hb₁
        h' := (schemeStackMap a').vcomp t₂.h'
        hb' :=
          Pseudofunctor.StrongTrans.associator (schemeStackMap a') t₂.h' b ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a') t₂.hb' ≪≫
            algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map a')
              (AlgSpace.ofScheme.map t₂.b') ≪≫
            eqToIso (congrArg algebraicSpaceStackMap
              ((Functor.map_comp AlgSpace.ofScheme a' t₂.b').symm.trans
                (congrArg AlgSpace.ofScheme.map ha'b)))
        γ :=
          t₂.γ ≪≫
            Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
              (eqToIso (congrArg schemeStackMap ha'.symm) ≪≫
                eqToIso (congrArg algebraicSpaceStackMap (Functor.map_comp AlgSpace.ofScheme i₁ a')) ≪≫
                (algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map i₁)
                  (AlgSpace.ofScheme.map a')).symm)
              t₂.h' ≪≫
            Pseudofunctor.StrongTrans.associator (schemeStackMap i₁) (schemeStackMap a') t₂.h' } := by
  unfold pushoutSquareZeroLiftingTest
  rfl

/-- The defining equation of `isGammaCoherentLiftSquare` at arbitrary test points and
comparison cells. -/
theorem isGammaCoherentLiftSquare_apply
    {M N C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let ρU : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let P := twoFibreProductStack πU g
    let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g
    let πP : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g
    let Q := twoFibreProductStack q h'
    let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h'
    let q₂ : StackInGroupoids.Hom Q (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h'
    ∀ (r : StackInGroupoids.Hom (ofAlgSpace X) P)
      (r' : StackInGroupoids.Hom (ofAlgSpace X') Q)
      (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
      (eπ' : Cell(ofAlgSpace X', schemeStack T'; r'.vcomp q₂, algebraicSpaceStackMap π'))
      (eC : Cell(ofAlgSpace X, C;
        ((algebraicSpaceStackMap j).vcomp r').vcomp q₁, r.vcomp (rP.vcomp ρU))),
      isGammaCoherentLiftSquare p q i g h' γ j π π' sq r r' eπ eπ' eC →
    let jS := algebraicSpaceStackMap j
    let πS := algebraicSpaceStackMap π
    let π'S := algebraicSpaceStackMap π'
    let sqIso : Cell(ofAlgSpace X, schemeStack T';
        πS.vcomp (schemeStackMap i), jS.vcomp π'S) :=
      algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
        eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
        (algebraicSpaceStackMapCompIso j π').symm
    let lhs : Cell(ofAlgSpace X, N;
        ((jS.vcomp r').vcomp q₁).vcomp q, ((jS.vcomp r').vcomp q₂).vcomp h') :=
      Pseudofunctor.StrongTrans.associator (jS.vcomp r') q₁ q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (jS.vcomp r')
          (twoFibreProductComm.{u, u + 1} q h') ≪≫
        (Pseudofunctor.StrongTrans.associator (jS.vcomp r') q₂ h').symm
    let rhs : Cell(ofAlgSpace X, N;
        ((jS.vcomp r').vcomp q₁).vcomp q, ((jS.vcomp r').vcomp q₂).vcomp h') :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eC q ≪≫
        Pseudofunctor.StrongTrans.associator r (rP.vcomp ρU) q ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Pseudofunctor.StrongTrans.associator rP ρU q) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rP
            (twoFibreProductComm.{u, u + 1} p q).symm) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Pseudofunctor.StrongTrans.associator rP πU p).symm ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
            (twoFibreProductComm.{u, u + 1} πU g) p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Pseudofunctor.StrongTrans.associator πP g p) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) πP γ) ≪≫
        (Pseudofunctor.StrongTrans.associator r πP ((schemeStackMap i).vcomp h')).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ
          ((schemeStackMap i).vcomp h') ≪≫
        (Pseudofunctor.StrongTrans.associator πS (schemeStackMap i) h').symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sqIso h' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS eπ'.symm) h' ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (Pseudofunctor.StrongTrans.associator jS r' q₂).symm h'
    lhs.hom = rhs.hom := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hθ
  exact hθ

/-- Unfolding of `isTwoFibreProductBaseChangeMap` as an existential equation of 2-cells. -/
theorem isTwoFibreProductBaseChangeMap_iff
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
    (eπ₁ : Cell(ofAlgSpace X₁, schemeStack T₁;
      r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁),
      algebraicSpaceStackMap π₁))
    (eπ₂ : Cell(ofAlgSpace X₂, schemeStack T₂;
      r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂),
      algebraicSpaceStackMap π₂))
    (c : X₁ ⟶ X₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a) :
    isTwoFibreProductBaseChangeMap f g₁ g₂ a α π₁ π₂ r₁ r₂ eπ₁ eπ₂ c hcπ ↔
      let rP₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁
      let πP₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁
      let rP₂ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂
      let πP₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂
      let cS := algebraicSpaceStackMap c
      let ecT : Cell(ofAlgSpace X₁, schemeStack T₂;
          cS.vcomp (r₂.vcomp πP₂), (r₁.vcomp πP₁).vcomp (schemeStackMap a)) :=
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS eπ₂ ≪≫
          algebraicSpaceStackMapCompIso c π₂ ≪≫
          eqToIso (congrArg algebraicSpaceStackMap hcπ) ≪≫
          (algebraicSpaceStackMapCompIso π₁ (AlgSpace.ofScheme.map a)).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁.symm (schemeStackMap a)
      ∃ ecE : Cell(ofAlgSpace X₁, E; cS.vcomp (r₂.vcomp rP₂), r₁.vcomp rP₁),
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
  unfold isTwoFibreProductBaseChangeMap
  exact Iff.rfl


/-- A bicategory identity: whiskering an iso and its inverse on the left, sandwiched
between associators, gives the identity 2-cell. -/
theorem bicategory_assoc_whisker_iso_cancel
    {B : Type*} [Bicategory B] {x y z w : B}
    (A : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w) (α : (g ≫ h) ≅ (g ≫ h)) :
    (α_ A g h).hom ≫ (A ◁ α.hom) ≫ (A ◁ α.symm.hom) ≫ (α_ A g h).inv =
      𝟙 ((A ≫ g) ≫ h) := by
  have hcomp : (A ◁ α.hom) ≫ (A ◁ α.symm.hom) = 𝟙 (A ≫ (g ≫ h)) := by
    rw [← Bicategory.whiskerLeft_comp]
    change A ◁ (α.hom ≫ α.inv) = 𝟙 (A ≫ (g ≫ h))
    rw [α.hom_inv_id, Bicategory.whiskerLeft_id]
  calc
    (α_ A g h).hom ≫ (A ◁ α.hom) ≫ (A ◁ α.symm.hom) ≫ (α_ A g h).inv
        = (α_ A g h).hom ≫ ((A ◁ α.hom) ≫ (A ◁ α.symm.hom)) ≫ (α_ A g h).inv := by
            simp only [Category.assoc]
      _ = (α_ A g h).hom ≫ (α_ A g h).inv := by
            rw [hcomp, Category.id_comp]
      _ = 𝟙 ((A ≫ g) ≫ h) := (α_ A g h).hom_inv_id


/-- Composing a 2-cell with the identity 2-cell gives the original 2-cell. -/
theorem bicategory_comp_id {B : Type*} [Bicategory B] {a b : B} {F G : a ⟶ b} (P : F ⟶ G) :
    P ≫ 𝟙 G = P :=
  Category.comp_id P


end HodgeAtoms.Stack
