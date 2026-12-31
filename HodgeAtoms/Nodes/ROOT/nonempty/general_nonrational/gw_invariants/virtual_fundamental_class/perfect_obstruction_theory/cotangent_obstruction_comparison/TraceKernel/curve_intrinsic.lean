module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_obstruction_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_coefficient.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bf_obstruction.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] HasDerivedCategory.standard
set_option backward.isDefEq.respectTransparency false

/-- On a model of the test curve, contraction with the intrinsic
obstruction computes a compatible projection for the curve thickening.
The coefficient comparison can be any compatible map out of the pulled back ideal. -/
theorem traceKernel_curve_intrinsic
    {M N C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{0}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i))
    (hp : HasSeparatedUnramifiedDiagonal p) :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p q
    let ρU : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p q
    let P := twoFibreProductStack πU g
    let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{1, 0} πU g
    let πP : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{1, 0} πU g
    let Q := twoFibreProductStack q h'
    let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst.{1, 0} q h'
    let q₂ : StackInGroupoids.Hom Q (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} q h'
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
    let k := r.vcomp rP
    let t := r.vcomp πP
    let c := r'.vcomp q₁
    let v := r'.vcomp q₂
    let θ : Cell(ofAlgSpace X, M; k.vcomp πU, t.vcomp g) :=
      Pseudofunctor.StrongTrans.associator r rP πU ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r
        (twoFibreProductComm πU g) ≪≫ (Pseudofunctor.StrongTrans.associator r πP g).symm
    let _β : Cell(ofAlgSpace X', N; c.vcomp q, v.vcomp h') :=
      Pseudofunctor.StrongTrans.associator r' q₁ q ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) r'
        (twoFibreProductComm q h') ≪≫ (Pseudofunctor.StrongTrans.associator r' q₂ h').symm
    let ε : Cell(ofAlgSpace X, C; k.vcomp ρU, jS.vcomp c) :=
      Pseudofunctor.StrongTrans.associator r rP ρU ≪≫ eC.symm ≪≫ Pseudofunctor.StrongTrans.associator jS r' q₁
    let δ : Cell(ofAlgSpace X, schemeStack T'; t.vcomp (schemeStackMap i), jS.vcomp v) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) eπ (schemeStackMap i) ≪≫ sqIso ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) jS eπ'.symm
    let hT := schemeStack_isDeligneMumford T
    let hT' := (schemeStack_isDeligneMumford T').isAlgebraicStack
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := (algebraicSpace_isDeligneMumford X').isAlgebraicStack
    ∀ (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
      (hN : IsAlgebraicStack N) (hC : IsAlgebraicStack C)
      (I : RelativeDmCotangentPresentation p) (I' : RelativeDmCotangentPresentation ρU)
      (B : RelativeDmCotangentPresentation (schemeStackMap i))
      (C₀ : RelativeDmCotangentPresentation (X := schemeStack T) (S := N) (g.vcomp p)),
      let Z := twoFibreProductStack p h'
      let z₀ : StackInGroupoids.Hom Z (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h'
      let Δ := twoFibreProductStack z₀ z₀
      ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack T') z₀)
        (AΔ : RelativeDmCotangentPresentation (X := Z) (S := Δ)
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) z₀))
      (D : RelativeDmCotangentPresentation (algebraicSpaceStackMap j)),
      let K := I.cotangentObject hM hN
      let L := dmStackDerivedPullback k hU hX
      let bc := (RelativeDmCotangentDescent hM hU hN hC p ρU πU q
        (twoFibreProductComm p q) I I').val
      let e := (dmDerivedPullbackCompIso πU k hM hU hX).inv.app K ≫
        (dmEtaleDerivedTwoMorphism hM hX θ).hom.app K ≫
        (dmDerivedPullbackCompIso g t hM hT hX).hom.app K
      ∀ [_hbc : IsIso bc] {V : DerivedCategory (DifferentialStackModules U)}
        (d : V ⟶ I'.cotangentObject hU hC),
        let hP := dmStackFibreProduct_isDeligneMumford πU g hU hM hT
        let R := dmStackDerivedPullback rP hU hP
        let G := dmStackDerivedPullback πP hT hP
        let W := dmStackDerivedPullback r hP hX
        let H := dmStackDerivedPullback t hT hX
        let eqP := (dmDerivedPullbackCompIso πU rP hM hU hP).inv.app K ≫
          (dmEtaleDerivedTwoMorphism hM hP (twoFibreProductComm πU g)).hom.app K ≫
          (dmDerivedPullbackCompIso g πP hM hT hP).hom.app K
        let hT₁ := schemeStack_isDeligneMumford T'
        let ri := inducedEtaleRingedToposMorphism (schemeStackMap i) hT₁ hT
        let hiq := squareZeroEtaleQuotient i hi
        let l := dmCotangentPresentationIso hT hT₁ (schemeStackMap i) B
        let s := cotangentSquareZeroQuotientTruncation.{1} ri.structureMap hiq.1 hiq.2
        let J : DerivedCategory (DifferentialStackModules (schemeStack T)) := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-1)).obj (cotangentKernelInQuotientRing.{1} ri.structureMap)
        let x : (dmStackDerivedPullback g hM hT).obj K ⟶ J := (bfSquareZeroPulledClasses hM hN i hi p hp g h' γ I A' B AΔ (𝟙 K)).1
        ∀ {J' : DerivedCategory (DifferentialStackModules (ofAlgSpace X))}
          (a' : D.cotangentObject hX hX' ⟶ J') (u : H.obj J ⟶ J'),
          (RelativeDmCotangentDescent hT hX hT' hX' (schemeStackMap i) jS t v δ B D).val ≫ a' =
            H.map (l.inv ≫ conormalTruncationMap (E := DifferentialStackModules (schemeStack T)) (M := cotangentKernelInQuotientRing.{1} ri.structureMap) s) ≫ u →
          (dmDerivedPullbackCompIso rP r hU hP hX).hom.app V ≫
            W.map (R.map (d ≫ inv bc) ≫ eqP ≫ G.map x) ≫
            (dmDerivedPullbackCompIso πP r hT hP hX).inv.app J ≫ u =
          L.map d ≫ (RelativeDmCotangentDescent hU hX hC hX' ρU jS k c ε I' D).val ≫ a' := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg jS πS π'S sqIso k t c v θ β ε δ
    hT hT' hX hX' hM hU hN hC I I' B C₀ Z z₀ Δ A' AΔ D K L bc e hbc V d hP R G W H eqP
    hT₁ ri hiq l s J x J' a' u hu
  exact traceKernel_curve_obstruction_descent p q i g h' γ j π π' sq r r' eπ eπ' eC hg
    hM hU hN hC I I' B D d (l.inv ≫ conormalTruncationMap (E := DifferentialStackModules (schemeStack T)) (M := cotangentKernelInQuotientRing.{1} ri.structureMap) s)
    a' x u
    (traceKernel_bf_obstruction hM hN i hi p hp g h' γ I A' B AΔ C₀) hu

end HodgeAtoms.Stack
