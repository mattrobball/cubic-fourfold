module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_intrinsic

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

/-- On a flat model of the test curve, contraction with the intrinsic
obstruction computes the conormal projection for the curve thickening.
The coefficient comparison is an isomorphism on the specified generators. -/
theorem traceKernel_curve_intrinsic_coefficient
    {M N C : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{0}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{0}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) (hflat : HoldsViaSome @Flat π'.hom)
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
        let hX₁ := algebraicSpace_isDeligneMumford X'
        let iS := schemeStackMap i
        let ri' := inducedEtaleRingedToposMorphism jS hX₁ hX
        let rg := inducedEtaleRingedToposMorphism t hT hX
        let ri := inducedEtaleRingedToposMorphism iS hT₁ hT
        let hjq := squareZeroEtaleQuotient_fullSpace i hi j π π' sq (traceKernel_space_flat π' hflat)
        let l' := dmCotangentPresentationIso hX hX₁ jS D
        let s' := cotangentSquareZeroQuotientTruncation.{1} ri'.structureMap hjq.1 hjq.2.1
        let M₀ : DifferentialStackModules (schemeStack T) := cotangentKernelInQuotientRing.{1} ri.structureMap
        let M₁ : DifferentialStackModules (ofAlgSpace X) := cotangentKernelInQuotientRing.{1} ri'.structureMap
        let J := (DerivedCategory.singleFunctor (DifferentialStackModules (schemeStack T)) (-1)).obj M₀
        let J' := (DerivedCategory.singleFunctor (DifferentialStackModules (ofAlgSpace X)) (-1)).obj M₁
        let x : (dmStackDerivedPullback g hM hT).obj K ⟶ J := (bfSquareZeroPulledClasses hM hN i hi p hp g h' γ I A' B AΔ (𝟙 K)).1
        let a' : D.cotangentObject hX hX' ⟶ J' := l'.inv ≫ conormalTruncationMap (E := DifferentialStackModules (ofAlgSpace X)) (M := M₁) s'
        let μ := (traceKernel_curve_coefficient i hi j π π' sq hflat t v eπ eπ' δ B D).choose
        let u : H.obj J ⟶ J' := ringedToposSinglePullbackComparison.{1} rg (-1) M₀ ≫
          (DerivedCategory.singleFunctor _ (-1)).map μ
        (dmDerivedPullbackCompIso rP r hU hP hX).hom.app V ≫
          W.map (R.map (d ≫ inv bc) ≫ eqP ≫ G.map x) ≫
          (dmDerivedPullbackCompIso πP r hT hP hX).inv.app J ≫ u =
        L.map d ≫ (RelativeDmCotangentDescent hU hX hC hX' ρU jS k c ε I' D).val ≫ a' := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC hg jS πS π'S sqIso k t c v θ β ε δ
    hT hT' hX hX' hM hU hN hC I I' B C₀ Z z₀ Δ A' AΔ D K L bc hbc V d
  exact traceKernel_curve_intrinsic p q i hi g h' γ j π π' sq hp r r' eπ eπ' eC hg
    hM hU hN hC I I' B C₀ A' AΔ D d _ _
    (traceKernel_curve_coefficient i hi j π π' sq hflat t v eπ eπ' δ B D).choose_spec.2.2

end HodgeAtoms.Stack
