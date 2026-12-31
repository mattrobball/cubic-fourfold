module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.target_comparison.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restricted_pair_difference

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.bf_square_zero_lift_naturality_of_cotangent_hom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroEtaleHomRestriction.api
public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bf_difference_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.restricted_homology
public noncomputable section
open CategoryTheory.Sheaf

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory HodgeAtoms.Stack TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans



set_option hygiene false in
set_option quotPrecheck false in
local notation "Modules" X:max =>
  SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing
    (StackInGroupoids.toSchPseudofunctor X)))

local notation "SchemeDM" T:max =>
  algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)

local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening

local notation "BaseChanged" p:max h:max => twoFibreProductStack p h

set_option hygiene false in
set_option quotPrecheck false in
local notation "Projection" p:max h:max T:max =>
  (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p h :
    StackInGroupoids.Hom (BaseChanged p h) (schemeStack T))

set_option hygiene false in
set_option quotPrecheck false in
local notation "DiagonalBase" p:max h:max T:max =>
  twoFibreProductStack (X := BaseChanged p h) (Y := schemeStack T) (Z := BaseChanged p h)
    (Projection p h T) (Projection p h T)

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] inducedEtaleRingedToposMorphism squareZeroFibreComparison squareZeroLiftingCellPullback
/-- A factorization of the cotangent base change gives the chart comparison for
the representatives of a restricted pair of lifts. -/
theorem traceKernel_restricted_chart_factor
    {V N : Scheme.{0}} (z : V ⟶ N)
    {X S : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hS : IsAlgebraicStack S)
    (p : StackInGroupoids.Hom X S) (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    :
    let E := A.cotangentObject hX hS
    let φ := 𝟙 E
      ∀ (T T' U U' : Scheme.{0}) [affineT : IsAffine T] [IsAffine T'] [_affineU : IsAffine U]
        [IsAffine U']
        (i : T ⟶ T') (j : U ⟶ U') (hi : Thickening i) (hj : Thickening j)
        (a : U ⟶ T) (b : U' ⟶ T') (w : a ≫ i = j ≫ b)
        (g : (schemeStack T).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
        (h' : (schemeStack T').toSchPseudofunctor ⟶ S.toSchPseudofunctor)
        (γ : g ≫ p ≅ schemeStackMap i ≫ h'),
      let gu : (schemeStack U).toSchPseudofunctor ⟶ X.toSchPseudofunctor :=
        schemeStackMap a ≫ g
      let hu : (schemeStack U').toSchPseudofunctor ⟶ S.toSchPseudofunctor :=
        schemeStackMap b ≫ h'
      let γu : gu ≫ p ≅ schemeStackMap j ≫ hu :=
        squareZeroLiftingCellPullback (X := X) (S := S) (i := i) (j := j) (a := a) (b := b)
          w p g h' γ
      ∀ (Ci : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := schemeStack T')
          (Projection p h' T'))
        (Cj : RelativeDmCotangentPresentation (X := BaseChanged p hu) (S := schemeStack U')
          (Projection p hu U'))
        (Bi : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
          (schemeStackMap i))
        (Bj : RelativeDmCotangentPresentation (X := schemeStack U) (S := schemeStack U')
          (schemeStackMap j))
        (Ai : RelativeDmCotangentPresentation (X := BaseChanged p h') (S := DiagonalBase p h' T')
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (Projection p h' T')))
        (Aj : RelativeDmCotangentPresentation (X := BaseChanged p hu) (S := DiagonalBase p hu U')
          (relativeStackDiagonal.{0, 1} (C := Scheme.{0}) (Projection p hu U'))),
      let opi := @bfSquareZeroPulledClasses X S hX hS T T' affineT i hi p hp
        g h' γ A Ci Bi Ai _ _ _ E φ
      let e := (@dmDerivedPullbackCompIso X (schemeStack T) (schemeStack U)
        g (schemeStackMap a) hX (SchemeDM T) (SchemeDM U) _ _ _).symm.app E
      let ρ := squareZeroLiftClassesPullback (X := X) (S := S)
        (i := i) (j := j) (a := a) (b := b) w p g h' γ
      let F := inducedEtaleRingedToposMorphism (schemeStackMap a) (SchemeDM T) (SchemeDM U)
      let H := inducedEtaleRingedToposMorphism (schemeStackMap i) (SchemeDM T') (SchemeDM T)
      let J := cotangentKernelInQuotientRing.{1} H.structureMap

      ∀ (f : U ⟶ V) (g₁ g₂ : U' ⟶ V)
        (Cv : RelativeDmCotangentPresentation (schemeStackMap z)),
      let hV := SchemeDM V
      let hN := SchemeDM N
      let hU := SchemeDM U
      let hU' := SchemeDM U'
      let aV := inducedEtaleRingedToposMorphism (schemeStackMap f) hV hU
      let ψ := inducedEtaleRingedToposMorphism (schemeStackMap z) hN hV
      let Ω := (sheafDifferentialPair ψ.structureMap).1
      let α := DerivedCategory.Q.map (cotangentDegreeZeroAugmentation_existsUnique ψ.structureMap).choose
      let Lz := dmEtaleCotangentComplex (schemeStackMap z) hV hN
      let Z := (dmStackDerivedPullback (schemeStackMap f) hV hU).obj Lz
      ∀ x y
    (_hZ : DerivedCategory.IsLE Z 0)
    (u : Z ⟶ (dmStackDerivedPullback gu hX (SchemeDM U)).obj (A.cotangentObject hX hS))
    (x₁ y₁ : (squareZeroLiftCategory j p
      ((Pseudofunctor.StrongTrans.app gu (.mk (Opposite.op U))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 U))))
      ((Pseudofunctor.StrongTrans.app hu (.mk (Opposite.op U'))).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 U'))))
      (squareZeroFibreComparison j p gu hu γu)).α),
      ρ x = Quotient.mk (isIsomorphicSetoid _) x₁ →
      ρ y = Quotient.mk (isIsomorphicSetoid _) y₁ →
    let Y := twoFibreProductStack p hu
    let q : StackInGroupoids.Hom Y (schemeStack U') := TauCeti.Stack.twoFiberProduct.snd.{1, 0} p hu
    let hY := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).1
    let hq := (squareZeroBaseChange_isDeligneMumford hX.isAlgebraicStack hS p hp hu).2
    let hD := dmRelativeSelfProduct_isDeligneMumford hY (SchemeDM U') q
    let t := squareZeroBaseChangedPoint j p gu hu γu
    let r : StackInGroupoids.Hom Y X := TauCeti.Stack.twoFiberProduct.fst.{1, 0} p hu
    let L := A.cotangentObject hX hS
    let θ := dmEtaleDerivedTwoMorphism (X := X) (Y := schemeStack U) hX (SchemeDM U) t.2.1.symm ≪≫
      dmDerivedPullbackCompIso (X := X) (Y := Y) (Z := schemeStack U) r t.1 hX hY (SchemeDM U)
    let bc := RelativeDmCotangentDescent hX hY hS (SchemeDM U').isAlgebraicStack
      p q r hu (twoFibreProductComm p hu) A Cj
    let m := (dmStackDerivedPullback (X := Y) (X' := schemeStack U) t.1 hY (SchemeDM U)).map
      (bc.val ≫ (dmCotangentPresentationIso hY (SchemeDM U') q Cj).inv)
    let iM := inducedEtaleRingedToposMorphism (schemeStackMap j) (SchemeDM U') (SchemeDM U)
    let CoeffJ := cotangentKernelInQuotientRing.{1} iM.structureMap
    let Hj := squareZeroBaseChangedLiftPairSquare_exists (X := X) (S := S) j p gu hu γu y₁ x₁
    let K := (dmStackDerivedPullback (X := Y) (X' := schemeStack U) t.1 hY (SchemeDM U)).obj
      (dmEtaleCotangentComplex q hY (SchemeDM U'))
    let KΔ := (dmStackDerivedPullback (X := Y) (X' := schemeStack U) t.1 hY (SchemeDM U)).obj
      (dmEtaleCotangentComplex (X := Y) (S := twoFibreProductStack q q)
        (relativeStackDiagonal.{0,1} (C := Scheme.{0}) q) hY hD)
    ∀ (hK : K.IsLE 0) (hΔ : KΔ.IsLE (-1)),

      ∀ (M : Y.toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor)
        (v : (schemeStack U').toSchPseudofunctor ⟶ (schemeStack N).toSchPseudofunctor)
        (ee : M ≫ schemeStackMap z ≅ q ≫ v)
        (τ : (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack V).toSchPseudofunctor from schemeStackMap f) ≅ t.1 ≫ M)
        (eta : (Sheaf.modulePullback _ _ aV).obj Ω ⟶ CoeffJ),
      (Hj.choose ≫ TauCeti.Stack.twoFiberProduct.fst.{1,0} q q) ≫ M = schemeStackMap g₁ →
      (Hj.choose ≫ TauCeti.Stack.twoFiberProduct.snd.{1,0} q q) ≫ M = schemeStackMap g₂ →
      u ≫ e.inv ≫ (Sheaf.ringedToposTotalLeftPullback _ _ F).map (opi.2 x y) ≫
        ringedToposSinglePullbackComparison F 0 J ≫
        (DerivedCategory.singleFunctor _ 0).map (squareZeroEtaleCoefficientMap hi hj w) =
        ((Sheaf.ringedToposTotalLeftPullback _ _ aV).map α ≫ ringedToposSinglePullbackComparison aV 0 Ω) ≫
          (DerivedCategory.singleFunctor _ 0).map eta →
      (dmEtaleDerivedTwoMorphism hV hU τ).hom.app Lz ≫
        (dmDerivedPullbackCompIso M t.1 hV hY hU).hom.app Lz ≫
        (dmStackDerivedPullback t.1 hY hU).map
          (ringedToposCotangentBaseChange ψ (inducedEtaleRingedToposMorphism q hU' hY)
            (inducedEtaleRingedToposMorphism v hN hU') (inducedEtaleRingedToposMorphism M hV hY)
            ((ringedToposIsoSymm (etaleRingedToposCompositionIso (schemeStackMap z) M hN hV hY)).trans
              ((etaleRingedToposTwoCellIso hN hY ee).trans
                (etaleRingedToposCompositionIso v q hN hU' hY)))) =
        u ≫ θ.hom.app L ≫ m →
      traceKernel_target_comparison z hj f g₁ g₂ eta := by
  intro E φ T T' U U' _ _ _ _ i j hi hj a b w g h' γ gu hu γu Ci Cj Bi Bj Ai Aj
    opi e ρ F H J f g₁ g₂ Cv hV hN hU hU' aV ψ Ω α Lz Z x y hZ u x₁ y₁ hx hy Y q hY hq hD t r L θ bc m
    iM CoeffJ Hj K KΔ hK hΔ M v ee τ eta hf hs hcoeff hbase
  have hd := traceKernel_restricted_pair_difference hX hS p hp A T T' U U' i j hi hj a b w g h' γ
    Ci Cj Bi Bj Ai Aj x y hZ u x₁ y₁ hx hy hK hΔ
  refine traceKernel_target_comparison_intro z hj f g₁ g₂ eta Y hY q hq hD M v ee t.1 Hj.choose
    Hj.choose_spec.choose τ Cv Cj Aj Bj hf hs hK hΔ (u ≫ θ.hom.app L ≫ m) hbase ?_
  set_option backward.isDefEq.respectTransparency true in
    refine Eq.trans ?_ hcoeff
  set_option backward.isDefEq.respectTransparency true in
    refine Eq.trans ?_ hd.symm
  congr 1 <;> rfl

end HodgeAtoms.Stack
