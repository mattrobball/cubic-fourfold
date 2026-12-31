module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.iterated_single
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans



open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency true

attribute [local instance] HasDerivedCategory.standard _root_.Child1

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


attribute [local irreducible] HodgeAtoms.Stack.inducedEtaleRingedToposMorphism HodgeAtoms.Stack.inducedEtaleGeometricMorphism
universe u


/-- The comparison used by realization on a scheme chart commutes with
passage from derived to ordinary pullback of a module in degree zero. -/
theorem traceKernel_chart_single
    {Z U : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (A : DifferentialStackModules (schemeStack Z))
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU)) :
    let hX := algebraicSpace_isDeligneMumford X
    let hU := SDM U
    let hZ := SDM Z
    let e : Cell(schemeStack U, schemeStack Z;
        schemeStackMap gU, uMap.vcomp (r.vcomp fP)) :=
      eComp.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uMap eg.symm
    let D := (DerivedCategory.singleFunctor (Modules (schemeStack Z)) 0).obj A
    let F := inducedEtaleRingedToposMorphism (X := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X' := P) fP hZ hP
    let V := inducedEtaleRingedToposMorphism r hP hX
    let W := inducedEtaleRingedToposMorphism (X := ofAlgSpace X) (X' := ofAlgSpace (AlgSpace.ofScheme.obj U)) uMap hX hU
    let R := ringedToposTotalLeftPullback _ _ V
    let L := ringedToposTotalLeftPullback _ _ W
    let A₁ := (modulePullback _ _ F).obj A
    let A₂ := (modulePullback _ _ V).obj A₁
    ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism (schemeStackMap gU) hZ hU) 0 A ≫
      (DerivedCategory.singleFunctor _ 0).map
        (chartPullbackComparisonHom hP fP X r g eg A uMap gU eComp) =
      (dmEtaleDerivedTwoMorphism hZ hU e).hom.app D ≫
      (dmDerivedPullbackCompIso (r.vcomp fP) uMap hZ hX hU).hom.app D ≫
      L.map ((dmDerivedPullbackCompIso fP r hZ hP hX).hom.app D ≫
        R.map (ringedToposSinglePullbackComparison F 0 A) ≫
        ringedToposSinglePullbackComparison V 0 A₁) ≫
      ringedToposSinglePullbackComparison W 0 A₂ := by
  intro hX hU hZ e D F V W R L A₁ A₂
  unfold chartPullbackComparisonHom
  exact traceKernel_iterated_single (Z := ofAlgSpace (AlgSpace.ofScheme.obj Z)) (X := ofAlgSpace X)
    (U := ofAlgSpace (AlgSpace.ofScheme.obj U)) (P := P) hZ hP hX hU fP r uMap (schemeStackMap gU) e A

end HodgeAtoms.Stack
