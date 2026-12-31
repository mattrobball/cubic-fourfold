module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data



public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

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


universe u

set_option backward.isDefEq.respectTransparency false

/-- The map of a single complex from direct pullback to a triple
pullback agrees with the comparison built from the three ordinary pullbacks. -/
theorem traceKernel_iterated_single
    {Z P X U : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (hP : IsDeligneMumford P)
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (fP : StackInGroupoids.Hom P Z) (r : StackInGroupoids.Hom X P)
    (uMap : StackInGroupoids.Hom U X) (gU : StackInGroupoids.Hom U Z)
    (e : Cell(U, Z; gU, uMap.vcomp (r.vcomp fP))) (A : DifferentialStackModules Z) :
    let D := (DerivedCategory.singleFunctor (Modules Z) 0).obj A
    let F := inducedEtaleRingedToposMorphism fP hZ hP
    let V := inducedEtaleRingedToposMorphism r hP hX
    let W := inducedEtaleRingedToposMorphism uMap hX hU
    let R := ringedToposTotalLeftPullback _ _ V
    let L := ringedToposTotalLeftPullback _ _ W
    let A₁ := (modulePullback _ _ F).obj A
    let A₂ := (modulePullback _ _ V).obj A₁
    ringedToposSinglePullbackComparison
        (inducedEtaleRingedToposMorphism gU hZ hU) 0 A ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((etaleModuleTwoIso e hZ hU).hom.app A ≫
          (etaleModuleCompIso (r.vcomp fP) uMap hZ hX hU).hom.app A ≫
          (modulePullback _ _ W).map ((etaleModuleCompIso fP r hZ hP hX).hom.app A)) =
      (dmEtaleDerivedTwoMorphism hZ hU e).hom.app D ≫
      (dmDerivedPullbackCompIso (r.vcomp fP) uMap hZ hX hU).hom.app D ≫
      L.map ((dmDerivedPullbackCompIso fP r hZ hP hX).hom.app D ≫
        R.map (ringedToposSinglePullbackComparison F 0 A) ≫
        ringedToposSinglePullbackComparison V 0 A₁) ≫
      ringedToposSinglePullbackComparison W 0 A₂ := by
  intro D F V W R L A₁ A₂
  have h₁ := dmTraceKernel_singleTwoAtDegree hZ hU e 0 A
  have h₂ := dmTraceKernel_singleCompAtDegree (r.vcomp fP) uMap hZ hX hU 0 A
  have h₃ := dmTraceKernel_singleCompAtDegree fP r hZ hP hX 0 A
  have hn := ringedToposSinglePullbackComparison_naturality W 0
    ((etaleModuleCompIso fP r hZ hP hX).hom.app A)
  have hn' : L.map ((DerivedCategory.singleFunctor (Modules X) 0).map
        ((etaleModuleCompIso fP r hZ hP hX).hom.app A)) ≫
      ringedToposSinglePullbackComparison W 0 A₂ =
      ringedToposSinglePullbackComparison W 0
        ((modulePullback _ _ (inducedEtaleRingedToposMorphism (r.vcomp fP) hZ hX)).obj A) ≫
        (DerivedCategory.singleFunctor (Modules U) 0).map
          ((modulePullback _ _ W).map ((etaleModuleCompIso fP r hZ hP hX).hom.app A)) := hn
  rw [h₃, L.map_comp, Category.assoc, hn']
  simp only [Functor.map_comp]
  erw [reassoc_of% h₂, reassoc_of% h₁]

end HodgeAtoms.Stack
