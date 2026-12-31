module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_descent
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_cell
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.endpoint_square
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_square.conormal_ext.api
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- Descending to either marking and then projecting to the same
immersion gives compatible arrows with the native comparison on opens. -/
theorem markedEndpointOfSections {U P : Scheme.{0}} (i : U ⟶ P)
    {X B Y Z : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (hY : IsDeligneMumford Y) (hZ : IsDeligneMumford Z)
    (p : St X ⟶ St B) (A : RelativeDmCotangentPresentation p)
    (g : St Y ⟶ St X) (g' : St Z ⟶ St X) (h : St (schemeStack P) ⟶ St B)
    (l : St (schemeStack U) ⟶ St Y) (l' : St (schemeStack U) ⟶ St Z)
    (α : l ≫ g ≅ l' ≫ g') (e : l ≫ g ≫ p ≅ schemeStackMap i ≫ h)
    (e' : l' ≫ g' ≫ p ≅ schemeStackMap i ≫ h)
    (he : Bicategory.whiskerRightIso α p ≪≫ ((α_ l' g' p) ≪≫ e') = (α_ l g p) ≪≫ e)
    (C : RelativeDmCotangentPresentation (X := Y) (S := B) (g ≫ p))
    (C' : RelativeDmCotangentPresentation (X := Z) (S := B) (g' ≫ p))
    (I I' : RelativeDmCotangentPresentation (schemeStackMap i))
    (M M' : SheafOfModules.{1} (ringCatSheaf (EtaleRing U)))
    (r : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M)
    (r' : uliftModulePresheaf.{1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj i.ker.sheaf).val ≅ schemeEtaleZariskiModulePresheaf U M') :
    let hP : IsDeligneMumford (schemeStack P) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU : IsDeligneMumford (schemeStack U) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let D := SheafOfModules.{1} (ringCatSheaf (EtaleRing U))
    let τ := DerivedCategory.TStructure.t (C := D)
    let ε := etaleZariskiRingedToposMorphism U
    ∀ (closed : (τ.truncGE (-1)).obj (I.cotangentObject hU hP.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor D 0).obj M)⟦(1 : ℤ)⟧)
      (closed' : (τ.truncGE (-1)).obj (I'.cotangentObject hU hP.isAlgebraicStack) ≅
        ((DerivedCategory.singleFunctor D 0).obj M')⟦(1 : ℤ)⟧),
      isChartConormalEnd i I M r closed → isChartConormalEnd i I' M' r' closed' →
      ∀ b : M ⟶ M',
        (∀ (W : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op W)),
          ((Sheaf.moduleDirectImage ε).map b).val.app (op (AsSmall.equiv.functor.obj W))
              (r.hom.app (op W) (ULift.up s)) = r'.hom.app (op W) (ULift.up s)) →
        (dmEtaleDerivedTwoMorphism hX hU α).hom.app (A.cotangentObject hX hB) ≫
          (dmDerivedPullbackCompIso g' l' hX hZ hU).hom.app (A.cotangentObject hX hB) ≫
          (dmStackDerivedPullback l' hZ hU).map
            (RelativeDmCotangentDescent hX hZ hB hB p (g' ≫ p) g' (𝟙 (St B))
              (Bicategory.rightUnitor (g' ≫ p)).symm A C').val ≫
          (RelativeDmCotangentDescent hZ hU hB hP.isAlgebraicStack (g' ≫ p) (schemeStackMap i)
            l' h e' C' I').val ≫ conormalTruncationMap closed' =
          (dmDerivedPullbackCompIso g l hX hY hU).hom.app (A.cotangentObject hX hB) ≫
          (dmStackDerivedPullback l hY hU).map
            (RelativeDmCotangentDescent hX hY hB hB p (g ≫ p) g (𝟙 (St B))
              (Bicategory.rightUnitor (g ≫ p)).symm A C).val ≫
          (RelativeDmCotangentDescent hY hU hB hP.isAlgebraicStack (g ≫ p) (schemeStackMap i)
            l h e C I).val ≫ conormalTruncationMap closed ≫
              (DerivedCategory.singleFunctor D (-1)).map b := by
  intro hP hU D τ ε closed closed' h₁ h₂ b hb
  obtain ⟨t, ht, hs⟩ := markedEndpointSquare i hX hB hY hZ p A g g' h l l' α e e' he
    C C' I I' M M' r r' closed closed' h₁ h₂
  have eq := markedConormalHomExt i I M M' r closed h₁ b t.hom
    (fun W s => (hb W s).trans (hs W s).symm)
  subst b
  exact ht

end HodgeAtoms.Stack
