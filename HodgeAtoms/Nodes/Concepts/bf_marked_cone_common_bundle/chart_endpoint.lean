module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_criterion.end_comparison
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.val_congr_left
public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

open scoped Bicategory Pseudofunctor.StrongTrans
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option backward.isDefEq.respectTransparency false in
/-- A common immersion gives the same projected cotangent arrow for
isomorphic chart squares, with the prescribed identification on native sections. -/
theorem markedChartEndpoint {U P : Scheme.{0}} (i : U ⟶ P)
    {X B : StackInGroupoids.{0}} (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (p : St X ⟶ St B) (A : RelativeDmCotangentPresentation p)
    (g g' : St (schemeStack U) ⟶ St X) (h : St (schemeStack P) ⟶ St B)
    (α : g ≅ g') (e : g ≫ p ≅ schemeStackMap i ≫ h)
    (e' : g' ≫ p ≅ schemeStackMap i ≫ h) (he : Bicategory.whiskerRightIso α p ≪≫ e' = e)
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
      ∃ b : M ≅ M',
        (dmEtaleDerivedTwoMorphism hX hU α).hom.app (A.cotangentObject hX hB) ≫
          (RelativeDmCotangentDescent hX hU hB hP.isAlgebraicStack p (schemeStackMap i)
            g' h e' A I').val ≫ conormalTruncationMap closed' =
          (RelativeDmCotangentDescent hX hU hB hP.isAlgebraicStack p (schemeStackMap i)
            g h e A I).val ≫ conormalTruncationMap closed ≫
              (DerivedCategory.singleFunctor D (-1)).map b.hom ∧
        ∀ (W : U.Opens) (s : ((Scheme.Modules.pullback i).obj i.ker.sheaf).val.obj (op W)),
          ((Sheaf.moduleDirectImage ε).map b.hom).val.app (op (AsSmall.equiv.functor.obj W))
              (r.hom.app (op W) (ULift.up s)) = r'.hom.app (op W) (ULift.up s) := by
  intro hP hU D τ ε closed closed' h₁ h₂
  obtain ⟨b,hb,hs⟩ := isChartConormalEnd.compare i I I' M M' r r' closed closed' h₁ h₂
  refine ⟨b, ?_, hs⟩
  have hc := relativeDmCotangentDescent_val_congr_left g h e A I' hX hU hB hP.isAlgebraicStack he
  have hd := relativeDmCotangentDescent_comp_identitySquareIso hX hU hB hP.isAlgebraicStack
    p (schemeStackMap i) g h e A I I'
  rw [← Category.assoc, hc, ← hd, Category.assoc, hb]

end HodgeAtoms.Stack
