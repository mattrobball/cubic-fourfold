module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change.chart_conormal_rank_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.chartBaseChangeDefs

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

open scoped MonoidalCategory

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

/-- The conormal sheaf of a closed subscheme flat over the base commutes with base change. -/
theorem exists_isConormalBaseChange {C P S C' P' S' : Scheme.{u}} (i : C ⟶ P) [IsClosedImmersion i]
    (p : P ⟶ S) [Flat (i ≫ p)] (i' : C' ⟶ P') [IsClosedImmersion i'] (p' : P' ⟶ S') (g : S' ⟶ S)
    (h : P' ⟶ P) (g' : C' ⟶ C) (sqi : IsPullback g' i' i h) (sqp : IsPullback h p' p g) :
    ∃ N : (pullback g').obj i.conormal.obj ≅ i'.conormal.obj, IsConormalBaseChange sqi.w N := by
  have : IsIso (i.ker.pullbackSheafHom h) :=
    isIso_pullbackSheafHom_of_flat_subscheme_baseChange sqp i
  have heq : i.ker.comap h = i'.ker :=
    (Scheme.IdealSheafData.ker_eq_comap_of_isPullback i sqi.flip).symm
  let μIso : (pullback h).obj i.ker.sheaf ≅ i'.ker.sheaf :=
    asIso (i.ker.pullbackSheafHom h) ≪≫
      eqToIso (congrArg Scheme.IdealSheafData.sheaf heq)
  set μ : (pullback h).obj i.ker.sheaf ⟶ i'.ker.sheaf := μIso.hom with hμdef
  have key : ∀ {I J : P'.IdealSheafData} (heq' : I = J),
      (eqToIso (congrArg Scheme.IdealSheafData.sheaf heq')).hom ≫ J.sheafι = I.sheafι := by
    intro I J heq'
    subst heq'
    simpa using (Category.id_comp I.sheafι)
  refine ⟨(pullback g').mapIso i.conormalObjIsoPullbackKer ≪≫
      (Scheme.Modules.pullbackComp g' i).app i.ker.sheaf ≪≫
      (Scheme.Modules.pullbackCongr sqi.w).app i.ker.sheaf ≪≫
      ((Scheme.Modules.pullbackComp i' h).app i.ker.sheaf).symm ≪≫
      (pullback i').mapIso μIso ≪≫
      i'.conormalObjIsoPullbackKer.symm,
    ?_⟩
  · refine IsConormalBaseChange.of_clauses μ ?_ ?_
    · calc μ ≫ i'.ker.sheafι
          = i.ker.pullbackSheafHom h ≫ (i.ker.comap h).sheafι := by
            show
              (i.ker.pullbackSheafHom h ≫ (eqToIso (congrArg Scheme.IdealSheafData.sheaf heq)).hom)
                  ≫ i'.ker.sheafι =
                i.ker.pullbackSheafHom h ≫ (i.ker.comap h).sheafι
            exact (Category.assoc _ _ _).trans
              (congrArg (i.ker.pullbackSheafHom h ≫ ·) (key heq))
        _ = (pullback h).map i.ker.sheafι ≫
              (Scheme.Modules.pullbackObjUnitIso h).hom :=
            Scheme.IdealSheafData.pullbackSheafHom_sheafι _ _
    · set A := (pullback g').map i.conormalObjIsoPullbackKer.hom with hA
      set B := (Scheme.Modules.pullbackComp g' i).hom.app i.ker.sheaf with hB
      set C := (Scheme.Modules.pullbackCongr sqi.w).hom.app i.ker.sheaf with hC
      set D := (Scheme.Modules.pullbackComp i' h).inv.app i.ker.sheaf with hD
      set E := (pullback i').map μ with hE
      set F := i'.conormalObjIsoPullbackKer.inv with hF
      set G := i'.conormalObjIsoPullbackKer.hom with hG
      have hR : (((pullback g').mapIso i.conormalObjIsoPullbackKer ≪≫
            (Scheme.Modules.pullbackComp g' i).app i.ker.sheaf ≪≫
            (Scheme.Modules.pullbackCongr sqi.w).app i.ker.sheaf ≪≫
            ((Scheme.Modules.pullbackComp i' h).app i.ker.sheaf).symm ≪≫
            (pullback i').mapIso μIso ≪≫ i'.conormalObjIsoPullbackKer.symm).hom ≫ G)
          = (A ≫ (B ≫ (C ≫ (D ≫ (E ≫ F))))) ≫ G := rfl
      have e1 : (A ≫ (B ≫ (C ≫ (D ≫ (E ≫ F))))) ≫ G
          = A ≫ ((B ≫ (C ≫ (D ≫ (E ≫ F)))) ≫ G) := Category.assoc A _ G
      have e2 := congrArg (A ≫ ·) (Category.assoc B (C ≫ (D ≫ (E ≫ F))) G)
      have e3 := congrArg (fun z => A ≫ (B ≫ z)) (Category.assoc C (D ≫ (E ≫ F)) G)
      have e4 := congrArg (fun z => A ≫ (B ≫ (C ≫ z))) (Category.assoc D (E ≫ F) G)
      have e5 := congrArg (fun z => A ≫ (B ≫ (C ≫ (D ≫ z)))) (Category.assoc E F G)
      have e6 := congrArg (fun z => A ≫ (B ≫ (C ≫ (D ≫ (E ≫ z))))) i'.conormalObjIsoPullbackKer.inv_hom_id
      have e7 := congrArg (fun z => A ≫ (B ≫ (C ≫ (D ≫ z)))) (Category.comp_id E)
      exact (hR.trans (e1.trans (e2.trans (e3.trans (e4.trans (e5.trans (e6.trans e7))))))).symm

end HodgeAtoms
