module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_affine
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_terminal
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_point_square.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_point
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_pullback_chart_eq
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_values
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_chart_eval
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_restriction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_restriction_square
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_local
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection.smooth_chart_of_square

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_pullback.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stackFiniteLocallyFree_etalePullbackComparison_basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section_eq_cast
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.chart_points
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts_public.schemeModulePullbackSquare.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.etale_pullback_basic_section.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents_pullback.basic_aux
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api

/-!
# The pullback of a conormal surjection presents the pullback of the map
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Section identification for basic transport: the direct image of the adjunction unit
section is the homEquiv class. -/
  theorem conormalPresents_pullback_hsec {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom P Z}
    {p : StackInGroupoids.Hom P F}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    {N : StackFiniteLocallyFreeModule F}
    {q : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule i hX hF}
    {b : (dmModulePullback p hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (VF : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (sF : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier VF))
    (wF : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op VF))
    (hqF : q.val.app (op VF)
        (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF) =
      dmConormalClass i hX hF VF wF)
    (t0 : ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism p hF hP)).obj
        ((dmModulePullback p hF hP).obj
          ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
            (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))))).val.obj (op VF))
    (ht0 : t0 =
    (((dmModulePullbackAdj p hF hP).unit.app
      ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)))).val.app (op VF))
      (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
        (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF))) : ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism p hF hP)).map
        ((dmModulePullback p hF hP).map q ≫ b)).val.app (op VF) t0 =
      ((dmModulePullbackAdj p hF hP).homEquiv _ _ b).val.app (op VF)
        (dmConormalClass i hX hF VF wF) := by
    rw [ht0]
    have hcastid : (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N)
        (op VF)).symm (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_dual N) (op VF) sF)) =
      stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF := rfl
    have hunit : ((Sheaf.moduleDirectImage
          (inducedEtaleRingedToposMorphism p hF hP)).map
          ((dmModulePullback p hF hP).map q)).val.app (op VF)
          ((((dmModulePullbackAdj p hF hP).unit.app
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)))).val.app
            (op VF))
          (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF))) =
        ((dmModulePullbackAdj p hF hP).unit.app (dmConormalModule i hX hF)).val.app (op VF)
          (q.val.app (op VF)
            (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
              (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF))) := by
      have hn := congrArg (fun θ => (θ.val.app (op VF)).hom
        (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
          (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF)))
        ((dmModulePullbackAdj p hF hP).unit.naturality q)
      exact hn.symm
    rw [CategoryTheory.Functor.map_comp]
    change ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hF hP)).map b).val.app
        (op VF)
        (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hF hP)).map
          ((dmModulePullback p hF hP).map q)).val.app (op VF)
          ((((dmModulePullbackAdj p hF hP).unit.app
            ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
              (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)))).val.app (op VF))
          (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF)))) =
      ((dmModulePullbackAdj p hF hP).homEquiv _ _ b).val.app (op VF)
        (dmConormalClass i hX hF VF wF)
    rw [hunit, hcastid, hqF, Adjunction.homEquiv_apply]
    change ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hF hP)).map b).val.app
        (op VF)
        (((dmModulePullbackAdj p hF hP).unit.app (dmConormalModule i hX hF)).val.app (op VF)
          (dmConormalClass i hX hF VF wF)) =
      ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism p hF hP)).map b).val.app
        (op VF)
        (((dmModulePullbackAdj p hF hP).unit.app (dmConormalModule i hX hF)).val.app (op VF)
          (dmConormalClass i hX hF VF wF))
    rfl

/-- Basic-section transport: if a basic pullback section comes from a section on an étale object
of `F` whose image under `q` is a conormal class, and that class pulls back along the section
pair to the class of `wP`, then `q'` sends the basic section to that class. -/
theorem conormalPresents_pullback_basic {F X P Z : StackInGroupoids.{u}}
    {i : StackInGroupoids.Hom F X} {j : StackInGroupoids.Hom P Z}
    {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (c : Cell(P, X; p.vcomp i, j.vcomp g))
    {N : StackFiniteLocallyFreeModule F}
    {q : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule i hX hF}
    {b : (dmModulePullback p hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb : IsDmConormalBaseChange hF hX hP hZ i g p j c b)
    {q' : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) ⟶
        dmConormalModule j hZ hP}
    (hq : (show (dmModulePullback p hF hP).obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
            (stackFiniteLocallyFree_dual N)) ≫ q' =
      (dmModulePullback p hF hP).map q ≫ b)
    (VF : AlgebraicSpaceEtaleObject F.toSchPseudofunctor)
    (VP : AlgebraicSpaceEtaleObject P.toSchPseudofunctor)
    (α : ((sectionPairFunctor p hF hP).obj VF).obj.obj (op VP))
    (sF : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier VF))
    (wF : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op VF))
    (wP : (cotangentKernelInSourceRing.{u + 1}
      (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op VP))
    (hqF : q.val.app (op VF)
        (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF) =
      dmConormalClass i hX hF VF wF)
    (hx : dmConormalKernelInclusion j hZ hP VP wP =
      cotangentPulledBackRingSections (inducedEtaleRingedToposMorphism p hF hP).geometric
        (dmConormalBaseChangeRingMap hF hX hP hZ i g p j c)
        (dmSectionPairPoint p hF hP α)
        (dmConormalKernelInclusion i hX hF VF wF)) :
    q'.val.app (op VP)
        (stackFiniteLocallyFree_toEtaleSection
          (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N)) (op VP)
          (stackFiniteLocallyFree_etalePullbackSection p hF hP
            (stackFiniteLocallyFree_dual N) VF sF VP α)) =
      dmConormalClass j hZ hP VP wP := by
  have hcast : ∀ t : ((Sheaf.moduleDirectImage
        (inducedEtaleRingedToposMorphism p hF hP)).obj
        (dmConormalModule j hZ hP)).val.obj (op VF),
      etaleDirectImageCastEval p hF hP VF t VP α =
        dmEvaluateDirectImage p hF hP (dmConormalModule j hZ hP)
          (dmSectionPairPoint p hF hP α) t := by
    intro t
    obtain ⟨pairIso, hpair1, hpair2⟩ := exists_dmSectionPairPoint_iso p hF hP
    rw [dmEvaluateDirectImage_eq, hpair2 VF VP α,
      etaleDirectImageCastEval_eq_cast p hF hP VF t VP α]
    exact (hpair1 VF (cast (inducedEtaleDirectImage_obj_eq p hF hP
      (dmConormalModule j hZ hP) (op VF)) t) VP α).symm
  rw [← stackFiniteLocallyFree_etalePullbackComparison_basic p hF hP
    (stackFiniteLocallyFree_dual N) VF sF VP α]
  simp only [← CategoryTheory.comp_apply]
  refine HodgeAtoms.Stack.etalePullbackComparison_basic_aux p hF hP VF VP α
    ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)))
    (dmConormalModule j hZ hP)
    (stackFiniteLocallyFree_etalePullbackComparison p hF hP (stackFiniteLocallyFree_dual N) ≫ q')
    (cast (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm
      (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF))
    (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF)
    ?_ (dmConormalClass j hZ hP VP wP)
    (stackFiniteLocallyFree_etalePullbackBasicSection p hF hP
      (stackFiniteLocallyFree_dual N) VF sF VP α) ?_ ?_
  · exact cast_eq (restrictScalars_etale_obj_eq hF (stackFiniteLocallyFree_dual N) (op VF)).symm _
  · refine (stackFiniteLocallyFree_etalePullbackBasicSection_eq_cast p hF hP
        (stackFiniteLocallyFree_dual N) VF sF VP α).trans ?_
    refine congrArg (fun t => etaleDirectImageCastEval p hF hP VF t VP α) ?_
    exact congrArg (fun z => (((Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP)).unit.app
        ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
          (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)))).val.app (op VF) z)) rfl
  · have hc : HEq (stackFiniteLocallyFree_etalePullbackComparison p hF hP
        (stackFiniteLocallyFree_dual N) ≫ q')
        ((dmModulePullback p hF hP).map q ≫ b) := by
      rw [← hq]
      with_unfolding_all exact HEq.rfl
    have key : (Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP)).homEquiv _ _
        (stackFiniteLocallyFree_etalePullbackComparison p hF hP
          (stackFiniteLocallyFree_dual N) ≫ q') =
        q ≫ (dmModulePullbackAdj p hF hP).homEquiv _ _ b :=
      HodgeAtoms.Stack.homEquiv_eq_of_heq
        (Sheaf.modulePullbackDirectImageAdjunction
          (structureSheafCommRing F.toSchPseudofunctor)
          (structureSheafCommRing P.toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism p hF hP))
        (dmModulePullbackAdj p hF hP) (by unfold dmModulePullback; with_unfolding_all rfl)
        (dmModulePullbackAdj_heq p hF hP).symm q b hc
    have hcast_apply : ∀ {s t z : Type (u + 1)} (h : s = t) (f : t → z) (g' : s → z),
        HEq f g' → ∀ a : s, f (cast h a) = g' a := by
      intro s t z h f g' hfg a
      cases h
      simp only [eq_of_heq hfg, cast_eq]
    refine ((etaleDirectImageCastEval_eq_cast p hF hP VF _ VP α).trans
      (hcast_apply (inducedEtaleDirectImage_obj_eq p hF hP (dmConormalModule j hZ hP) (op VF))
        (fun m => m.hom.app (op VP) α)
        (fun a => (show (sectionPairFunctor p hF hP).obj VF ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj
              (dmConormalModule j hZ hP) from a).hom.app (op VP) α)
        HEq.rfl _)).symm.trans ?_
    rw [hcast, key]
    change dmEvaluateDirectImage p hF hP (dmConormalModule j hZ hP)
        (dmSectionPairPoint p hF hP α)
        (((dmModulePullbackAdj p hF hP).homEquiv _ _ b).val.app (op VF)
          (q.val.app (op VF)
            (stackFiniteLocallyFree_toEtaleSection (stackFiniteLocallyFree_dual N) (op VF) sF))) =
      dmConormalClass j hZ hP VP wP
    rw [hqF]
    exact hb.app_dmConormalClass VF VP (dmSectionPairPoint p hF hP α) wF wP hx

/-- A specified value of the pullback along a composite is also the value
obtained by pulling the conormal map back one square at a time. -/
theorem conormal_pullback_paste_value {Z : StackInGroupoids.{u}} (N : StackFiniteLocallyFreeModule Z)
    {x'' x' x : Pseudofunctor.CoGrothendieck Z.toSchPseudofunctor} (f : x'' ⟶ x') (g : x' ⟶ x)
    {T T' T'' : Scheme.{u}} {i : x.base ⟶ T} {i' : x'.base ⟶ T'} {i'' : x''.base ⟶ T''}
    [AlgebraicGeometry.IsClosedImmersion i] [AlgebraicGeometry.IsClosedImmersion i']
    [AlgebraicGeometry.IsClosedImmersion i''] {r : T' ⟶ T} {r' : T'' ⟶ T'}
    (sq : IsPullback i' g.base r i) (sq' : IsPullback i'' f.base r' i')
    (h : x'' ⟶ x) (hh : h = f ≫ g) {ρ : T'' ⟶ T} (hρ : ρ = r' ≫ r)
    (sq'' : IsPullback i'' h.base ρ i) (q : (N.pullback x).dual.obj ⟶ i.conormal.obj)
    (b : (N.pullback x'').dual.obj ⟶ i''.conormal.obj)
    (hb : b =
      (dualPullbackIsoOfIso h.base (N.pullback x) (N.pullback x'')
          (stackFiniteLocallyFree_trans N h)).inv ≫
        (Scheme.Modules.pullback h.base).map q ≫ conormalCartesianMap sq'')
    (z : Γ((N.pullback x'').dual.obj, ⊤)) (w : Γ(i''.conormal.obj, ⊤))
    (hw : b.app ⊤ z = w) :
    ((dualPullbackIsoOfIso f.base (N.pullback x') (N.pullback x'')
        (stackFiniteLocallyFree_trans N f)).inv ≫
      (Scheme.Modules.pullback f.base).map
        ((dualPullbackIsoOfIso g.base (N.pullback x) (N.pullback x')
            (stackFiniteLocallyFree_trans N g)).inv ≫
          (Scheme.Modules.pullback g.base).map q ≫ conormalCartesianMap sq) ≫
        conormalCartesianMap sq' ).app ⊤ z = w := by
  have he := dual_to_conormal_pullback_comp N f g sq sq' h hh hρ sq'' q
  exact (congrArg (fun k => Scheme.Modules.Hom.app k ⊤ z) (he.trans hb.symm)).trans hw

attribute [local irreducible] dualPullbackIsoOfIso conormalCartesianMap stackFiniteLocallyFree_trans
  Scheme.Modules.Hom.app Scheme.Modules.pullback
/-- Evaluate the dual family at the chart's own point in the presentation criterion. -/
theorem conormalPresents_chart_self {F X : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {N : StackFiniteLocallyFreeModule F} (Q : StackConormalSurjection i N)
    (p : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶
        dmConormalModule i hX hF)
    (h : ConormalSurjectionPresents Q p) :
  ∀ (c : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (_ : IsDmCartesianChart c)
    (hc : AlgebraicGeometry.IsClosedImmersion c.schemeMap),
    let φ : StackInGroupoids.Hom (ofAlgSpace c.source.object.V) (ofAlgSpace c.target.object.V) :=
      HodgeAtoms.Stack.ofPresheafHom c.square.1.hom
    let y : Pseudofunctor.CoGrothendieck (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
      schemePointObject (T := c.source.U) (ofPresheafHom c.source.chart.inv.hom)
    let j : c.source.object.V.obj.Elements := Functor.elementsMk _ (op c.source.U)
      (c.source.chart.inv.hom.app (op c.source.U) (𝟙 c.source.U))
    let y₂ : Pseudofunctor.CoGrothendieck (ofAlgSpace c.target.object.V).toSchPseudofunctor :=
      schemePointObject (T := c.target.U) (ofPresheafHom c.target.chart.inv.hom)
    let x := (Pseudofunctor.CoGrothendieck.map c.source.object.v).obj y
    ∀ (e : (Pseudofunctor.CoGrothendieck.map φ).obj y ⟶ y₂) (_ : e.base = c.schemeMap)
      (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t) (a : x ⟶ A.u)
      (b : (Pseudofunctor.CoGrothendieck.map c.target.object.v).obj (y₂) ⟶ schemePointObject A.t)
      (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
        squareCellComponent c.source.object.v i φ c.target.object.v c.square.2.symm y ≫
          (Pseudofunctor.CoGrothendieck.map c.target.object.v).map e ≫ b)
      (sq : IsPullback c.schemeMap (show c.source.U ⟶ A.u.base from a.base)
        (show c.target.U ⟶ A.T from b.base) A.immersion),
      let D := stackFiniteLocallyFree_dual N
      let E : FiniteLocallyFreeSheaf c.source.U := N.pullback x
      let qc : E.dual.obj ⟶ c.schemeMap.conormal.obj :=
        (dualPullbackIsoOfIso (show c.source.U ⟶ A.u.base from a.base) (N.pullback A.u) E
          (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show c.source.U ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
          @conormalCartesianMap A.u.base c.source.U A.T c.target.U A.immersion c.schemeMap
            a.base b.base A.closed hc sq
      let I := c.schemeMap.ker.sheaf
      ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier c.source.object))
        (σ : Γ(I, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op c.source.object)),
        qc.app ⊤ (s.1 j) =
          Scheme.Modules.Hom.app c.schemeMap.conormalObjIsoPullbackKer.inv ⊤
            (Scheme.Hom.pullbackSections c.schemeMap I ⊤ σ) →
        dmConormalKernelInclusion i hX hF c.source.object w =
          dmConormalPulledBackFunction i hX hF (dmSectionPairPoint i hX hF c.square)
            (dmChartFunction c.target (c.schemeMap.ker.sheafι.app ⊤ σ)) →
        p.val.app (op c.source.object)
            (stackFiniteLocallyFree_toEtaleSection D (op c.source.object) s) =
          dmConormalClass i hX hF c.source.object w := by
  intro c hc hcl φ y j y₂ x e he A hA a b hab sq D E qc I s σ w hz hw
  exact (conormalSurjectionPresents_iff_pullback Q p).mp h c hc hcl e he A hA a b hab sq
    s (s.1 j) σ w (dual_chart_eval N x _) hz hw

/-- Verify the presentation on affine chart pairs, for any smooth test chart. -/
theorem conormalPresents_pullback_on_chart {F X P Z : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {j : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (hi : Stack.IsClosedImmersion i) (c : Cell(P, X; p.vcomp i, j.vcomp g))
    (hc : IsTwoCartesianWithCell i g p j c)
    {N : StackFiniteLocallyFreeModule F} {Q : StackConormalSurjection i N}
    {q : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule i hX hF}
    (h : ConormalSurjectionPresents Q q)
    {b : (dmModulePullback p hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb : IsDmConormalBaseChange hF hX hP hZ i g p j c b)
    {q' : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) ⟶
        dmConormalModule j hZ hP}
    (hq : (show (dmModulePullback p hF hP).obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
            (stackFiniteLocallyFree_dual N)) ≫ q' =
      (dmModulePullback p hF hP).map q ≫ b)
    {Q' : StackConormalSurjection j (stackFiniteLocallyFree_pullback p N)}
    (hQ : ∀ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map p).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
          squareCellComponent p i j g c B.u ≫ (Pseudofunctor.CoGrothendieck.map g).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q'.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback p N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq)
    (hj : Stack.IsClosedImmersion j)
    (a : RelativeDifferentialChart (f := i) (hX := hF) (hY := hX)) (ha : IsDmCartesianChart a)
    (d : RelativeDifferentialChart (f := j) (hX := hP) (hY := hZ)) (hd : IsDmCartesianChart d)
    [IsAffine a.target.U] [IsAffine d.target.U] [hcl : AlgebraicGeometry.IsClosedImmersion d.schemeMap]
    (m : ((sectionPairFunctor g hX hZ).obj a.target.object).obj.obj (op d.target.object)) :
    let φ : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace d.target.object.V) :=
      ofPresheafHom d.square.1.hom
    let y := schemePointObject (X := ofAlgSpace d.source.object.V) (T := d.source.U)
      (ofPresheafHom d.source.chart.inv.hom)
    let z := schemePointObject (X := ofAlgSpace d.target.object.V) (T := d.target.U)
      (ofPresheafHom d.target.chart.inv.hom)
    let x := (CoGrothendieck.map d.source.object.v).obj y
    let k := Functor.elementsMk d.source.object.V.obj (op d.source.U)
      (d.source.chart.inv.hom.app (op d.source.U) (𝟙 d.source.U))
    ∀ (e : (CoGrothendieck.map φ).obj y ⟶ z) (_ : e.base = d.schemeMap)
      (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (r : x ⟶ B.u) (t : (CoGrothendieck.map d.target.object.v).obj z ⟶ schemePointObject B.t)
      (_ : (CoGrothendieck.map j).map r ≫ B.arrow =
        (squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
          (CoGrothendieck.map d.target.object.v).map e) ≫ t)
      (sq : IsPullback d.schemeMap r.base t.base B.immersion),
      let N' := stackFiniteLocallyFree_pullback p N
      let D := stackFiniteLocallyFree_dual N'
      let qb := (dualPullbackIsoOfIso r.base (N'.pullback B.u) (N'.pullback x)
        (stackFiniteLocallyFree_trans N' r)).inv ≫ (Scheme.Modules.pullback r.base).map (Q'.map B hB) ≫
        @conormalCartesianMap B.u.base d.source.U B.T d.target.U B.immersion d.schemeMap
          r.base t.base B.closed hcl sq
      ∀ (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor D.carrier d.source.object))
        (τ : Γ(d.schemeMap.ker.sheaf, ⊤))
        (w : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism j hZ hP).structureMap).val.obj (op d.source.object)),
        qb.app ⊤ (s.1 k) = Scheme.Modules.Hom.app d.schemeMap.conormalObjIsoPullbackKer.inv ⊤
          (d.schemeMap.pullbackSections d.schemeMap.ker.sheaf ⊤ τ) →
        dmConormalKernelInclusion j hZ hP d.source.object w =
          dmConormalPulledBackFunction j hZ hP (dmSectionPairPoint j hZ hP d.square)
            (dmChartFunction d.target (d.schemeMap.ker.sheafι.app ⊤ τ)) →
        ((dualPullbackEtaleIso p N).inv ≫ q').val.app (op d.source.object)
          (stackFiniteLocallyFree_toEtaleSection D (op d.source.object) s) =
            dmConormalClass j hZ hP d.source.object w := by
  intro φ y z x k e he B hB r t hrt sq N' D qb s τ w hτ hw
  have hac : AlgebraicGeometry.IsClosedImmersion a.schemeMap :=
    (isClosedImmersion_dmCartesianChart hi).2 a ha
  have ht := dmChartSquare_isPullback hi c hc a ha d hd m
  have hs := ht.2
  refine ht.1.exists.elim fun α hα => ?_
  refine (etalePullbackSection_point i hF hX a.source a.target a.square).elim fun ea hea₂ => ?_
  have hea := hea₂.1
  refine (etalePullbackSection_point p hP hF d.source a.source α).elim fun eu heu₂ => ?_
  have heu := heu₂.1
  have hu := heu₂.2
  refine (etalePullbackSection_point g hZ hX d.target a.target m).elim fun ev hev₂ => ?_
  have hev := hev₂.1
  let Aφ : StackInGroupoids.Hom (ofAlgSpace a.source.object.V) (ofAlgSpace a.target.object.V) :=
    ofPresheafHom a.square.1.hom
  let ay := schemePointObject (X := ofAlgSpace a.source.object.V) (T := a.source.U)
    (ofPresheafHom a.source.chart.inv.hom)
  let ax := (CoGrothendieck.map a.source.object.v).obj ay
  let atgt : StackInGroupoids.Hom (schemeStack a.target.U) X :=
    (ofPresheafHom a.target.chart.inv.hom).vcomp a.target.object.v
  let ar : (CoGrothendieck.map i).obj ax ⟶ schemePointObject atgt :=
    squareCellComponent a.source.object.v i Aφ a.target.object.v a.square.2.symm ay ≫
      (CoGrothendieck.map a.target.object.v).map ea
  have har : ar.base = a.schemeMap := by
    change (squareCellComponent a.source.object.v i Aφ a.target.object.v a.square.2.symm ay).base ≫ ea.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact hea
  have hter := terminal_of_dmCartesianChart hi a ha ar har
  have hsm := hter.1
  have hterm := hter.2
  let A : ClosedBaseChangeChart i := ⟨a.target.U, atgt, ax, ar,
    by change AlgebraicGeometry.IsClosedImmersion (show a.source.U ⟶ a.target.U from ar.base)
       rw [har]; exact hac, hterm⟩
  have hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t := hsm
  have : AlgebraicGeometry.IsClosedImmersion A.immersion := A.closed
  have : AlgebraicGeometry.IsClosedImmersion B.immersion := B.closed
  let pu : StackInGroupoids.Hom (ofAlgSpace d.source.object.V) (ofAlgSpace a.source.object.V) :=
    ofPresheafHom α.1.hom
  let pv : StackInGroupoids.Hom (ofAlgSpace d.target.object.V) (ofAlgSpace a.target.object.V) :=
    ofPresheafHom m.1.hom
  let u : (CoGrothendieck.map p).obj x ⟶ ax :=
    squareCellComponent d.source.object.v p pu a.source.object.v α.2.symm y ≫
      (CoGrothendieck.map a.source.object.v).map eu
  let v : (CoGrothendieck.map g).obj ((CoGrothendieck.map d.target.object.v).obj z) ⟶
      schemePointObject atgt :=
    squareCellComponent d.target.object.v g pv a.target.object.v m.2.symm z ≫
      (CoGrothendieck.map a.target.object.v).map ev
  have hub : u.base = relativeChartMap p hP hF d.source a.source α := by
    change (squareCellComponent d.source.object.v p pu a.source.object.v α.2.symm y).base ≫ eu.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact heu
  have hvb : v.base = relativeChartMap g hZ hX d.target a.target m := by
    change (squareCellComponent d.target.object.v g pv a.target.object.v m.2.symm z).base ≫ ev.base = _
    rw [squareCellComponent_base, Category.id_comp]
    exact hev
  let dr := squareCellComponent d.source.object.v j φ d.target.object.v d.square.2.symm y ≫
    (CoGrothendieck.map d.target.object.v).map e
  have hsq := hs α hα
  have huv : (CoGrothendieck.map i).map u ≫ A.arrow =
      squareCellComponent p i j g c x ≫ (CoGrothendieck.map g).map dr ≫ v :=
    chartCompatible_point_square c a d m α hα y eu ev ea e (by
      erw [heu, hea, he, hev]; exact hsq.w.symm)
  have sqA : IsPullback a.schemeMap (𝟙 a.source.U) (𝟙 a.target.U) A.immersion :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, Category.id_comp]; exact har.symm⟩
  have sqd := isPullback_congr_sides hsq hub.symm rfl
  have sqv : IsPullback d.schemeMap u.base v.base A.immersion := by
    have hAeq : A.immersion = a.schemeMap := har
    rw [hAeq]
    exact isPullback_congr_sides sqd rfl hvb.symm
  let qa := (dualPullbackIsoOfIso (𝟙 a.source.U) (N.pullback A.u) (N.pullback ax)
    (stackFiniteLocallyFree_trans N (𝟙 ax))).inv ≫
    (Scheme.Modules.pullback (𝟙 a.source.U)).map (Q.map A hA) ≫ conormalCartesianMap sqA
  refine conormalPresents_pullback_affine c hi hj a ha d hd m α hα N q q'
    (conormalPresents_pullback_basic c hb hq a.source.object d.source.object α)
    u (hu (stackFiniteLocallyFree_dual N)) sqd qa ?_ s τ w ?_ hw
  · exact conormalPresents_chart_self Q q h a ha hac ea hea A hA (𝟙 ax) (𝟙 (schemePointObject atgt))
      (by rw [CategoryTheory.Functor.map_id, Category.id_comp]
          exact (Category.comp_id ar).symm.trans (Category.assoc _ _ _)) sqA
  · have hc₁ := conormalPullback_chart_eq c hQ hj d hd e he B hB r t hrt sq A hA u v huv sqv
    exact conormal_pullback_paste_value N (x := A.u) (x' := ax)
      (x'' := (CoGrothendieck.map p).obj x) (i := A.immersion)
      (i' := a.schemeMap) (i'' := d.schemeMap) u (𝟙 ax) sqA sqd u
      (Category.comp_id _).symm (ρ := v.base) (hvb.trans (Category.comp_id _).symm) sqv (Q.map A hA)
      qb hc₁ (s.1 k) _ hτ

/-- Let `Q` present a map `q` from the dual of `N` to the conormal module of `i`, and let `Q'` be the
pullback of `Q` along a 2-Cartesian square. Then `Q'` presents the pullback of `q` followed by the
conormal base-change map. -/
theorem ConormalSurjectionPresents.pullback {F X P Z : StackInGroupoids.{u}} {i : StackInGroupoids.Hom F X}
    {j : StackInGroupoids.Hom P Z} {p : StackInGroupoids.Hom P F} {g : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (hi : Stack.IsClosedImmersion i) (c : Cell(P, X; p.vcomp i, j.vcomp g))
    (hc : IsTwoCartesianWithCell i g p j c)
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g))
    {N : StackFiniteLocallyFreeModule F} {Q : StackConormalSurjection i N}
    {q : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N)) ⟶ dmConormalModule i hX hF}
    (h : ConormalSurjectionPresents Q q)
    {b : (dmModulePullback p hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb : IsDmConormalBaseChange hF hX hP hZ i g p j c b)
    {q' : (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) ⟶
        dmConormalModule j hZ hP}
    (hq : (show (dmModulePullback p hF hP).obj ((SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_dual N))) ⟶
        (SheafOfModules.restrictScalars (structureSheafComparison P).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback p (stackFiniteLocallyFree_dual N))) from by
          unfold dmModulePullback
          exact stackFiniteLocallyFree_etalePullbackComparison p hF hP
            (stackFiniteLocallyFree_dual N)) ≫ q' =
      (dmModulePullback p hF hP).map q ≫ b)
    {Q' : StackConormalSurjection j (stackFiniteLocallyFree_pullback p N)}
    (hQ : ∀ (B : ClosedBaseChangeChart j) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (A : ClosedBaseChangeChart i) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
        (a : (Pseudofunctor.CoGrothendieck.map p).obj B.u ⟶ A.u)
        (b : (Pseudofunctor.CoGrothendieck.map g).obj (schemePointObject B.t) ⟶ schemePointObject A.t)
        (_ : (Pseudofunctor.CoGrothendieck.map i).map a ≫ A.arrow =
          squareCellComponent p i j g c B.u ≫ (Pseudofunctor.CoGrothendieck.map g).map B.arrow ≫ b)
        (sq : IsPullback B.immersion (show B.u.base ⟶ A.u.base from a.base)
          (show B.T ⟶ A.T from b.base) A.immersion),
        Q'.map B hB =
          (dualPullbackIsoOfIso (show B.u.base ⟶ A.u.base from a.base) (N.pullback A.u)
            ((stackFiniteLocallyFree_pullback p N).pullback B.u)
            (stackFiniteLocallyFree_trans N a)).inv ≫
          (Scheme.Modules.pullback (show B.u.base ⟶ A.u.base from a.base)).map (Q.map A hA) ≫
            conormalCartesianMap sq) :
    ConormalSurjectionPresents (hF := hP) (hX := hZ) Q' ((dualPullbackEtaleIso p N).inv ≫ q') := by
  have hj := isClosedImmersion_of_isTwoCartesianWithCell i g p j c hi hc
  refine conormalPresents_of_affine (hF := hF) (hX := hX) g hi hj ?_
  intro a ha d hd ia id' hdc m
  exact conormalPresents_pullback_on_chart hi c hc h hb hq hQ hj a ha d hd m

end HodgeAtoms
