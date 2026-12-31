module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_slice_counit_component
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.CoheratorInternalHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)

attribute [local irreducible] modulePullback evaluateDirectImageSection

set_option backward.isDefEq.respectTransparency false in
/-- The sliced degree-restriction adjunction at a chart: its counit is an isomorphism
at quasi-coherent modules, at kernels and cokernels of maps between them, and at
middles of short exact sequences with quasi-coherent ends. -/
@[blueprint "relative_cech_total_qc_weak_serre.slice_counit"]
theorem slice_counit_aux2 {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (n : SemiSimplexCategoryᵒᵖ)
    (V : Chart (D.obj n))
    (hflat : ∀ {k m : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ m),
      PreservesFiniteLimits (modulePullback (Ring (D.obj m)) (Ring (D.obj k))
        (EtMap (D.obj k) (D.obj m) (D.map φ)))) :
    let ι := Incl D n
    let J := (etaleTopology (Level (D.obj n))).over V
    let K := (SimplicialSpaceEtaleSite.topology D).over (ι.obj V)
    let R := (Ring (D.obj n)).over V
    let S := (SimplicialSpaceEtaleSite.structureSheaf D).over (ι.obj V)
    let j := Over.post (X := V) ι
    ∃ (hc : j.IsContinuous J K),
      letI := hc
      let α : R ⟶ (j.sheafPushforwardContinuous CommRingCat.{u + 1} J K).obj S :=
        ⟨Functor.whiskerLeft (Over.forget V).op
          (simplicialDegreeStructureSheafIso (X := D) n).hom⟩
      let ρ := SheafOfModules.pushforward.{u + 1} (F := j) (J := J) (K := K)
        ((sheafCompose J (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map α)
      ∃ (p : RingedToposMorphism R S) (a : CategoryTheory.Adjunction (modulePullback R S p) ρ),
        (∀ (M : SheafOfModules.{u + 1}
            (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))),
          M.IsQuasicoherent → IsIso (a.counit.app (M.over ((Incl D n).obj V)))) ∧
        (∀ {M N : SheafOfModules.{u + 1}
            (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
          (f : M ⟶ N) (kk : KernelFork f), IsLimit kk → M.IsQuasicoherent → N.IsQuasicoherent →
          IsIso (a.counit.app (kk.pt.over ((Incl D n).obj V)))) ∧
        (∀ {M N : SheafOfModules.{u + 1}
            (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
          (f : M ⟶ N) (cc : CokernelCofork f), IsColimit cc → M.IsQuasicoherent →
          N.IsQuasicoherent → IsIso (a.counit.app (cc.pt.over ((Incl D n).obj V)))) ∧
        (∀ (S : ShortComplex (SheafOfModules.{u + 1}
            (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))),
          S.ShortExact → S.X₁.IsQuasicoherent → S.X₃.IsQuasicoherent →
          IsIso (a.counit.app (S.X₂.over ((Incl D n).obj V)))) := by
  have hc : (Over.post (X := V) (Incl D n)).IsContinuous
      ((etaleTopology (Level (D.obj n))).over V)
      ((SimplicialSpaceEtaleSite.topology D).over ((Incl D n).obj V)) := by
    haveI : (Incl D n).IsContinuous (etaleTopology (Level (D.obj n)))
        (SimplicialSpaceEtaleSite.topology D) :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
        (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D n H)⟩
    exact Stacks.CategoryTheory.Functor.isContinuous_overPost _ _ _ _
  obtain ⟨p, a, hcomp⟩ := simplicialSlice_counit_component D n V hc
  refine ⟨hc, p, a, ?_, ?_, ?_, ?_⟩
  · intro M hM
    haveI : ∀ T : Over ((Incl D n).obj V),
        IsIso ((a.counit.app (M.over ((Incl D n).obj V))).val.app (op T)) := by
      intro T
      exact hcomp M T ((simplicialFaceCartesian_iff T.hom.hom.right M).mp
        (qc_face_cartesian T.hom.hom.right hM))
    haveI : ∀ X : (Over ((Incl D n).obj V))ᵒᵖ,
        IsIso ((a.counit.app (M.over ((Incl D n).obj V))).val.app X) :=
      fun X => inferInstanceAs (IsIso ((a.counit.app
        (M.over ((Incl D n).obj V))).val.app (op X.unop)))
    haveI : IsIso (a.counit.app (M.over ((Incl D n).obj V))).val :=
      Stacks.PresheafOfModules.isIso_of_isIso_app (a.counit.app (M.over ((Incl D n).obj V))).val
        (fun X => inferInstanceAs (IsIso ((a.counit.app (M.over ((Incl D n).obj V))).val.app (op X.unop))))
    haveI : IsIso ((SheafOfModules.forget _).map (a.counit.app (M.over ((Incl D n).obj V)))) :=
      inferInstanceAs (IsIso (a.counit.app (M.over ((Incl D n).obj V))).val)
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _)
  · intro M N f kk hk hM hN
    haveI : ∀ T : Over ((Incl D n).obj V),
        IsIso ((a.counit.app (kk.pt.over ((Incl D n).obj V))).val.app (op T)) := by
      intro T
      haveI := hflat T.hom.hom.right
      exact hcomp kk.pt T ((simplicialFaceCartesian_iff T.hom.hom.right kk.pt).mp
        ((face_cartesian_closure T.hom.hom.right).1 f kk hk
          (qc_face_cartesian T.hom.hom.right hM) (qc_face_cartesian T.hom.hom.right hN)))
    haveI : ∀ X : (Over ((Incl D n).obj V))ᵒᵖ,
        IsIso ((a.counit.app (kk.pt.over ((Incl D n).obj V))).val.app X) :=
      fun X => inferInstanceAs (IsIso ((a.counit.app
        (kk.pt.over ((Incl D n).obj V))).val.app (op X.unop)))
    haveI : IsIso (a.counit.app (kk.pt.over ((Incl D n).obj V))).val :=
      Stacks.PresheafOfModules.isIso_of_isIso_app (a.counit.app (kk.pt.over ((Incl D n).obj V))).val
        (fun X => inferInstanceAs (IsIso ((a.counit.app (kk.pt.over ((Incl D n).obj V))).val.app (op X.unop))))
    haveI : IsIso ((SheafOfModules.forget _).map (a.counit.app (kk.pt.over ((Incl D n).obj V)))) :=
      inferInstanceAs (IsIso (a.counit.app (kk.pt.over ((Incl D n).obj V))).val)
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _)
  · intro M N f cc hc hM hN
    haveI : ∀ T : Over ((Incl D n).obj V),
        IsIso ((a.counit.app (cc.pt.over ((Incl D n).obj V))).val.app (op T)) := by
      intro T
      haveI := hflat T.hom.hom.right
      exact hcomp cc.pt T ((simplicialFaceCartesian_iff T.hom.hom.right cc.pt).mp
        ((face_cartesian_closure T.hom.hom.right).2.1 f cc hc
          (qc_face_cartesian T.hom.hom.right hM) (qc_face_cartesian T.hom.hom.right hN)))
    haveI : ∀ X : (Over ((Incl D n).obj V))ᵒᵖ,
        IsIso ((a.counit.app (cc.pt.over ((Incl D n).obj V))).val.app X) :=
      fun X => inferInstanceAs (IsIso ((a.counit.app
        (cc.pt.over ((Incl D n).obj V))).val.app (op X.unop)))
    haveI : IsIso (a.counit.app (cc.pt.over ((Incl D n).obj V))).val :=
      Stacks.PresheafOfModules.isIso_of_isIso_app (a.counit.app (cc.pt.over ((Incl D n).obj V))).val
        (fun X => inferInstanceAs (IsIso ((a.counit.app (cc.pt.over ((Incl D n).obj V))).val.app (op X.unop))))
    haveI : IsIso ((SheafOfModules.forget _).map (a.counit.app (cc.pt.over ((Incl D n).obj V)))) :=
      inferInstanceAs (IsIso (a.counit.app (cc.pt.over ((Incl D n).obj V))).val)
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _)
  · intro S hS h₁ h₃
    haveI : ∀ T : Over ((Incl D n).obj V),
        IsIso ((a.counit.app (S.X₂.over ((Incl D n).obj V))).val.app (op T)) := by
      intro T
      haveI := hflat T.hom.hom.right
      exact hcomp S.X₂ T ((simplicialFaceCartesian_iff T.hom.hom.right S.X₂).mp
        ((face_cartesian_closure T.hom.hom.right).2.2 S hS
          (qc_face_cartesian T.hom.hom.right h₁) (qc_face_cartesian T.hom.hom.right h₃)))
    haveI : ∀ X : (Over ((Incl D n).obj V))ᵒᵖ,
        IsIso ((a.counit.app (S.X₂.over ((Incl D n).obj V))).val.app X) :=
      fun X => inferInstanceAs (IsIso ((a.counit.app
        (S.X₂.over ((Incl D n).obj V))).val.app (op X.unop)))
    haveI : IsIso (a.counit.app (S.X₂.over ((Incl D n).obj V))).val :=
      Stacks.PresheafOfModules.isIso_of_isIso_app (a.counit.app (S.X₂.over ((Incl D n).obj V))).val
        (fun X => inferInstanceAs (IsIso ((a.counit.app (S.X₂.over ((Incl D n).obj V))).val.app (op X.unop))))
    haveI : IsIso ((SheafOfModules.forget _).map (a.counit.app (S.X₂.over ((Incl D n).obj V)))) :=
      inferInstanceAs (IsIso (a.counit.app (S.X₂.over ((Incl D n).obj V))).val)
    exact isIso_of_reflects_iso _ (SheafOfModules.forget _)

end HodgeAtoms.Stack
