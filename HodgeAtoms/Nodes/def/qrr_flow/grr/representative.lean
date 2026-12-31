module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.derived_comparison
public import HodgeAtoms.Nodes.«def».qrr_flow.three.model
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.child2.sheaf_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleIdIso
public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- The Cartesian pullback of an etale representative represents the ordinary pullback. -/
theorem qrrFlowGRRRepresentative {M T : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hT : IsDeligneMumford T) (g : StackInGroupoids.Hom T M)
    (E : StackFiniteLocallyFreeModule M) (V : ModEt[M])
    (e : (SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ V) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison T).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E)) ≅
      (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g hM hT)).obj V) := by
  let P := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism g hM hT)
  let c := structureSheafComparison T
  let G := SheafOfModules.restrictScalars.{1} c.hom
  let H := SheafOfModules.restrictScalars.{1} c.inv
  obtain ⟨j⟩ := stackFiniteLocallyFree_toEtale_pullback_iso g hM hT E
  exact ⟨G.mapIso (j.symm ≪≫ H.mapIso (P.mapIso e)) ≪≫
    (sheafRestrictEquiv c).counitIso.app _⟩

/-- A generated summand in the stable-map index resolution, pulled back to
a matching stack, represents the ordinary direct image on the changed curve. -/
theorem qrrFlowGRRGeneratedPull
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    (A : NodalSchemeChart U.proj)
    (het : IsRepresentableWith (HoldsViaSome @Etale) A.toBase)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) A.toBase)
    {T D : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hD : IsDeligneMumford D)
    {g : StackInGroupoids.Hom T (stableMapDMRealization Y n β).X}
    {k : StackInGroupoids.Hom D U.curve} {q : StackInGroupoids.Hom D T}
    (sq : TwoCartesianSquareAt (Y := D.toSchPseudofunctor) U.proj g k q)
    (f : StackInGroupoids.Hom D (schemeStack Y.scheme))
    (compat : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := D.toSchPseudofunctor) (G := (schemeStack Y.scheme).toSchPseudofunctor)) (k.vcomp U.f) f)
    (F : ModEt[schemeStack Y.scheme])
    (hF : SheafOfModules.isFiniteLocallyFree (Oet[schemeStack Y.scheme]) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType)
    (E : StackFiniteLocallyFreeModule (stableMapDMRealization Y n β).X)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison _).hom).obj
      (stackFiniteLocallyFree_toEtale E) ≅ U.pushPull (stableMapDMRealization_dm Y n β).1 F) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison T).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g E)) ≅
        (moduleDirectImage (inducedEtaleRingedToposMorphism q hT hD)).obj
          ((modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f
            (schemeStack_isDeligneMumford Y.scheme) hD)).obj F)) := by
  let hM := (stableMapDMRealization_dm Y n β).1
  let M := stableMapDMRealization Y n β
  let C : StackOver (Spec (.of ℂ)) := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let π : StackOver.Hom C M := StackOver.Hom.mk' U.proj (fun _ _ => rfl)
  let hC := U.isDeligneMumford
  let hY := schemeStack_isDeligneMumford Y.scheme
  let G := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism U.f hY hC)).obj F
  have hG : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing C.X.toSchPseudofunctor)) G :=
    isFiniteLocallyFree_modulePullback_of_isFiniteLocallyFree _ _
      (inducedEtaleRingedToposMorphism U.f hY hC) hF
  obtain ⟨s, hs⟩ := hg
  have hv : StackFibreAcyclic π hC hM G :=
    (stackFibreAcyclic_iff π hC hM G).mpr
      ((exists_generatingSections_modulePullback _ _
        (inducedEtaleRingedToposMorphism U.f hY hC) s hs).elim
          (fibreAcyclic_of_generatingSections π hC G hG))
  obtain ⟨data⟩ := stackAcyclicPushforwardBaseChange π hC hM
    U.isProper U.isFlat (universalCurvePushforwardResolution_fibre Y n β U)
  have hf : IsRepresentableWith (fun _ _ _ => True) U.proj := by
    obtain ⟨u,v,h⟩ := (isRepresentableWith_iff U.proj).mp U.isFlat
    refine (isRepresentableWith_iff U.proj).mpr ⟨u,v,?_⟩
    intro Z z
    obtain ⟨R,_⟩ := h Z z
    exact ⟨R,trivial⟩
  obtain ⟨i⟩ := qrrFlowGRRRepresentative hM hT g E _ e
  rw [U.pushPull_def] at i
  obtain ⟨j⟩ := qrrFlowGRRDerivedComparison π hC hM data hf A het hsurj hD hT sq G hG hv
  exact ⟨i ≪≫ j ≪≫ (moduleDirectImage (inducedEtaleRingedToposMorphism q hT hD)).mapIso
    (((etaleModuleCompIso U.f k hY hC hD).symm ≪≫ etaleModuleTwoIso compat hY hD).app F)⟩

end HodgeAtoms.Stack
