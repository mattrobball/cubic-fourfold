module

public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_dm_separated_finite_type
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.rank.equivalent_apex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.universal_curve_pushforward_perfect.resolution.api.universalCurvePushforwardResolution_fibre
import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_push_pull.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Base change of universal push-pull on a generated bundle, computed on any
scheme model of the pulled-back curve respecting both projection and evaluation. -/
theorem universalCurvePushPull_of_equivalent_fibre
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (U : StableMapUniversalCurve Y n β)
    {T D : Scheme.{0}} (x : StackInGroupoids.Hom (schemeStack T) (stableMapDMRealization Y n β).X)
    (d : D ⟶ T) (f : D ⟶ Y.scheme)
    (e : Bicategory.Equivalence (schemeStack D).toSchPseudofunctor
      (twoFibreProductStack U.proj x).toSchPseudofunctor)
    (hd : Cell(schemeStack D,schemeStack T;
      e.hom.vcomp (TauCeti.Stack.twoFiberProduct.snd U.proj x),schemeStackMap d))
    (hf : Cell(schemeStack D,schemeStack Y.scheme;
      e.hom.vcomp ((TauCeti.Stack.twoFiberProduct.fst U.proj x).vcomp U.f),schemeStackMap f))
    (F : SheafOfModules.{1}
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)))
    (hF : SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing (schemeStack Y.scheme).toSchPseudofunctor)) F)
    (hg : ∃ s : F.GeneratingSections, s.IsFiniteType) :
    let hM := (stableMapDMRealization_dm Y n β).1
    let hD := schemeStack_isDeligneMumford D
    let hT := schemeStack_isDeligneMumford T
    Nonempty ((modulePullback _ _ (inducedEtaleRingedToposMorphism x hM hT)).obj
      (U.pushPull hM F) ≅
      (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap d) hT hD)).obj
        ((modulePullback _ _ (inducedEtaleRingedToposMorphism (schemeStackMap f)
          (schemeStack_isDeligneMumford Y.scheme) hD)).obj F)) := by
  intro hM hD hT
  let M := stableMapDMRealization Y n β
  let C : StackOver (Spec (.of ℂ)) := ⟨U.curve, U.proj.vcomp M.toBase⟩
  let π : StackOver.Hom C M := StackOver.Hom.mk' U.proj (fun _ _ => rfl)
  let hC := U.isDeligneMumford
  let hY := schemeStack_isDeligneMumford Y.scheme
  let hP := dmStackFibreProduct_isDeligneMumford U.proj x hC hM hT
  let r : StackInGroupoids.Hom (twoFibreProductStack U.proj x) U.curve :=
    TauCeti.Stack.twoFiberProduct.fst U.proj x
  let q : StackInGroupoids.Hom (twoFibreProductStack U.proj x) (schemeStack T) :=
    TauCeti.Stack.twoFiberProduct.snd U.proj x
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
  have hbc := (data.baseChange G hG hv T x).ordinary
  let B := (modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism r hC hP)).obj G
  obtain ⟨cmp⟩ := etaleDirectImageIso_of_equivalent_apex q e (schemeStackMap d) hd hP hD hT B
  let L := modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism e.hom hP hD)
  let valIso := L.mapIso ((etaleModuleCompIso U.f r hY hC hP).symm.app F) ≪≫
    (etaleModuleCompIso (r.vcomp U.f) e.hom hY hP hD).symm.app F ≪≫
    (etaleModuleTwoIso hf hY hD).app F
  rw [StableMapUniversalCurve.pushPull_def]
  exact ⟨(@asIso _ _ _ _ _ hbc) ≪≫ cmp ≪≫
    (moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap d) hT hD)).mapIso valIso⟩

end HodgeAtoms.Stack
