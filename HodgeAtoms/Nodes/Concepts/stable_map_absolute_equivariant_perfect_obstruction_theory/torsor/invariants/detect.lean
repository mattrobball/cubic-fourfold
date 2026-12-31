module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.global_twist_choice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.etaleSchemeChartPullbackSliceIsoGeneral
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules_isEquivalence_general
import StacksFrontier.AlgebraicGeometry.Spaces.ChartModuleRestrictionExact

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- An overlap-compatible map is invertible if it is invertible on a lift
of a surjective étale atlas. -/
theorem dmCompatibleIsoOfLiftAtlas
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) (l.vcomp c))
    {N : DifferentialStackModules Z} {M : DifferentialStackModules P}
    (j : (dmModulePullback c hZ hP).obj N ⟶ M) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M,
      L.map j ≫ e.hom = θ.hom.app N ≫ U.map j →
      IsIso ((dmModulePullback l hP (schemeStack_isDeligneMumford W)).map j) → IsIso j := by
  intro R hR a b F L U θ e hcompat hl
  have hw : IsDeligneMumford (schemeStack W) := schemeStack_isDeligneMumford W
  -- The auxiliary fibre product `D = P ×_Z W` and its first projection.
  set D := twoFibreProductStack c (l.vcomp c) with hDdef
  have hD : IsDeligneMumford D :=
    dmStackFibreProduct_isDeligneMumford c (l.vcomp c) hP hZ hw
  set d : StackInGroupoids.Hom D P :=
    TauCeti.Stack.twoFiberProduct.fst.{1,0} c (l.vcomp c) with hddef
  set q : StackInGroupoids.Hom D (schemeStack W) :=
    TauCeti.Stack.twoFiberProduct.snd.{1,0} c (l.vcomp c) with hqdef
  have hdEt : IsRepresentableWith (HoldsViaSome @Etale) d :=
    twoFiberProductFst_isRepresentableWith_gen c (l.vcomp c)
      (fun _ => inferInstance) (fun _ => inferInstance) he
  have hdSurj : IsRepresentableWith (HoldsViaSome @Surjective) d :=
    twoFiberProductFst_isRepresentableWith_gen c (l.vcomp c)
      (fun _ => inferInstance) (fun _ => inferInstance) hs
  obtain ⟨U₀, s, hsEt, hsSurj⟩ := hD.exists_etale_atlas
  set t : StackInGroupoids.Hom (schemeStack U₀) P := s.vcomp d with htdef
  have hT : IsDeligneMumford (schemeStack U₀) := schemeStack_isDeligneMumford U₀
  have htEt : IsRepresentableWith (HoldsViaSome @Etale) t :=
    compositionRepresentableEtale s d hsEt hdEt
  have htSurj : IsRepresentableWith (HoldsViaSome @Surjective) t :=
    compositionRepresentableSurjective s d hsEt hsSurj hdSurj
  -- The lift `φ : D ⟶ R` of `d` and `q ≫ l`.
  have hcomm1 : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := D.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
      (d.vcomp c) (q.vcomp (l.vcomp c)) :=
    twoFibreProductComm c (l.vcomp c)
  have hassoc : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := D.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
      ((q.vcomp l).vcomp c) (q.vcomp (l.vcomp c)) :=
    Pseudofunctor.StrongTrans.associator q l c
  have hcomm : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := D.toSchPseudofunctor) (G := Z.toSchPseudofunctor))
      (d.vcomp c) ((q.vcomp l).vcomp c) :=
    hcomm1 ≪≫ hassoc.symm
  set φ : StackInGroupoids.Hom D R :=
    TauCeti.Stack.twoFiberProduct.lift c c d (q.vcomp l) hcomm with hφdef
  have hφa : φ.vcomp a = d := twoFiberProduct_lift_comp_fst_eq d (q.vcomp l) hcomm
  have hφb : φ.vcomp b = q.vcomp l := twoFiberProduct_lift_comp_snd_eq d (q.vcomp l) hcomm
  -- Pullback identifications along `φ`.
  have αd : dmModulePullback a hP hR ⋙ dmModulePullback φ hR hD ≅
      dmModulePullback d hP hD := by
    have h := dmModulePullbackComp φ a hD hR hP
    rw [hφa] at h
    exact h
  have αb : dmModulePullback b hP hR ⋙ dmModulePullback φ hR hD ≅
      dmModulePullback (q.vcomp l) hP hD := by
    have h := dmModulePullbackComp φ b hD hR hP
    rw [hφb] at h
    exact h
  have αb' : dmModulePullback b hP hR ⋙ dmModulePullback φ hR hD ≅
      dmModulePullback l hP hw ⋙ dmModulePullback q hw hD :=
    αb ≪≫ (dmModulePullbackComp q l hD hw hP).symm
  have gamt : dmModulePullback d hP hD ⋙ dmModulePullback s hD hT ≅
      dmModulePullback t hP hT :=
    dmModulePullbackComp s d hT hD hP
  -- Pull the compatibility equation back along `φ`.
  have hφeq : (dmModulePullback φ hR hD).map (L.map j) ≫
        (dmModulePullback φ hR hD).map e.hom =
      (dmModulePullback φ hR hD).map (θ.hom.app N) ≫
        (dmModulePullback φ hR hD).map (U.map j) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcompat]
  have hl' : IsIso ((dmModulePullback l hP hw).map j) := hl
  have hUiso : IsIso ((dmModulePullback φ hR hD).map (U.map j)) := by
    apply (NatIso.isIso_map_iff αb' j).mpr
    simp only [Functor.comp_map]
    haveI : IsIso ((dmModulePullback l hP hw).map j) := hl'
    exact ⟨(dmModulePullback q hw hD).map (inv ((dmModulePullback l hP hw).map j)),
      by simp, by simp⟩
  have hLiso : IsIso ((dmModulePullback φ hR hD).map (L.map j)) := by
    have e2 : (dmModulePullback φ hR hD).map (L.map j) =
        (dmModulePullback φ hR hD).map (θ.hom.app N) ≫
          (dmModulePullback φ hR hD).map (U.map j) ≫
          inv ((dmModulePullback φ hR hD).map e.hom) := by
      haveI : IsIso ((dmModulePullback l hP hw).map j) := hl'
      rw [← Category.assoc, ← hφeq]
      simp [Category.assoc]
    rw [e2]
    haveI := hUiso
    infer_instance
  have hdiso : IsIso ((dmModulePullback d hP hD).map j) := by
    apply (NatIso.isIso_map_iff αd j).mp
    simp only [Functor.comp_map]
    exact hLiso
  have ihtiso : IsIso ((dmModulePullback t hP hT).map j) := by
    apply (NatIso.isIso_map_iff gamt j).mp
    simp only [Functor.comp_map]
    haveI := hdiso
    exact ⟨(dmModulePullback s hD hT).map (inv ((dmModulePullback d hP hD).map j)),
      by simp, by simp⟩
  -- Detect invertibility on the étale slice at `t`.
  obtain ⟨ε⟩ := etaleSchemeChartPullbackSliceIsoGeneral hP t htEt
  have hcompiso : IsIso
      (((SheafOfModules.overFunctor
          (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))
          { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt }) ⋙
        normalChartSliceModules hP
          { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt }).map j) := by
    have hsh : IsIso ((Sheaf.modulePullback
        (structureSheafCommRing P.toSchPseudofunctor)
        (structureSheafCommRing (schemeStack U₀).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism t hP hT)).map j) := by
      rw [← dmModulePullback_def]
      exact ihtiso
    exact (NatIso.isIso_map_iff ε j).mp hsh
  haveI : (normalChartSliceModules hP
      { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt }).IsEquivalence :=
    normalChartSliceModules_isEquivalence_general hP _
  have hoveriso : IsIso ((SheafOfModules.overFunctor
      (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))
      { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt }).map j) := by
    rw [Functor.comp_map] at hcompiso
    haveI := hcompiso
    exact isIso_of_reflects_iso
      ((SheafOfModules.overFunctor
        (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))
        { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt }).map j)
      (normalChartSliceModules hP
        { V := AlgSpace.ofScheme.obj U₀, v := t, isEtale := htEt })
  exact Stacks.SheafOfModules.isIso_of_isIso_overFunctor_map
    (coversTop_of_etale_surjective_schemeChart hP U₀ t htEt htSurj) j
    (fun _ => hoveriso)

end HodgeAtoms
