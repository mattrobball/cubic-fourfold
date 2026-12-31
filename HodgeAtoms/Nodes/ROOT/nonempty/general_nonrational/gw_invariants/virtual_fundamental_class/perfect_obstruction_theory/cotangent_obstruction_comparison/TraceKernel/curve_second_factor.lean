module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] HasDerivedCategory.standard

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option quotPrecheck false
set_option linter.style.haveILetI false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)

@[blueprint "HodgeAtoms.Stack.traceKernel_curve_second_factor"]
theorem traceKernel_curve_second_factor {Y U P T X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hU : IsDeligneMumford U)
    (hP : IsDeligneMumford P) (hT : IsDeligneMumford T) (hX : IsDeligneMumford X)
    (F : StackInGroupoids.Hom U Y) (r : StackInGroupoids.Hom P U)
    (t : StackInGroupoids.Hom P T) (v : StackInGroupoids.Hom X P)
    (Ω : Modules Y) (J : Modules T) (J' : Modules X) (i : ℤ)
    (μ : dmModulePullbackObj hT hX (v.vcomp t) J ⟶ J') :
    let A := (DerivedCategory.singleFunctor (Modules U) 0).obj (dmModulePullbackObj hY hU F Ω)
    let D := (DerivedCategory.singleFunctor (Modules Y) 0).obj Ω
    let B := (DerivedCategory.singleFunctor (Modules T) i).obj J
    let S := DerivedCategory.singleFunctor (Modules X) i
    let L := dmStackDerivedPullback v hP hX
    let G := inducedEtaleRingedToposMorphism v hP hX
    let K := dmStackDerivedPullback (v.vcomp r) hU hX
    let a := Bicategory.associator (B := SchPseudofunctor.{0}) v r F
    let p := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism F hY hU) 0 Ω
    let d := (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hP F r).hom.app D ≫
        (dmStackDerivedPullback r hU hP).map p
    let j := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hP) i J
    let u := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism (v.vcomp t) hT hX) i J ≫ S.map μ
    let l := (etaleModuleCompIso t v hT hP hX).inv.app J ≫ μ
    ∀ (β : (dmStackDerivedPullback r hU hP).obj A ⟶ (dmStackDerivedPullback t hT hP).obj B)
      (z : K.obj A ⟶ S.obj J'),
    (dmDerivedPullbackCompIso r v hU hP hX).hom.app A ≫ L.map β ≫
      (dmDerivedPullbackCompIso t v hT hP hX).inv.app B ≫ u = z →
    (dmEtaleDerivedTwoMorphism hY hX a).hom.app D ≫
      (dmDerivedPullbackCompIso (r.vcomp F) v hY hP hX).hom.app D ≫ L.map d ≫
      L.map (β ≫ j) ≫ ringedToposSinglePullbackComparison G i (dmModulePullbackObj hT hP t J) ≫
      S.map l =
    (dmDerivedPullbackCompIso F (v.vcomp r) hY hU hX).hom.app D ≫ K.map p ≫ z := by
  intro A D B S L G K a p d j u l β z hz
  have ha := dmDerivedPullbackCompIso_assoc_app hY hU hP hX F r v D
  have hn := (dmDerivedPullbackCompIso r v hU hP hX).hom.naturality p
  simp only [Functor.comp_map] at hn
  have ht : L.map j ≫ ringedToposSinglePullbackComparison G i (dmModulePullbackObj hT hP t J) ≫
      S.map l = (dmDerivedPullbackCompIso t v hT hP hX).inv.app B ≫ u := by
    rw [← cancel_epi ((dmDerivedPullbackCompIso t v hT hP hX).hom.app B),
      Iso.hom_inv_id_app_assoc]
    have he := dmTraceKernel_singleCompAtDegree t v hT hP hX i J
    have hh := congrArg (fun y => y ≫ S.map l) he
    simp only [S, l, Category.assoc] at hh
    erw [← Functor.map_comp, Iso.hom_inv_id_app_assoc] at hh
    exact hh
  dsimp only [d, a, K]
  rw [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2 hY hU hP F r,
    L.map_comp, L.map_comp]
  simp only [Category.assoc]
  erw [ht, reassoc_of% ha,
    ← reassoc_of% hn, hz]
  rfl

end HodgeAtoms.Stack
