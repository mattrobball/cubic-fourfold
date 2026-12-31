module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.general_etale_ideal.coefficient_map_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_generators
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_ring
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_conormal_class.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_nowhere_vanishing_section.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.section_models.chart_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.chart_top_pairs
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.square_ring_map_section_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.ring_lift_extension.chart_ring_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SubterminalSheaves
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_composite_section_pair_naturality.api
public noncomputable section
open HodgeAtoms.Nodes.«def».c.square_zero_thickening
set_option autoImplicit false

open scoped AlgebraicGeometry
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false
local notation "Ring(" U ")" => structureSheafCommRing (schemeStack U).toSchPseudofunctor

set_option quotPrecheck false
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false

attribute [local irreducible] Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction


open HodgeAtoms.SchemeEtaleZariski
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)


local notation "Charts" X => InducedCategory
  (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
  (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)

/-- Restriction along a square of charts takes a function on the lifted chart
to the same function in the étale realization on its top open. -/
theorem traceKernel_chart_top_ring_restriction {X X' : AlgSpace.{u}} (j : X ⟶ X')
    (A : Charts X) (B : Charts X') (c : A.object.V ⟶ B.object.V) :
    let k := AlgSpace.ofScheme.preimage (A.chart.inv ≫ c ≫ B.chart.hom)
    let hX := algebraicSpace_isDeligneMumford X
    let hX' := algebraicSpace_isDeligneMumford X'
    let i := algebraicSpaceStackMap j
    let J := inducedEtaleRingedToposMorphism i hX' hX
    let K := inducedEtaleRingedToposMorphism (schemeStackMap k) (SDM B.U) (SDM A.U)
    let H := inducedEtaleRingedToposMorphism A.toX hX (SDM A.U)
    let L := inducedEtaleRingedToposMorphism B.toX hX' (SDM B.U)
    ∀ (d : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A.U).toSchPseudofunctor) (G := (ofAlgSpace X').toSchPseudofunctor))
        (A.toX.vcomp i) ((schemeStackMap k).vcomp B.toX))
      (q : (sectionPairPresheaf i B.object hX' hX).obj (op A.object)), q.1 = c →
    let β := (J.squareBaseRingMap K L H (etaleRingedToposSquareIso hX hX' (SDM A.U) (SDM B.U)
      i B.toX A.toX (schemeStackMap k) d)).1
    let t := (sectionPairsToEtaleInverseImage hX (SDM A.U) A.toX A.object).hom.app
      (op (OpenAt A.U ⊤)) (chartTopSectionPair X A)
    let ρ := (Sheaf.moduleDirectImageRingMap (etaleZariskiRingedToposMorphism B.U)).hom.app
      (op (AsSmall.equiv.functor.obj (⊤ : B.U.Opens)))
    ∀ x : Γ(B.U,⊤),
    cotangentPulledBackRingSections H.geometric β t
      (cotangentPulledBackRingSections J.geometric (𝟙 _)
        ((sectionPairsToEtaleInverseImage hX' hX i B.object).hom.app (op A.object) q)
        ((toSheafify _ (structurePresheaf (ofAlgSpace X').toSchPseudofunctor)).app (op B.object)
          (globalFunctionsMap B.chart.hom.hom ((representedGlobalSectionsEvaluation B.U).symm x)))) =
      cotangentPulledBackRingSections K.geometric (𝟙 _) (exists_chartPullbackPoint k ⊤).choose
        (ρ.hom (ULift.up x)) := by
  intro k hX hX' i J K H L d q hq β t ρ x
  obtain ⟨p,hp⟩ := traceKernel_chart_top_pairs A B c
  let z := globalFunctionsMap B.chart.hom.hom ((representedGlobalSectionsEvaluation B.U).symm x)
  refine (squareBaseRingMap_sectionPairs hX hX' (SDM A.U) (SDM B.U) i A.toX
    (schemeStackMap k) B.toX d B.object A.object (OpenAt B.U ⊤) (OpenAt A.U ⊤)
    q (chartTopSectionPair X A) (chartTopSectionPair X' B) p ?_
    ((toSheafify _ (structurePresheaf (ofAlgSpace X').toSchPseudofunctor)).app (op B.object) z)).trans ?_
  · have pair_ext (s t : (sectionPairPresheaf ((schemeStackMap k).vcomp B.toX) B.object
        hX' (SDM A.U)).obj (op (OpenAt A.U ⊤))) (h : s.1 = t.1) : s = t := by
      obtain ⟨φ, e₁⟩ := s
      obtain ⟨ψ, e₂⟩ := t
      change φ = ψ at h
      subst ψ
      have hsub : ∀ (C : LocallyDiscrete Scheme.{u}ᵒᵖ)
          (M N : (ofAlgSpace X').toSchPseudofunctor.obj C), Subsingleton (M ⟶ N) :=
        fun _ M N => inferInstanceAs
          (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
      have he₁e₂ : e₁ = e₂ := by
        apply Iso.ext
        ext C x
        exact (hsub C _ _).elim _ _
      rw [he₁e₂]
    apply pair_ext
    simp only [etaleCompositeSectionPair_fst, hq, hp]
  · have he : (sectionPairsToEtaleInverseImage (SDM B.U) (SDM A.U) (schemeStackMap k)
        (OpenAt B.U ⊤)).hom.app (op (OpenAt A.U ⊤)) p = (exists_chartPullbackPoint k ⊤).choose := by
      let Z := OpenAt B.U ⊤
      have hy : IsSubterminal (yoneda.obj Z) := by
        intro T a b
        ext L y
        exact isSubterminal_chartOpen B.U ⊤ (a.app L y) (b.app L y)
      let := K.geometric.preservesFiniteLimits
      let J₁ := etaleTopology (schemeStack B.U).toSchPseudofunctor
      let J₂ := etaleTopology (schemeStack A.U).toSchPseudofunctor
      let T := presheafToSheaf J₁ (Type (u+1)) ⋙ K.geometric.L
      apply yonedaEquiv.symm.injective
      apply ((sheafificationAdjunction J₂ (Type (u+1))).homEquiv _ _).symm.injective
      exact (Stacks.CategoryTheory.IsSubterminal.map_of_preservesFiniteLimits T hy) _ _
    unfold ρ
    rw [he, Sheaf.moduleDirectImageRingMap_def]
    have ht := etaleZariskiStructureMapOnOpens B.U ⊤ x
    dsimp only at ht
    refine congrArg (cotangentPulledBackRingSections K.geometric (𝟙 _) (exists_chartPullbackPoint k ⊤).choose) ?_
    refine (pulledBackRingSections_structureMap B.toX hX' (SDM B.U) B.object (OpenAt B.U ⊤)
      (chartTopSectionPair X' B) z).trans (Eq.trans ?_ ht.symm)
    have htop : (B.U.restrictFunctorΓ.inv.app (op ⊤)) x = ((⊤ : B.U.Opens).ι).appTop x := by
      rw [Scheme.restrictFunctorΓ_inv_app]
      simp only [Scheme.Hom.appTop]
      exact congrArg (fun f => B.U.presheaf.map f x) (Subsingleton.elim _ _)
    have hz : globalFunctionsMap (chartTopSectionPair X' B).1.hom z =
        (representedGlobalSectionsEvaluation (⊤ : B.U.Opens).toScheme).symm
          (B.U.restrictFunctorΓ.inv.app (op ⊤) x) := by
      rw [htop, chartTopSectionPair_fst]
      refine (globalFunctionsMap_comp_apply (AlgSpace.ofScheme.map (B.U.restrictFunctor.obj ⊤).hom).hom
        B.chart.inv.hom z).symm.trans ?_
      unfold z
      erw [globalFunctionsMap_comp_apply B.chart.inv.hom B.chart.hom.hom, show B.chart.inv.hom ≫ B.chart.hom.hom = 𝟙 _ from
        congrArg (fun f => f.hom) B.chart.inv_hom_id, globalFunctionsMap_id_apply]
      exact representedGlobalSectionsEvaluation_transport B.U (⊤ : B.U.Opens).toScheme (⊤ : B.U.Opens).ι x
    rw [hz]

end HodgeAtoms.Stack
