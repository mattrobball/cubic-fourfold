module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.canonicalSection_zero_iff
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_family_ideal

import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_divisor_arrow
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_divisor_ideal
import HodgeAtoms.Nodes.«def».qrr_flow.grr.cover_divisor_dual
import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_stack_comp_iso_of_point_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.chart_section_pullback.stack_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_arrow_tests
import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.RestrictedSection
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_derived_pushforward_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false

/-- A Cartier divisor whose restriction represents the marked section pulls back to its divisor line. -/
theorem qrrCover_divisorComparison {X : StackInGroupoids.{0}} (hX : IsDeligneMumford X)
    (D : StackEffectiveCartierDivisor X hX) {T : Scheme.{0}} {k : ℕ}
    (P : PointedPrestableFamily T k) (i : Fin k)
    (L : StackInGroupoids.Hom (schemeStack P.total) X)
    (h : ∀ (Z : Scheme.{0}) (z : Z ⟶ P.total),
      letI := StackEffectiveCartierDivisor.isInvertible_lineBundle hX D
      (locallyFreeSectionZeroSubstack hX
        (StackEffectiveCartierDivisor.lineBundle hX D) ⟨inferInstance, inferInstance⟩
        (StackEffectiveCartierDivisor.canonicalSection hX D)).objects.prop
          ⟨op Z⟩ ((L.app ⟨op Z⟩).toFunctor.obj ⟨⟨z⟩⟩) ↔
        z ≫ P.toBase ≫ P.marking i = z) :
    Nonempty ((dmModulePullback L hX (schemeStack_isDeligneMumford P.total)).obj
        (StackEffectiveCartierDivisor.lineBundle hX D) ≅
      (normalChartEtaleModule P.total).obj (InvertibleSheaf.dual
        (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier.toInvertibleSheaf).obj)
    := by
  obtain ⟨M, f, ⟨a⟩⟩ := qrrCover_divisorArrow hX D L
  let I := (P.isRelativeEffectiveCartier_ker_marking i).isEffectiveCartier
  suffices Nonempty (M.obj ≅ I.toInvertibleSheaf.obj) by
    exact qrrCover_divisorDual hX D L I.toInvertibleSheaf
      ((normalChartEtaleModule P.total).mapIso this.some.symm ≪≫
        (Arrow.leftFunc.mapIso a))
  apply qrrCover_divisorIdeal M f I
  intro Z z
  let d := schemeStack_isDeligneMumford
  let x : X.toSchPseudofunctor.CoGrothendieck :=
    ⟨Z, (L.app ⟨op Z⟩).toFunctor.obj ⟨⟨z⟩⟩⟩
  let q := projectiveBundlePoint x
  obtain ⟨α, -⟩ := schemeStackMap_comp_iso_of_point_iso L q z (𝟙 Z)
    ((Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId ⟨op Z⟩)).symm.app x.fiber)
  rw [schemeStackMap_id_eq] at α
  let β := α ≪≫ Pseudofunctor.StrongTrans.leftUnitor q
  let c := dmModulePullbackComp (schemeStackMap z) L (d Z) (d P.total) hX ≪≫
    etalePullbackTwoIso hX (d Z) β
  have hz := (forgettingCartier_arrow_tests c D.inclusion
    ((normalChartEtaleModule P.total).map f) ⟨a.symm⟩).2.2
  have he := (forgettingCartier_arrow_tests (normalChartEtaleModulePullbackComparison z) f
    ((Scheme.Modules.pullback z).map f) ⟨Iso.refl _⟩).2.2
  have hi := normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree Z
    (M := (Scheme.Modules.pullback z).obj M.obj)
    (N := (Scheme.Modules.pullback z).obj (SheafOfModules.unit P.total.ringCatSheaf))
    ⟨inferInstance, inferInstance⟩ ⟨inferInstance, inferInstance⟩
  have heq : (Scheme.Modules.pullback z).map f = 0 ↔
      (dmModulePullback q hX (d Z)).map D.inclusion = 0 := by
    rw [dmModulePullback_def (schemeStackMap z)] at hz
    have := SchemeEtaleZariski.nativeZariskiModuleLift_additive Z
    have := modulePullback_additive _ _ (SchemeEtaleZariski.etaleZariskiRingedToposMorphism Z)
    refine Iff.trans ?_ (he.symm.trans hz.symm)
    rw [← (normalChartEtaleModule Z).map_zero (X := (Scheme.Modules.pullback z).obj M.obj)
      (Y := (Scheme.Modules.pullback z).obj (SheafOfModules.unit P.total.ringCatSheaf))]
    exact hi.injective.eq_iff.symm
  rw [dmModulePullback_def] at heq
  refine heq.trans ((canonicalSection_zero_iff hX D Z x.fiber).symm.trans ((h Z z).trans ?_))
  rw [Stacks.Chow.ker_le_ker_iff_exists_comp_eq]
  constructor
  · exact fun hzz => ⟨z ≫ P.toBase, by rwa [Category.assoc]⟩
  · rintro ⟨v, rfl⟩
    simp only [Category.assoc, P.marking_comp_toBase_assoc]

end HodgeAtoms
