module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.conormalSquareCommutesDegreeZero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartDifferentialFixed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.cone_translation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_model

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.chartEquiv

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.push.reduce
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_chart_transitions

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ambient_map_difference_homotopy.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.conormal_square_commutes
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_differential_choose_law

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.coefficient.api

import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_cotangent_etale_equiv
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_chart_absolute_derivation_m_iso.flat_comparison_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
public section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open CotangentLocal
attribute [local irreducible] Sheaf.modulePullback SheafOfModules.pullback structureSheafCommRing inducedEtaleRingedToposMorphism presheafToSheaf SchemeEtaleZariski.etaleZariskiRingedToposMorphism
set_option cleanup.letToHave false in
/-- An étale change of both schemes in an embedding chart identifies the
ambient cotangent terms compatibly with the conormal square. -/
theorem coneSpecialization_tangentIso {X S : StackInGroupoids.{0}} {p : StackInGroupoids.Hom X S}
    (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    (u v : RelativeConeEmbeddingChart p)
    (h : v.U ⟶ u.U) (b : v.P ⟶ u.P) [Etale h] [Etale b]
    (overS : (show (schemeStack v.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor from (schemeStackMap b).vcomp u.toTarget) ≅ v.toTarget)
    (eq : v.i ≫ b = h ≫ u.i)
    {H : u.U.Modules} {K : v.U.Modules}
    (d : (@Scheme.Hom.conormal _ _ u.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ u.isClosedImmersion)).obj ⟶ H)
    (d' : (@Scheme.Hom.conormal _ _ v.i
      (@IsImmersion.instOfIsClosedImmersion _ _ _ v.isClosedImmersion)).obj ⟶ K)
    (hdu : IsChartCotangentDifferential hS a u H d)
    (hdv : IsChartCotangentDifferential hS a v K d') :
    letI := u.isClosedImmersion
    letI := v.isClosedImmersion
    ∃ e : (Scheme.Modules.pullback h).obj H ≅ K,
      conormalSquareMap eq ≫ d' = (Scheme.Modules.pullback h).map d ≫ e.hom := by
  let := u.isClosedImmersion
  let := v.isClosedImmersion
  let hh : Etale h := inferInstance
  let hb : Smooth b := inferInstance
  let hP (c : RelativeConeEmbeddingChart p) := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj c.P)
  let RP (c : RelativeConeEmbeddingChart p) :=
    ringCatSheaf (structureSheafCommRing (schemeStack c.P).toSchPseudofunctor)
  let locP (c : RelativeConeEmbeddingChart p) : HasDerivedCategory.{1} (SheafOfModules.{1} (RP c)) :=
    letI := derivedSheafLocallySmall (RP c)
    MorphismProperty.hasLocalizationOfLocallySmall
      (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
      (@DerivedCategory.Q _ _ _ (HasDerivedCategory.standard (SheafOfModules.{1} (RP c))))
  let om (c : RelativeConeEmbeddingChart p) := @smoothSchemeCotangentDegreeZero S hS c.P c.toTarget
    (hP c) c.smooth (hS.diagonal c.P c.toTarget) a (locP c)
  refine (chartDifferential_fixed hS a u H d hdu).elim fun x hxe => ?_
  have hx := hxe.1
  have ex := hxe.2
  refine (chartDifferential_fixed hS a v K d' hdv).elim fun y hye => ?_
  have hy := hye.1
  have ey := hye.2

  let eu := (Sigma.mk.inj ex).1
  let ev := (Sigma.mk.inj ey).1
  have transport : ∀ {C : Type 1} [Category.{0} C] {A B D : C} (f : A ⟶ B) (g : A ⟶ D)
      (e : B = D), (⟨B,f⟩ : Σ X : C, A ⟶ X) = ⟨D,g⟩ → f ≫ eqToHom e = g := by
    rintro C _ A B _ f g rfl h
    obtain ⟨_, h'⟩ := Sigma.mk.inj h
    rw [eq_of_heq h', eqToHom_refl, Category.comp_id]
  have e₁ := transport d x eu ex
  have e₂ := transport d' y ev ey
  let muComp := @RelativeDmCotangentDescent (schemeStack u.P) S (schemeStack v.P) S (hP u) (hP v) hS hS
    u.toTarget v.toTarget (schemeStackMap b) (𝟙 S.toSchPseudofunctor)
    (overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.toTarget).symm)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := u.toTarget) (hP u) hS a)
    (RelativeDmCotangentPresentation.ofSmoothAtlas (f := v.toTarget) (hP v) hS a) (locP u) (locP v)

  let A (c : RelativeConeEmbeddingChart p) := RelativeDmCotangentPresentation.ofSmoothAtlas
    (X := schemeStack c.P) (S := S) (f := c.toTarget) (hP c) hS a
  let L (c : RelativeConeEmbeddingChart p) := @RelativeDmCotangentPresentation.cotangentObject
    (schemeStack c.P) S c.toTarget (hP c) hS (A c) (locP c)
  have qc (c : RelativeConeEmbeddingChart p) :=
    @relativeDmCotangent_cohomology_isQuasicoherent (schemeStack c.P) S c.toTarget (A c) (hP c) hS (locP c) 0
  have hm : IsIso muComp.val :=
    @isIso_relativeDmCotangentDescent_etale_equiv (schemeStack u.P) S (schemeStack v.P) S
      u.toTarget v.toTarget (hP u) (hP v) hS hS (schemeStackMap b) (𝟙 S.toSchPseudofunctor)
      (overS ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) v.toTarget).symm)
      (schemeStackMap_representableEtale b) (StackInGroupoids.Hom.isFiberwiseEquiv_id S) (A u) (A v)
  obtain ⟨z,hz₀,hz⟩ := @FlatSchemeDegreeZeroMapCondition.chosen u.P v.P b inferInstance
    (locP u) (locP v) (L u) (L v) (om u).choose (om v).choose
    (om u).choose_spec.2.some (om v).choose_spec.2.some muComp.val
  have hzI : IsIso z := by
    rw [hz₀]
    exact @flatSchemeDegreeZeroComparisonIsIso u.P v.P b inferInstance
      (locP u) (locP v) (L u) (L v) (om u).choose (om v).choose
      (om u).choose_spec.2.some (om v).choose_spec.2.some (qc u) (qc v) muComp.val hm
  with_reducible_and_instances
    have key := @SmoothAmbientConeGeometry.conormalSquareCommutes_of_degreeZero S hS u.P v.P u.U v.U
      u.toTarget v.toTarget u.smooth v.smooth u.i v.i h b u.isClosedImmersion v.isClosedImmersion hh hb
      overS eq a (locP u) (locP v)
      (om u).choose (om v).choose (om u).choose_spec.1 (om v).choose_spec.1
      (om u).choose_spec.2.some (om v).choose_spec.2.some x y hx hy muComp.val (Eq.refl muComp.val) z hz


  let m := pullbackAmbientDifferential u.i v.i h b eq (om u).choose (om v).choose z
  have hmI : IsIso m := by
    dsimp only [m]
    rw [pullbackAmbientDifferential_eq]
    infer_instance
  refine ⟨(Scheme.Modules.pullback h).mapIso (eqToIso eu) ≪≫ asIso m ≪≫ eqToIso ev.symm, ?_⟩
  change _ = _ ≫ (Scheme.Modules.pullback h).map (eqToHom eu) ≫ m ≫ eqToHom ev.symm
  erw [← Category.assoc, ← (Scheme.Modules.pullback h).map_comp d (eqToHom eu), e₁, ← Category.assoc, ← key]
  erw [Category.assoc (conormalSquareMap eq) y (eqToHom ev.symm), ← e₂,
    Category.assoc d' (eqToHom ev) (eqToHom ev.symm), eqToHom_trans, eqToHom_refl, Category.comp_id]
end HodgeAtoms.Stack
