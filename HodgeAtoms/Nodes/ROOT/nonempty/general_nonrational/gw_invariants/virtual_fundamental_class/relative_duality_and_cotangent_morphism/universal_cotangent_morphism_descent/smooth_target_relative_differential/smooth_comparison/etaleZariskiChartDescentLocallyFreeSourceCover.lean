module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.RelativeDifferentialChart
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.api.etalePrecoverage_mem_iff
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_local_atlas_cover
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.scheme_chart_cover_dense

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

universe u v

namespace HodgeAtoms.Stack

variable {X Y : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X Y}

theorem relativeDifferentialChartSourceCoversTop
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y) :
    (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY) => c.source.object) := by
  classical
  let J := etaleTopology X.toSchPseudofunctor
  haveI : (inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor =>
      Q.object)).IsCoverDense J := schemeChart_coverDense _
  intro W
  obtain ⟨A, p, hp, S, hS, hsec⟩ := sectionPair_localAtlasCover f hY hX W
  let V : SchemeChartEtaleObjectData Y.toSchPseudofunctor :=
    ⟨⟨AlgSpace.ofScheme.obj A, p, hp⟩, A, Iso.refl _⟩
  refine J.transitive hS _ ?_
  intro W' b hb
  obtain ⟨t⟩ := hsec b hb
  have hchartCover : Sieve.coverByImage
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor => Q.object)) W' ∈ J W' :=
    Functor.is_cover_of_isCoverDense
      (inducedFunctor (fun Q : SchemeChartEtaleObjectData X.toSchPseudofunctor => Q.object))
      J W'
  rw [Sieve.pullback_ofObjects]
  refine J.superset_covering ?_ hchartCover
  intro Z g hg
  obtain ⟨⟨Q, lift, map, _hfac⟩⟩ := hg
  let c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY) :=
    { source := Q
      target := V
      square := (sectionPairPresheaf f V.object hY hX).map map.op t }
  rw [Sieve.mem_ofObjects_iff]
  exact ⟨c, ⟨lift⟩⟩

set_option profiler true in
theorem relativeDifferentialChartGeneratorsCoverTop
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (I : ∀ c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY), Type v)
    (Xc : ∀ c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY),
      I c → InducedCategory
        (AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
        (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor =>
          A.object))
    (hXc : ∀ c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY),
      (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor).CoversTop (Xc c)) :
    (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun ci : Σ c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY), I c =>
        (relativeChartSiteFunctor ci.1.source.object).obj (Xc ci.1 ci.2)) := by
  classical
  let J := etaleTopology X.toSchPseudofunctor
  have hsourceCover : J.CoversTop
      (fun c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY) =>
        c.source.object) := by
    exact relativeDifferentialChartSourceCoversTop (f := f) hX hY
  let Wfam :
      (Σ c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY), I c) →
        AlgebraicSpaceEtaleObject X.toSchPseudofunctor := fun ci =>
    (relativeChartSiteFunctor ci.1.source.object).obj (Xc ci.1 ci.2)
  have hcover : J.CoversTop Wfam := by
    intro W
    have hchart (c : RelativeDifferentialChart (f := f) (hX := hX) (hY := hY)) :
        Sieve.ofObjects Wfam c.source.object ∈ J c.source.object := by
      classical
      obtain ⟨U, aa, haa⟩ := c.source.object.V.property.exists_etaleAtlas
      let s0 : AlgSpace.ofScheme.obj U ⟶ c.source.object.V := ObjectProperty.homMk aa
      let B0obj : AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor :=
        { V := AlgSpace.ofScheme.obj U
          v := HodgeAtoms.Stack.ofPresheafHom s0.hom
          isEtale := (isEtaleSpaceHom_iff s0).1 (isEtaleSpaceHom_of_etaleAtlas s0 haa) }
      let B0 : InducedCategory
          (AlgebraicSpaceEtaleObject (ofAlgSpace c.source.object.V).toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor =>
            A.object) :=
        (⟨B0obj, U, Iso.refl _⟩ :
          SchemeChartEtaleObjectData (ofAlgSpace c.source.object.V).toSchPseudofunctor)
      let Fc := relativeChartSiteFunctor c.source.object
      let e : Fc.obj B0 ⟶ c.source.object := ⟨s0, Iso.refl _⟩
      have hecover : Sieve.ofArrows (fun _ : PUnit.{u + 1} => Fc.obj B0) (fun _ => e) ∈
          J c.source.object := by
        apply Precoverage.generate_mem_toGrothendieck
        rw [etalePrecoverage_mem_iff]
        refine ⟨?_, ?_⟩
        · intro Y' f hf
          obtain ⟨i⟩ := hf
          exact isEtaleSpaceHom_of_etaleAtlas s0 haa
        · intro x
          obtain ⟨y, hy⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj U)) (by
            refine ⟨⟨U, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
            simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 U))) aa haa x
          exact ⟨Fc.obj B0, e, Presieve.ofArrows.mk PUnit.unit, y, hy⟩
      have hFB0 : Sieve.ofObjects Wfam (Fc.obj B0) ∈ J (Fc.obj B0) := by
        haveI : Fc.IsContinuous (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor)
            J := relativeChartSiteFunctor_continuous c.source.object
        have hpush := (CoverPreserving.of_isContinuous Fc
          (schemeObjectSite (ofAlgSpace c.source.object.V).toSchPseudofunctor) J).cover_preserve
            (hXc c B0)
        refine J.superset_covering ?_ hpush
        intro Z g hg
        obtain ⟨Zc, β, α, hβ, rfl⟩ := hg
        obtain ⟨i, ⟨m⟩⟩ := (Sieve.mem_ofObjects_iff _ β).mp hβ
        exact ⟨⟨c, i⟩, ⟨α ≫ Fc.map m⟩⟩
      refine J.transitive hecover _ ?_
      intro Z g hg
      obtain ⟨⟨⟩, a', rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hg
      rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
      exact J.pullback_stable a' hFB0
    refine J.transitive (hsourceCover W) _ ?_
    intro Z g hg
    obtain ⟨c, lift⟩ := (Sieve.mem_ofObjects_iff _ g).mp hg
    rcases lift with ⟨lift⟩
    rw [Sieve.pullback_ofObjects, ← Sieve.pullback_ofObjects]
    exact J.pullback_stable lift (hchart c)
  exact hcover

end HodgeAtoms.Stack

