module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.cover_fppf
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.compat_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.exists_step
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists.unique_step
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.AlgebraicGeometry.Sites.Fpqc
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Sieves.Presieve
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Compatible local sections of a chart realization on a covering sieve admit a gluing. -/
@[blueprint "def.stack_layer.users.obstruction_theory.chart_realization_sheaf.glue_exists"]
theorem chartRealization_glueExists (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent) :
    let P := ((PresheafOfModules.toPresheaf
      ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
        forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙ forget AddCommGrpCat
    ∀ {A : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
      (S : Sieve A),
      S ∈ schemeObjectSite (ofAlgSpace X).toSchPseudofunctor A →
      ∀ x : Presieve.FamilyOfElements P S.arrows,
        x.Compatible → ∃ t, x.IsAmalgamation t := by
  have key : Presieve.IsSheaf (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
      (((PresheafOfModules.toPresheaf
        ((chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor) ⋙
          forget₂ CommRingCat RingCat)).obj (chartRealization X Z g N hN)) ⋙
        forget AddCommGrpCat) := by
    rw [schemeObjectSite, Precoverage.isSheaf_toGrothendieck_iff]
    intro A' B' k R hR y hy
    -- abbreviations
    let Ps := (ofAlgSpace X).toSchPseudofunctor
    let gT : Ps.StrongTrans (schemeStack Z).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom g.hom
    let chartIso : ∀ C : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object),
      (SchemeChartEtaleObjectData.object C).V.obj ≅ yoneda.obj C.U :=
      fun C => (ObjectProperty.ι _).mapIso (SchemeChartEtaleObjectData.chart C)
    have hMapYoneda : ∀ (C D : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object)) (κ : C ⟶ D),
        yoneda.map (AlgSpace.ofScheme.preimage
            (C.chart.inv ≫ κ.hom.φ ≫ D.chart.hom)) =
          (chartIso C).inv ≫ (EtaleSiteHom.φ κ.hom).hom ≫ (chartIso D).hom := by
      intro C D κ
      rw [← AlgSpace.ofScheme_map_hom, Functor.map_preimage]
      rfl
    let hMap : ∀ (C D : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object)) (κ : C ⟶ D), C.U ⟶ D.U :=
      fun C D κ => AlgSpace.ofScheme.preimage (C.chart.inv ≫ κ.hom.φ ≫ D.chart.hom)
    have hbase : ∀ (C D : InducedCategory (AlgebraicSpaceEtaleObject Ps)
        (fun A : SchemeChartEtaleObjectData Ps => A.object)) (κ : C ⟶ D),
        hMap C D κ ≫ schemeChartToBase D gT = schemeChartToBase C gT := by
      intro C D κ
      exact chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op D) (Opposite.op C)
        (Opposite.op κ) gT
    let cover := (Sieve.pullback k (Sieve.generate R)).arrows
    -- the arrows of the big site over Z attached to the sieve arrows
    let arr : ∀ p : cover.category, Over.mk (schemeChartToBase p.obj.left gT) ⟶
        Over.mk (schemeChartToBase B' gT) :=
      fun p => Over.homMk (AlgSpace.ofScheme.preimage
        (p.obj.left.chart.inv ≫ p.obj.hom.hom.φ ≫ B'.chart.hom))
        (chartRealizationRestrictionBaseCompatibility Ps Z (Opposite.op B') (Opposite.op p.obj.left)
          (Opposite.op p.obj.hom) gT)
    -- [S1] the induced chart maps of the sieve arrows form an fppf cover of B'.U
    have hcovU : Sieve.ofArrows
        (fun p : cover.category => p.obj.left.U)
        (fun p => hMap p.obj.left B' p.obj.hom) ∈ Scheme.fppfTopology B'.U :=
      chartRealization_cover_fppf X A' B' k R hR
    -- [S1b] hence a covering sieve in the induced topology on `Over Z`
    have hSZmem : Sieve.ofArrows
        (fun p : cover.category => Over.mk (schemeChartToBase p.obj.left gT)) arr ∈
        (Scheme.fppfTopology.over Z) (Over.mk (schemeChartToBase B' gT)) := by
      rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_apply, Sieve.functorPushforward_ofArrows]
      exact hcovU
    -- the family of sections on the Over Z side, transported from the chart fibres
    set x : (p : cover.category) → ((N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat).obj
      (Opposite.op (Over.mk (schemeChartToBase p.obj.left gT)))) :=
      fun p => cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op p.obj.left)) (y p.obj.hom p.property)
      with hxdef
    -- [S2] the family is compatible in the sense of `Arrows.Compatible`
    have hcompat : Presieve.Arrows.Compatible _ arr x :=
      chartRealization_compat_sections X Z g N hN k R (Precoverage.mem_comap_iff.mp hR) y hy
    -- the engine: fppf descent for sections of the quasi-coherent pullback on the big site
    have hBig : Presieve.IsSheaf (Scheme.fppfTopology.over Z)
        (N.bigPresheaf.presheaf ⋙ forget AddCommGrpCat) :=
      Presieve.isSheaf_of_le _
        (GrothendieckTopology.over_mono Scheme.fppfTopology_le_fpqcTopology Z)
        (Scheme.Modules.isSheaf_bigPresheaf_comp_forget_fpqcTopology N)
    obtain ⟨tt, htt, httu⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
      ((Presieve.isSheafFor_iff_generate _).mpr (hBig _ hSZmem)) x hcompat
    -- the transported amalgamation
    refine ⟨cast (chartRealizationFibreCarrier X Z g N hN (Opposite.op B')).symm tt, ?_, ?_⟩
    · intro D' κ' hκ'
      exact chartRealization_exists_step X Z g N hN k R y tt htt D' κ' hκ'
    · intro t' ht'
      exact chartRealization_unique_step X Z g N hN k R y t' ht' tt httu

  exact fun {A} S hS x hx => (key S hS x hx).exists

end HodgeAtoms.Stack
