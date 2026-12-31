module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.etale_to_carrier_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

/-!
# Maps of étale scheme charts and their tautological points

An étale scheme chart `A` of a stack has a tautological point, the map from the chart scheme to the
stack. A map of charts gives a map of tautological points. This file writes this map as the map of
points given by the morphism of étale objects, followed by a map of points of the second chart, and
deduces that evaluation of compatible sections at tautological points is natural.
-/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open Pseudofunctor.CoGrothendieck (ι map)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Y : StackInGroupoids.{u}}

/-- If `w` is `v` followed by `k` and `m'` is the restriction of `m` along `k`, then the restriction of
`m'` along `v` is the restriction of `m` along `w`. -/
theorem moduleValue_of_factor {C : Type*} [Category* C] {R : Cᵒᵖ ⥤ RingCat} (M : PresheafOfModules R)
    {a b c : C} {v : a ⟶ b} {k : b ⟶ c} {w : a ⟶ c} (hw : w = v ≫ k) {m : M.obj (op c)}
    {m' : M.obj (op b)} (h : m' = M.map k.op m) : M.map v.op m' = M.map w.op m := by
  subst hw h
  exact (congrArg (fun z => z m) (M.presheaf.map_comp k.op v.op)).symm

/-- The map of tautological points given by a map of charts `f : A ⟶ B` is the map of points given by
the morphism of étale objects followed by a map between two points of `B`. -/
theorem schemeChartMap_factor
    {A B : InducedCategory (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData Y.toSchPseudofunctor => A.object)} (f : A ⟶ B) :
    ∃ h : chartPt(B) ⟶ (NatTrans.mapElements f.hom.φ.hom).obj chartPt(A),
      (schemeChartToBigFlatPrefunctor Y.toSchPseudofunctor).map f =
        etaleSiteHomToCoGroth f.hom chartPt(A) ≫
          etaleElemHomToCoGroth B.object h := by
  let k : A.U ⟶ B.U :=
    AlgSpace.ofScheme.preimage (A.chart.inv ≫ f.hom.φ ≫ B.chart.hom)
  have hchart : A.chart.inv ≫ f.hom.φ = AlgSpace.ofScheme.map k ≫ B.chart.inv := by
    dsimp only [k]
    rw [Functor.map_preimage]
    simp
  have h0 : f.hom.φ.hom.app (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U)) =
      B.object.V.obj.map k.op (B.chart.inv.hom.app (op B.U) (𝟙 B.U)) := by
    calc
      _ = B.chart.inv.hom.app (op A.U) ((yoneda.obj B.U).map k.op (𝟙 B.U)) := by
        simpa [AlgSpace.ofScheme_map_hom] using
          congrArg (fun l : AlgSpace.ofScheme.obj A.U ⟶ B.object.V =>
            l.hom.app (op A.U) (𝟙 A.U)) hchart
      _ = _ := NatTrans.naturality_apply B.chart.inv.hom k.op (𝟙 B.U)
  refine ⟨⟨k.op, h0.symm⟩, ?_⟩
  exact (ι_map_comp_cgHom k (f.hom.α (op A.U)
    (A.chart.inv.hom.app (op A.U) (𝟙 A.U))).hom _).symm

/-- Compatible sections of a sheaf of modules over an étale scheme chart are the sections at the
tautological point of the chart, and every scheme point of the chart is a pullback of it. -/
theorem exists_evalAtChartPoint
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor) :
    ∃ E : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M A.object) ≃+
        M.val.obj (op (etaleElemToCoGroth A.object chartPt(A))),
      (∀ s, E s = s.1 chartPt(A)) ∧ ∀ j : A.object.V.obj.Elements, Nonempty (chartPt(A) ⟶ j) := by
  have h := schemeChartElement_eq A
  generalize Functor.elementsMk A.object.V.obj (op A.U) (A.chart.inv.hom.app (op A.U) (𝟙 A.U)) = e
    at h ⊢
  subst h
  exact ⟨evalAtSchemeChartAddEquiv M A, evalAtSchemeChartAddEquiv_apply M A,
    fun j => ⟨schemeChartInitialHom A j⟩⟩

/-- The value at the tautological point of `A` of the restriction of a compatible section along a map
of charts `A ⟶ B` is the restriction of its value at the tautological point of `B`. -/
theorem chartPoint_value_restrict
    (M : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)))
    {A B : InducedCategory (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData Y.toSchPseudofunctor => A.object)} (f : A ⟶ B)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M B.object)) :
    (etaleGlobalSectionsRestrict M f.hom s).1 chartPt(A) =
      M.val.map (X := op (etaleElemToCoGroth B.object chartPt(B)))
        (Y := op (etaleElemToCoGroth A.object chartPt(A)))
        (Quiver.Hom.op ((schemeChartToBigFlatPrefunctor Y.toSchPseudofunctor).map f))
          (s.1 chartPt(B)) := by
  obtain ⟨h, hf⟩ := schemeChartMap_factor f
  exact moduleValue_of_factor M.val hf (s.2 h).symm

end HodgeAtoms.Stack
