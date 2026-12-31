module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat_prefunctor
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.chart_points
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.etale_free
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_to_etale_map.api

/-!
# Sections of the étale module of a vector bundle on a scheme chart

Let `N` be a finite locally free module on a stack. Its sections at the tautological point of an
étale scheme chart are the sections of its small étale module over the chart, compatibly with
restriction along maps of charts, with maps of modules and with scalars.
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option quotPrecheck false in
local notation "chartPt(" A ")" =>
  Functor.elementsMk (A).object.V.obj (op (A).U) ((A).chart.inv.hom.app (op (A).U) (𝟙 (A).U))

variable {Y : StackInGroupoids.{u}}

/-- The map from sections of `N` at the tautological point of a chart to sections of its étale
module over the chart. -/
theorem exists_etaleModule_pointSections :
    ∃ γ : ∀ (N : StackFiniteLocallyFreeModule Y)
        (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor),
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
            (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object) ≃+
          N.carrier.val.obj (op (etaleElemToCoGroth A.object chartPt(A))),
      (∀ (N : StackFiniteLocallyFreeModule Y) (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
        (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object)),
        γ N A (stackFiniteLocallyFree_toEtaleSection N (op A.object) s) =
          s.1 chartPt(A)) ∧
      (∀ (N : StackFiniteLocallyFreeModule Y)
        {A B : InducedCategory (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
          (fun A : SchemeChartEtaleObjectData Y.toSchPseudofunctor => A.object)} (f : A ⟶ B)
        (m : ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
            (stackFiniteLocallyFree_toEtale N)).val.obj (op B.object)),
        γ N A (((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
            (stackFiniteLocallyFree_toEtale N)).val.map f.hom.op m) =
          N.carrier.val.map (X := op (etaleElemToCoGroth B.object chartPt(B)))
            (Y := op (etaleElemToCoGroth A.object chartPt(A)))
            (Quiver.Hom.op ((schemeChartToBigFlatPrefunctor Y.toSchPseudofunctor).map f))
              (γ N B m)) ∧
      (∀ {N N' : StackFiniteLocallyFreeModule Y} (δ : N.carrier ⟶ N'.carrier)
        (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
        (m : ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
            (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        γ N' A (((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).map
            (stackFiniteLocallyFree_toEtaleMap δ)).val.app (op A.object) m) =
          δ.val.app (op (etaleElemToCoGroth A.object chartPt(A))) (γ N A m)) ∧
      ∀ (N : StackFiniteLocallyFreeModule Y) (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor)
        (r : globalFunctions A.object.V.obj)
        (m : ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
            (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object)),
        γ N A ((show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj
            (op A.object) from (toSheafify (etaleTopology Y.toSchPseudofunctor)
              (structurePresheaf Y.toSchPseudofunctor)).app (op A.object) r) • m) =
          (show (ringCatSheaf (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
              Y.isGroupoid)).obj.obj (op (etaleElemToCoGroth A.object chartPt(A))) from
            r.1 chartPt(A)) • γ N A m := by
  let τ : ∀ (N : StackFiniteLocallyFreeModule Y)
      (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor),
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier A.object) ≃+
        ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
          (stackFiniteLocallyFree_toEtale N)).val.obj (op A.object) := fun N A =>
    AddEquiv.ofBijective (AddMonoidHom.mk'
      (fun s => stackFiniteLocallyFree_toEtaleSection N (op A.object) s)
      (stackFiniteLocallyFree_toEtaleSection_add N (op A.object)))
      (stackFiniteLocallyFree_toEtaleSection_bijective N (op A.object))
  choose E hE hj using fun (N : StackFiniteLocallyFreeModule Y)
    (A : SchemeChartEtaleObjectData Y.toSchPseudofunctor) => exists_evalAtChartPoint N.carrier A
  have hγ : ∀ N A s, ((τ N A).symm.trans (E N A)) (τ N A s) = s.1 chartPt(A) := fun N A s =>
    (congrArg (E N A) ((τ N A).symm_apply_apply s)).trans (hE N A s)
  refine ⟨fun N A => (τ N A).symm.trans (E N A), hγ, ?_, ?_, ?_⟩
  · intro N A B f m
    obtain ⟨s, rfl⟩ := (τ N B).surjective m
    refine (congrArg ((τ N A).symm.trans (E N A)) (stackFiniteLocallyFree_toEtaleSection_naturality N
      f.hom.op s).symm).trans ?_
    refine (hγ N A (etaleGlobalSectionsRestrict N.carrier f.hom s)).trans ?_
    refine (chartPoint_value_restrict N.carrier f s).trans ?_
    exact congrArg (N.carrier.val.map
      (X := op (etaleElemToCoGroth B.object chartPt(B)))
      (Y := op (etaleElemToCoGroth A.object chartPt(A)))
      (Quiver.Hom.op ((schemeChartToBigFlatPrefunctor Y.toSchPseudofunctor).map f)))
        (hγ N B s).symm
  · intro N N' δ A m
    obtain ⟨s, rfl⟩ := (τ N A).surjective m
    obtain ⟨s', hs0⟩ := (E N' A).surjective
      (δ.val.app (op (etaleElemToCoGroth A.object chartPt(A))) (s.1 chartPt(A)))
    have hs1 : s'.1 chartPt(A) =
        δ.val.app (op (etaleElemToCoGroth A.object chartPt(A))) (s.1 chartPt(A)) :=
      (hE N' A s').symm.trans hs0
    have hs' : ∀ j, δ.val.app (op (etaleElemToCoGroth A.object j)) (s.1 j) = s'.1 j := by
      intro j
      obtain ⟨h⟩ := hj N A j
      refine Eq.trans ?_ (s'.2 h)
      refine Eq.trans ?_ (congrArg (N'.carrier.val.map (etaleElemHomToCoGroth A.object h).op)
        hs1).symm
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply δ.val
        (etaleElemHomToCoGroth A.object h).op _)
      exact congrArg (δ.val.app (op (etaleElemToCoGroth A.object j))) (s.2 h).symm
    refine (congrArg ((τ N' A).symm.trans (E N' A))
      (stackFiniteLocallyFree_toEtaleMap_section δ (op A.object) s s' hs')).trans ?_
    refine (hγ N' A s').trans (hs1.trans ?_)
    exact congrArg (δ.val.app (op (etaleElemToCoGroth A.object chartPt(A)))) (hγ N A s).symm
  · intro N A r m
    obtain ⟨s, rfl⟩ := (τ N A).surjective m
    refine (congrArg ((τ N A).symm.trans (E N A))
      (etaleModule_section_smul N A.object r s).symm).trans ?_
    refine (hγ N A (r • s)).trans ?_
    exact congrArg (fun z : N.carrier.val.obj (op (etaleElemToCoGroth A.object chartPt(A))) =>
      (show (ringCatSheaf (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor
        Y.isGroupoid)).obj.obj (op (etaleElemToCoGroth A.object chartPt(A))) from
          r.1 chartPt(A)) • z) (hγ N A s).symm

end HodgeAtoms.Stack
