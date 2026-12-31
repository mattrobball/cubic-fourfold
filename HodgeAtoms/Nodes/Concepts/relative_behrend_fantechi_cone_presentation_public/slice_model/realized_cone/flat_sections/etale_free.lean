module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.realized_cone.flat_sections.free_over_of_basis
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_global_sections_pointwise_frame
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf

/-!
# The étale module of a vector bundle is free on a chart with a frame

Sections of the small étale module of a finite locally free module `N` over an étale object are the
compatible families of sections of `N`, and its scalars are the global functions. Hence a frame of
`N` on an étale object makes the étale module free over that object.
-/

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

variable {Y : StackInGroupoids.{u}}

/-- Every section of the structure sheaf over an étale object is a unique global function. -/
theorem etaleFunctions_bijective (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :
    Function.Bijective fun r : globalFunctions W.V.obj =>
      (show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) from
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op W) r) := by
  haveI : IsIso (toSheafify (etaleTopology Y.toSchPseudofunctor)
      (structurePresheaf Y.toSchPseudofunctor)) :=
    isIso_toSheafify _ (Presheaf.isSheaf_of_isSheaf_comp _ _
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1}) (structurePresheaf_isSheaf Y))
  exact (ConcreteCategory.isIso_iff_bijective ((toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor)).app (op W))).1 inferInstance

/-- The section of the étale module given by `r` times a compatible family is `r` times the section
given by the family. -/
theorem etaleModule_section_smul (N : StackFiniteLocallyFreeModule Y)
    (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (r : globalFunctions W.V.obj)
    (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier W)) :
    (show ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        (stackFiniteLocallyFree_toEtale N)).val.obj (op W) from
      stackFiniteLocallyFree_toEtaleSection N (op W) (r • s)) =
    (show (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) from
        (toSheafify (etaleTopology Y.toSchPseudofunctor)
          (structurePresheaf Y.toSchPseudofunctor)).app (op W) r) •
      (show ((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        (stackFiniteLocallyFree_toEtale N)).val.obj (op W) from
          stackFiniteLocallyFree_toEtaleSection N (op W) s) := by
  have h : (structureSheafComparison Y).hom.hom.app (op W)
      ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op W) r) =
      (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat)).app (op W) r := by
    rw [structureSheafComparison_eq_gen]
    exact structureSheafComparison_gen_toSheafify Y.toSchPseudofunctor W r
  refine (stackFiniteLocallyFree_toEtaleSection_smul N (op W) r s).trans ?_
  exact congrArg (fun t => @HSMul.hSMul ((structureSheaf Y.toSchPseudofunctor).obj.obj (op W))
    ((stackFiniteLocallyFree_toEtale N).val.obj (op W)) _ _ t
      (stackFiniteLocallyFree_toEtaleSection N (op W) s)) h.symm

/-- If `n` compatible sections of `N` over an étale object `U` have, on every étale object over `U`,
unique linear combinations with global functions as coefficients which give all compatible sections,
then the étale module of `N` is free of rank `n` over `U`. -/
theorem etaleModule_over_iso_free_of_combinations (N : StackFiniteLocallyFreeModule Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {n : ℕ}
    (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U))
    (hs : ∀ (W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (a : W ⟶ U), Function.Bijective
      fun r : Fin n → globalFunctions W.V.obj =>
        ∑ k, r k • etaleGlobalSectionsRestrict N.carrier a (s k)) :
    Nonempty (((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        (stackFiniteLocallyFree_toEtale N)).over U ≅
      SheafOfModules.free (R := (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over U)
        (ULift.{u + 1} (Fin n))) := by
  let E := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
    (stackFiniteLocallyFree_toEtale N)
  let τ : ∀ W : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier W) →+ E.val.obj (op W) := fun W =>
    AddMonoidHom.mk' (fun t => stackFiniteLocallyFree_toEtaleSection N (op W) t)
      (stackFiniteLocallyFree_toEtaleSection_add N (op W))
  refine nonempty_over_iso_free_of_combinations E U (fun k => τ U (s k.down)) fun W a => ?_
  let ε : globalFunctions W.V.obj → (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj
      (op W) := fun r => (toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op W) r
  have hε : Function.Bijective ε := etaleFunctions_bijective W
  let P : (Fin n → globalFunctions W.V.obj) →
      (ULift.{u + 1} (Fin n) → (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj
        (op W)) := fun r k => ε (r k.down)
  have hP : Function.Bijective P := by
    refine ⟨fun r r' h => funext fun k => hε.1 (congrFun h (ULift.up k)), fun c => ?_⟩
    choose r hr using fun k => hε.2 (c (ULift.up k))
    exact ⟨r, funext fun k => hr k.down⟩
  refine (Function.Bijective.of_comp_iff _ hP).1 ?_
  have hcomp : (fun c : ULift.{u + 1} (Fin n) → (ringCatSheaf
        (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op W) =>
          ∑ k, c k • (show E.val.obj (op W) from E.val.map a.op (τ U (s k.down)))) ∘ P =
      τ W ∘ fun r : Fin n → globalFunctions W.V.obj =>
        ∑ k, r k • etaleGlobalSectionsRestrict N.carrier a (s k) := by
    funext r
    refine Eq.trans ?_ (map_sum (τ W) _ _).symm
    refine Fintype.sum_equiv Equiv.ulift _ _ fun k => ?_
    refine Eq.trans ?_ (etaleModule_section_smul N W (r k.down) _).symm
    exact congrArg (fun t : E.val.obj (op W) => ε (r k.down) • t)
      (stackFiniteLocallyFree_toEtaleSection_naturality N a.op (s k.down)).symm
  rw [hcomp]
  exact (stackFiniteLocallyFree_toEtaleSection_bijective N (op W)).comp (hs W a)

/-- If `n` compatible sections of `N` over an étale object `U` form a basis of `N` at every scheme
point of `U`, then the étale module of `N` is free of rank `n` over `U`. -/
theorem etaleModule_over_iso_free (N : StackFiniteLocallyFreeModule Y)
    (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {n : ℕ}
    (s : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U))
    (hs : ∀ (j : U.V.obj.Elements) (x : Y.toSchPseudofunctor.CoGrothendieck)
      (φ : x ⟶ etaleElemToCoGroth U j),
      ∃ b : Module.Basis (Fin n)
          ((ringCatSheaf (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
            (op x)) (N.carrier.val.obj (op x)),
        ∀ k, b k = (N.carrier.val.map φ.op).hom ((s k).1 j)) :
    Nonempty (((SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
        (stackFiniteLocallyFree_toEtale N)).over U ≅
      SheafOfModules.free (R := (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over U)
        (ULift.{u + 1} (Fin n))) :=
  etaleModule_over_iso_free_of_combinations N U s fun W a =>
    etaleGlobalSections_combination_bijective N W
      (fun k => etaleGlobalSectionsRestrict N.carrier a (s k))
      (fun j => hs ((NatTrans.mapElements a.φ.hom).obj j) _ (etaleSiteHomToCoGroth a j))

end HodgeAtoms.Stack
