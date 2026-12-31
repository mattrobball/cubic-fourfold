module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleGlobalSectionsRestrict
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual.carrier_pairing

public section

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Compatible sections of the dual of a bundle over an étale object pair with compatible sections
of the bundle, with values the global functions. The pairing is bilinear and compatible with
restriction, and it is perfect where the bundle has a frame. -/
theorem exists_dual_etale_sections_pairing_eval {Y : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Y) :
    ∃ q : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U) →
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U) → globalFunctions U.V.obj,
      (∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
          (S : ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
          (T : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)) (j : U.V.obj.Elements),
        let y := etaleElemToCoGroth U j
        let s := S.1 j
        let t := T.1 j
        (q U S T).1 j = (𝟙_ y.base.Modules).unitHomEquivTop
        ((λ_ (𝟙_ y.base.Modules)).inv ≫ (((N.pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app (N.pullback y).obj).val.app (op ⊤)
          ((N.pullbackIso y).hom.app (op (Over.mk (𝟙 y))) t))) ⊗ₘ
        (((stackFiniteLocallyFree_dual N).pullback y).obj.unitHomEquivTop.symm
        (((Scheme.Modules.pullbackId y.base).hom.app ((stackFiniteLocallyFree_dual N).pullback y).obj).val.app (op ⊤)
          (((stackFiniteLocallyFree_dual N).pullbackIso y).hom.app (op (Over.mk (𝟙 y))) s)))) ≫ flfEval (N.pullback y))) ∧
      (∀ U s s' t, q U (s + s') t = q U s t + q U s' t) ∧
      (∀ U s t t', q U s (t + t') = q U s t + q U s t') ∧
      (∀ U (r : globalFunctions U.V.obj) s t, q U (r • s) t = r * q U s t) ∧
      (∀ U (r : globalFunctions U.V.obj) s t, q U s (r • t) = r * q U s t) ∧
      (∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) s t,
        q W (etaleGlobalSectionsRestrict _ f s) (etaleGlobalSectionsRestrict _ f t) =
          globalFunctionsMap f.φ.hom (q U s t)) ∧
      ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {n : ℕ}
        (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)),
        (∀ j : U.V.obj.Elements,
          (∃ (I : Type u) (_ : Finite I),
            Nonempty ((N.pullback (etaleElemToCoGroth U j)).obj ≅ SheafOfModules.free I)) ∧
          ∃ b : Module.Basis (Fin n)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
                (op (etaleElemToCoGroth U j)))
            (N.carrier.val.obj (op (etaleElemToCoGroth U j))), ∀ k, b k = (t k).1 j) →
        Function.Bijective (fun s => fun i => q U s (t i)) := by
  obtain ⟨p, he, pa, pa', ps, ps', pn, pb⟩ := exists_dual_carrier_pairing_eval N
  let q (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U))
      (t : ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)) :
      globalFunctions U.V.obj :=
    ⟨fun j => p (etaleElemToCoGroth U j) (s.1 j) (t.1 j), fun {j j'} g =>
      (pn (etaleElemHomToCoGroth U g) (s.1 j) (t.1 j)).symm.trans
        (congrArg₂ (p (etaleElemToCoGroth U j')) (s.2 g) (t.2 g))⟩
  refine ⟨q, fun U S T j => he _ (S.1 j) (T.1 j), fun U s s' t => ?_, fun U s t t' => ?_, fun U r s t => ?_, fun U r s t => ?_,
    fun {W U} f s t => ?_, fun U n t ht => ?_⟩
  · exact Subtype.ext (funext fun j => pa _ (s.1 j) (s'.1 j) (t.1 j))
  · exact Subtype.ext (funext fun j => pa' _ (s.1 j) (t.1 j) (t'.1 j))
  · exact Subtype.ext (funext fun j => ps _ (etaleGlobalEval U j r) (s.1 j) (t.1 j))
  · exact Subtype.ext (funext fun j => ps' _ (etaleGlobalEval U j r) (s.1 j) (t.1 j))
  · refine Subtype.ext (funext fun j => ?_)
    refine (pn (etaleSiteHomToCoGroth f j) (s.1 ((NatTrans.mapElements f.φ.hom).obj j))
      (t.1 ((NatTrans.mapElements f.φ.hom).obj j))).trans ?_
    refine Eq.trans ?_ (globalFunctionsMap_apply_val f.φ.hom (q U s t) j).symm
    change (Scheme.Γ.map (𝟙 j.1)).hom ((q U s t).1 ((NatTrans.mapElements f.φ.hom).obj j)) = _
    rw [CategoryTheory.Functor.map_id]
    rfl
  · have hj (j : U.V.obj.Elements) :
        Function.Bijective (fun s => fun i => p (etaleElemToCoGroth U j) s ((t i).1 j)) := by
      obtain ⟨⟨I, hI, ⟨e⟩⟩, b, hb⟩ := ht j
      have h1 := pb (etaleElemToCoGroth U j) I e (fun i => b i) (by
        convert b.equivFun.symm.bijective using 1
        funext c
        exact (b.equivFun_symm_apply c).symm)
      have h2 : (fun s => fun i => p (etaleElemToCoGroth U j) s (b i)) =
          fun s => fun i => p (etaleElemToCoGroth U j) s ((t i).1 j) :=
        funext fun s => funext fun i => congrArg (p (etaleElemToCoGroth U j) s) (hb i)
      exact h2 ▸ h1
    refine ⟨fun s s' h => ?_, fun c => ?_⟩
    · refine Subtype.ext (funext fun j => (hj j).1 (funext fun i => ?_))
      exact congrArg (fun z : Fin n → globalFunctions U.V.obj => (z i).1 j) h
    · choose s hs using fun j => (hj j).2 fun i => (c i).1 j
      refine ⟨⟨fun j => s j, fun {j j'} g => (hj j').1 (funext fun i => ?_)⟩,
        funext fun i => Subtype.ext (funext fun j => congrFun (hs j) i)⟩
      refine (congrArg (p (etaleElemToCoGroth U j') _) ((t i).2 g).symm).trans ?_
      refine (pn (etaleElemHomToCoGroth U g) (s j) ((t i).1 j)).trans ?_
      refine (congrArg _ (congrFun (hs j) i)).trans ?_
      exact ((c i).2 g).trans (congrFun (hs j') i).symm

theorem exists_dual_etale_sections_pairing {Y : StackInGroupoids.{u}}
    (N : StackFiniteLocallyFreeModule Y) :
    ∃ q : ∀ U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor (stackFiniteLocallyFree_dual N).carrier U) →
        ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U) → globalFunctions U.V.obj,
      (∀ U s s' t, q U (s + s') t = q U s t + q U s' t) ∧
      (∀ U s t t', q U s (t + t') = q U s t + q U s t') ∧
      (∀ U (r : globalFunctions U.V.obj) s t, q U (r • s) t = r * q U s t) ∧
      (∀ U (r : globalFunctions U.V.obj) s t, q U s (r • t) = r * q U s t) ∧
      (∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U) s t,
        q W (etaleGlobalSectionsRestrict _ f s) (etaleGlobalSectionsRestrict _ f t) =
          globalFunctionsMap f.φ.hom (q U s t)) ∧
      ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) {n : ℕ}
        (t : Fin n → ModuleCat.sectionsSubmodule (etaleSectionsFunctor N.carrier U)),
        (∀ j : U.V.obj.Elements,
          (∃ (I : Type u) (_ : Finite I),
            Nonempty ((N.pullback (etaleElemToCoGroth U j)).obj ≅ SheafOfModules.free I)) ∧
          ∃ b : Module.Basis (Fin n)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf Y.toSchPseudofunctor Y.isGroupoid)).obj.obj
                (op (etaleElemToCoGroth U j)))
            (N.carrier.val.obj (op (etaleElemToCoGroth U j))), ∀ k, b k = (t k).1 j) →
        Function.Bijective (fun s => fun i => q U s (t i)) := by
  obtain ⟨q,-,h⟩ := exists_dual_etale_sections_pairing_eval N
  exact ⟨q,h⟩

end HodgeAtoms.Stack
