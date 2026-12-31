module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.projective_bundle_lifted_comparison_public.projectiveBundleLiftedComparison
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePresheaf
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.etaleSiteHomToCoGroth
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_smul
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.etale_test_pullback_initial_sections_restrict

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

open CategoryTheory.Limits

set_option cleanup.letToHave false in
/-- Ordinary étale pullback at an initial scheme point computes chart sections.
Restriction is evaluation of the adjoint étale base change at a section pair. -/
@[blueprint "etale_test_pullback_initial_sections"]
theorem etaleTestPullback_initialSections
    {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (L : SheafOfModules.{u+1} (structureSheaf Y.toSchPseudofunctor)) :
    let K := fun T : Scheme.{u} =>
      let chart := ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk (𝟙 T))).object
      (zariskiRestrictionSiteFunctor (schemeStack T).toSchPseudofunctor T
        chart.v chart.isEtale).obj ⊤
    let M := fun y : Y.toSchPseudofunctor.CoGrothendieck =>
      projectiveBundleTestEtalePullback hY L (projectiveBundlePoint y)
    let R₀ := structurePresheaf Y.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat.{u+1}
    let α : R₀ ⟶ (structureSheaf Y.toSchPseudofunctor).obj :=
      toSheafify (etaleTopology Y.toSchPseudofunctor) R₀
    ∃ e : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (j : U.V.obj.Elements), IsInitial j →
        (L.val.obj (op U) ≃+ (M (etaleElemToCoGroth U j)).val.obj (op (K (etaleElemToCoGroth U j).base))),
      (∀ U j i (ρ : R₀.obj (op U)) (s : L.val.obj (op U)),
        let T := (etaleElemToCoGroth U j).base
        let X := (schemeStack T).toSchPseudofunctor
        let σ : (ringCatSheaf (structureSheafCommRing X)).obj.obj (op (K T)) :=
          (toSheafify (etaleTopology X) (structurePresheaf X)).app (op (K T))
            ((representedGlobalSectionsEvaluation (⊤ : T.Opens).toScheme).symm
              (T.restrictFunctorΓ.inv.app (op ⊤) (etaleGlobalEval U j ρ)))
        e U j i ((α.app (op U)).hom ρ • s) = σ • e U j i s) ∧
      (∀ {W U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor} (f : W ⟶ U)
        (k : W.V.obj.Elements) (l : IsInitial k) (j : U.V.obj.Elements) (i : IsInitial j)
        (s : L.val.obj (op U)),
        let a := etaleSiteHomToCoGroth f k ≫
          etaleElemHomToCoGroth U (i.to ((NatTrans.mapElements f.φ.hom).obj k))
        let S := (etaleElemToCoGroth W k).base
        let T := (etaleElemToCoGroth U j).base
        let hS := schemeStack_isDeligneMumford S
        let hT := schemeStack_isDeligneMumford T
        let P := sectionPairFunctor (schemeStackMap a.base) hT hS
        let g := inducedEtaleRingedToposMorphism (schemeStackMap a.base) hT hS
        let d := (Sheaf.modulePullbackDirectImageAdjunction _ _ g).homEquiv
          (M (etaleElemToCoGroth U j)) (M (etaleElemToCoGroth W k))
          (projectiveBundleEtaleBaseChange hY L a).inv
        let w : P.obj (K T) ⟶
            (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj
              (M (etaleElemToCoGroth W k)) :=
          d.val.app (op (K T)) (e U j i s)
        ∀ t : (P.obj (K T)).obj.obj (op (K S)),
          e W k l (L.val.map f.op s) = w.hom.app (op (K S)) t) := by
  intro K M R₀ α
  choose C hC using fun (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (j : U.V.obj.Elements) (i : IsInitial j) =>
    etalePostcompPullbackIso_exists_evalForm hY
      (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
      (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i)
      (etalePostcomp_isContinuous hY (schemeStack_isDeligneMumford (etaleElemToCoGroth U j).base)
        (projectiveBundlePoint (etaleElemToCoGroth U j)) (initialPoint_etale U j i))
  let e₀ : ∀ (U : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (j : U.V.obj.Elements),
      IsInitial j → (L.val.obj (op U) ≃+
        (M (etaleElemToCoGroth U j)).val.obj (op (K (etaleElemToCoGroth U j).base))) :=
    fun U j i => initialSectionsEquivOf hY L U j i (C U j i)
  refine ⟨e₀,
    fun U j i ρ s => initialSectionsEquivOf_smul hY L U j i (C U j i) ρ s, ?_⟩
  intro W U f k l j i s a S T hS hT P g d w t
  exact initialSectionsEquivOf_restrict hY L f k l j i (C U j i) (C W k l) (hC U j i) (hC W k l) s
    (etaleElemToCoGroth U j).base rfl (etaleElemToCoGroth W k).base rfl hT hS a.base HEq.rfl
    P rfl g rfl
    (M (etaleElemToCoGroth U j)) HEq.rfl (M (etaleElemToCoGroth W k)) HEq.rfl
    (K T) HEq.rfl (K S) HEq.rfl
    (e₀ U j i s) HEq.rfl _ HEq.rfl
    (projectiveBundleEtaleBaseChange hY L a).inv HEq.rfl d rfl w HEq.rfl t

end HodgeAtoms.Stack
