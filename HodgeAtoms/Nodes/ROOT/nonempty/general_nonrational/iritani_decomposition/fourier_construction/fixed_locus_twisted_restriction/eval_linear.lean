module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_affine
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison_gen.api
import HodgeAtoms.Nodes.def.stack_layer.represented_global_sections_evaluation.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

/-- The chart evaluation equivalence is additive and transports scalars
by the canonical map from the chart ring to the étale structure sheaf. -/
theorem bigJFixed_eval_linear {Y : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule Y)
    (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y)
    (ht : IsRepresentableWith (HoldsViaSome @Etale) t) :
    let V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor := ⟨AlgSpace.ofScheme.obj (Spec R),t,ht⟩
    let x := CategoryTheory.Functor.Elements.initialYonedaObj (Spec R)
    let w : Y.toSchPseudofunctor.CoGrothendieck := ⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩
    let L := (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj (M.carrier.val.obj (op w))
    let N := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    let φ : R → (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).obj.obj (op V) :=
      fun r => (toSheafify (etaleTopology Y.toSchPseudofunctor) (structurePresheaf Y.toSchPseudofunctor)).app
        (op V) ((representedGlobalSectionsEvaluation (Spec R)).symm ((Scheme.ΓSpecIso R).inv r))
    ∃ e : L ≃+ N.val.obj (op V), (∀ r s, e (r • s) = φ r • e s) ∧
      ∀ s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor M.carrier V),
        e (s.val x) = stackFiniteLocallyFree_toEtaleSection M (op V) s := by
  intro V x w L N φ
  obtain ⟨e,he⟩ := bigJFixed_eval_affine M (Spec R) t ht
  have surj := (bigJFixed_initial_sections (etaleSectionsFunctor M.carrier V)
    (CategoryTheory.Functor.Elements.isInitialYonedaObj (Spec R))).surjective
  have hadd (s t : L) : e (s + t : L) = e s + e t := by
    obtain ⟨a,rfl⟩ := surj s
    obtain ⟨b,rfl⟩ := surj t
    exact (he (a+b)).trans ((stackFiniteLocallyFree_toEtaleSection_add M (op V) a b).trans
      (congrArg₂ (· + ·) (he a).symm (he b).symm))
  refine ⟨⟨e,hadd⟩,?_,he⟩
  intro r s
  obtain ⟨a,rfl⟩ := surj s
  let b := (representedGlobalSectionsEvaluation (Spec R)).symm ((Scheme.ΓSpecIso R).inv r)
  have hb : etaleGlobalEval V x b = (Scheme.ΓSpecIso R).inv r := by
    exact (representedGlobalSectionsEvaluation_apply (Spec R) b).symm.trans
      ((representedGlobalSectionsEvaluation (Spec R)).apply_symm_apply _)
  have hs := stackFiniteLocallyFree_toEtaleSection_smul M (op V) b a
  have hc := structureSheafComparison_gen_toSheafify Y.toSchPseudofunctor V b
  rw [← structureSheafComparison_eq_gen Y] at hc
  let s₀ : L := a.val x
  let s₁ : M.carrier.val.obj (op w) := a.val x
  have h : (r • s₀ : L) = (b • a).val x := by
    have h₀ := congrArg (fun c => c • s₁) hb.symm
    exact h₀
  change e _ = _
  erw [h,he,hs]
  change _ = (structureSheafComparison Y).hom.hom.app (op V) (φ r) • e (a.val x)
  erw [he,hc]
end HodgeAtoms.Stack
