module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_chart_arrow.api
import HodgeAtoms.Nodes.def.stack_layer.scheme_stack.api
import TauCeti.CategoryTheory.Sites.Descent.Discrete

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] CategoryTheory.uliftCategory
set_option backward.isDefEq.respectTransparency false
open TauCeti.SheafOfModules (ringCatSheaf)

open CategoryTheory.Pseudofunctor (CoGrothendieck)

/-- Evaluation on the identity point of an affine étale test is
semilinear and natural for all arrows between such tests. -/
theorem bigJFixed_eval_chart {Y : StackInGroupoids.{0}} (M : StackFiniteLocallyFreeModule Y) :
    let U := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t) =>
      (⟨AlgSpace.ofScheme.obj (Spec R),t,ht⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    let w := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y) =>
      (⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩ : Y.toSchPseudofunctor.CoGrothendieck)
    let L := fun R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M.carrier.val.obj (op (w R t)))
    let N := (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    let φ := fun R t ht =>
      ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op (U R t ht))).hom.comp
          ((representedGlobalSectionsEvaluation (Spec R)).symm.toRingHom.comp
            (Scheme.ΓSpecIso R).inv.hom)
    ∃ e : ∀ R t ht, L R t ≃+ N.val.obj (op (U R t ht)),
      (∀ R t ht r s, e R t ht (r • s) = φ R t ht r • e R t ht s) ∧
      ∀ R t ht A u hu (f : U A u hu ⟶ U R t ht) (s : L R t),
        let y := CategoryTheory.Functor.Elements.initialYonedaObj (Spec A)
        let b := (CoGrothendieck.ι Y.toSchPseudofunctor (Spec A)).map (f.α y.1 y.2).hom ≫
          (CoGrothendieck.map t).map (nodeChartArrow (f.φ.hom.app y.1 y.2))
        N.val.map f.op (e R t ht s) = e A u hu (M.carrier.val.map b.op s) := by
  intro U w L N φ
  choose e h using bigJFixed_eval_linear M
  refine ⟨e,fun R t ht => (h R t ht).1,?_⟩
  intro R t ht A u hu f s y b
  have he := bigJFixed_eval_restrict M f _ (CategoryTheory.Functor.Elements.isInitialYonedaObj (Spec R))
    y (e R t ht) (e A u hu) (h R t ht).2 (h A u hu).2 s
  dsimp only at he
  rw [bigJFixed_eval_arrow t ht (U A u hu) f y] at he
  exact he
end HodgeAtoms.Stack
