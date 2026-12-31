module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_frame
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.eval_chart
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
open scoped TensorProduct

/-- A mixed basis on a chart yields a generating tensor section.
All of its affine restrictions use the same evaluation equivalences. -/
theorem bigJFixed_mixed_chart {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (M K : StackFiniteLocallyFreeModule Y)
    (hM : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) 1)
    (hK : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale K) 1) :
    let U := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t) =>
      (⟨AlgSpace.ofScheme.obj (Spec R),t,ht⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    let w := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y) =>
      (⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩ : Y.toSchPseudofunctor.CoGrothendieck)
    let L := fun (M : StackFiniteLocallyFreeModule Y) R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M.carrier.val.obj (op (w R t)))
    let N := fun (M : StackFiniteLocallyFreeModule Y) => (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    let φ := fun R t ht =>
      ((toSheafify (etaleTopology Y.toSchPseudofunctor)
        (structurePresheaf Y.toSchPseudofunctor)).app (op (U R t ht))).hom.comp
          ((representedGlobalSectionsEvaluation (Spec R)).symm.toRingHom.comp
            (Scheme.ΓSpecIso R).inv.hom)
    let O := structureSheafCommRing Y.toSchPseudofunctor
    let T := TauCeti.SheafOfModules.tensorProduct O (N M) (N K)
    let P := fun (D : StackFiniteLocallyFreeModule Y) =>
      ∀ R t ht, L D R t ≃+ (N D).val.obj (op (U R t ht))
    ∃ (e : P M) (g : P K),
      (∀ R t ht r s, e R t ht (r • s) = φ R t ht r • e R t ht s) ∧
      (∀ R t ht r s, g R t ht (r • s) = φ R t ht r • g R t ht s) ∧
      ∀ R t ht (a b : L M R t) (c d : L K R t) (E : R ≃ₗ[R] (L M R t ⊗[R] L K R t)),
        E 1 = a ⊗ₜ[R] d + b ⊗ₜ[R] c →
        ∃ s : T.val.obj (op (U R t ht)),
          (∀ V (i : V ⟶ U R t ht), Function.Bijective
            (fun r : (ringCatSheaf O).obj.obj (op V) => r • T.val.map i.op s)) ∧
          ∀ A u hu (f : U A u hu ⟶ U R t ht),
            let y := CategoryTheory.Functor.Elements.initialYonedaObj (Spec A)
            let l := (CoGrothendieck.ι Y.toSchPseudofunctor (Spec A)).map (f.α y.1 y.2).hom ≫
              (CoGrothendieck.map t).map (nodeChartArrow (f.φ.hom.app y.1 y.2))
            T.val.map f.op s = tensorSectionValue O (N M) (N K) (op (U A u hu))
              (e A u hu (M.carrier.val.map l.op a)) (g A u hu (K.carrier.val.map l.op d)) +
              tensorSectionValue O (N M) (N K) (op (U A u hu))
              (e A u hu (M.carrier.val.map l.op b)) (g A u hu (K.carrier.val.map l.op c)) := by
  intro U w L N φ O T P
  obtain ⟨e,he,ne⟩ := bigJFixed_eval_chart M
  obtain ⟨g,hg,ng⟩ := bigJFixed_eval_chart K
  refine ⟨e,g,he,hg,?_⟩
  intro R t ht a b c d E h
  let s := tensorSectionValue O (N M) (N K) (op (U R t ht)) (e R t ht a) (g R t ht d) +
    tensorSectionValue O (N M) (N K) (op (U R t ht)) (e R t ht b) (g R t ht c)
  refine ⟨s,?_⟩
  have H : ∀ A u hu (f : U A u hu ⟶ U R t ht),
            let y := CategoryTheory.Functor.Elements.initialYonedaObj (Spec A)
            let l := (CoGrothendieck.ι Y.toSchPseudofunctor (Spec A)).map (f.α y.1 y.2).hom ≫
              (CoGrothendieck.map t).map (nodeChartArrow (f.φ.hom.app y.1 y.2))
            T.val.map f.op s = tensorSectionValue O (N M) (N K) (op (U A u hu))
              (e A u hu (M.carrier.val.map l.op a)) (g A u hu (K.carrier.val.map l.op d)) +
              tensorSectionValue O (N M) (N K) (op (U A u hu))
              (e A u hu (M.carrier.val.map l.op b)) (g A u hu (K.carrier.val.map l.op c)) := by
    intro A u hu f y l
    unfold s T
    rw [map_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · exact (tensorSectionValue_natural O (N M) (N K) f.op (e R t ht a) (g R t ht d)).trans
        (congrArg₂ (tensorSectionValue O (N M) (N K) (op (U A u hu)))
          (ne R t ht A u hu f a) (ng R t ht A u hu f d))
    · exact (tensorSectionValue_natural O (N M) (N K) f.op (e R t ht b) (g R t ht c)).trans
        (congrArg₂ (tensorSectionValue O (N M) (N K) (op (U A u hu)))
          (ne R t ht A u hu f b) (ng R t ht A u hu f c))
  refine ⟨?_,H⟩
  refine bigJFixed_frame_test hY _ _ hM hK (U R t ht) T s ?_
  intro A u hu V f hm hn
  obtain ⟨m,hm⟩ := hm
  obtain ⟨n,hn⟩ := hn
  have hf := H A u hu f
  dsimp only at hf
  rw [hf]
  let y := CategoryTheory.Functor.Elements.initialYonedaObj (Spec A)
  let l := (CoGrothendieck.ι Y.toSchPseudofunctor (Spec A)).map (f.α y.1 y.2).hom ≫
    (CoGrothendieck.map t).map (nodeChartArrow (f.φ.hom.app y.1 y.2))
  exact bigJFixed_mixed_frame O (N M) (N K) V (φ A u hu) (e A u hu) (g A u hu)
    (he A u hu) (hg A u hu) _ _ _ _
    (bigJFixed_chart_span M K (w A u).fiber (w R t).fiber l a b c d E h) m n hm hn
end HodgeAtoms.Stack
