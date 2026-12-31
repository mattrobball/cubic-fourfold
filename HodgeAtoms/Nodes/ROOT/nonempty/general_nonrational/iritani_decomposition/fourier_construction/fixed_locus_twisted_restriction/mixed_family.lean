module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mixed_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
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
theorem bigJFixed_mixed_family {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y)
    (M K : StackFiniteLocallyFreeModule Y)
    (hM : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale M) 1)
    (hK : EtaleModuleHasRank (stackFiniteLocallyFree_toEtale K) 1)
    {I : Type*} (R : I → CommRingCat.{0})
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (Spec (R i))) Y)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i)) :
    let U := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y)
      (ht : IsRepresentableWith (HoldsViaSome @Etale) t) =>
      (⟨AlgSpace.ofScheme.obj (Spec R),t,ht⟩ : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
    let w := fun (R : CommRingCat.{0}) (t : StackInGroupoids.Hom (schemeStack (Spec R)) Y) =>
      (⟨Spec R,(t.app ⟨op (Spec R)⟩).toFunctor.obj ⟨⟨𝟙 _⟩⟩⟩ : Y.toSchPseudofunctor.CoGrothendieck)
    let L := fun (M : StackFiniteLocallyFreeModule Y) R t => (ModuleCat.restrictScalars (Scheme.ΓSpecIso R).inv.hom).obj
      (M.carrier.val.obj (op (w R t)))
    let N := fun (M : StackFiniteLocallyFreeModule Y) => (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale M)
    let O := structureSheafCommRing Y.toSchPseudofunctor
    let T := TauCeti.SheafOfModules.tensorProduct O (N M) (N K)
    let V := fun i => U (R i) (t i) (ht i)
    ∀ (a b : ∀ i, L M (R i) (t i)) (c d : ∀ i, L K (R i) (t i))
      (E : ∀ i, R i ≃ₗ[R i] (L M (R i) (t i) ⊗[R i] L K (R i) (t i))),
      (∀ i, E i 1 = a i ⊗ₜ[R i] d i + b i ⊗ₜ[R i] c i) →
      ∃ s : ∀ i, T.val.obj (op (V i)),
        (∀ i D (f : D ⟶ V i), Function.Bijective
          (fun r : (ringCatSheaf O).obj.obj (op D) => r • T.val.map f.op (s i))) ∧
        ∀ i j (A : CommRingCat.{0}) (f : Spec A ⟶ Spec (R i)) (g : Spec A ⟶ Spec (R j))
          (hu : IsRepresentableWith (HoldsViaSome @Etale) ((schemeStackMap f).vcomp (t i)))
          (α : @Iso _ (Pseudofunctor.StrongTrans.homCategory
            (F := (schemeStack (Spec A)).toSchPseudofunctor) (G := Y.toSchPseudofunctor))
            ((schemeStackMap f).vcomp (t i)) ((schemeStackMap g).vcomp (t j))) (r : A),
          let u := (schemeStackMap f).vcomp (t i)
          let D := U A u hu
          let k : D ⟶ V i := ⟨⟨yoneda.map f⟩,@Iso.refl _ Pseudofunctor.StrongTrans.homCategory u⟩
          let l : D ⟶ V j := ⟨⟨yoneda.map g⟩,α⟩
          let m := (CoGrothendieck.map (t i)).map (nodeChartArrow (𝟙 (Spec A) ≫ f))
          let n := (CoGrothendieck.ι Y.toSchPseudofunctor (Spec A)).map
            ((α.hom.as.app ⟨op (Spec A)⟩).toNatTrans.app ⟨⟨𝟙 _⟩⟩) ≫
            (CoGrothendieck.map (t j)).map (nodeChartArrow (𝟙 (Spec A) ≫ g))
          let res := fun (P : StackFiniteLocallyFreeModule Y) {h : I}
            (p : w A u ⟶ w (R h) (t h)) (z : L P (R h) (t h)) =>
            id (α := ↥(L P A u)) (P.carrier.val.map p.op z)
          res M n (a j) ⊗ₜ[A] res K n (d j) + res M n (b j) ⊗ₜ[A] res K n (c j) =
            r • (res M m (a i) ⊗ₜ[A] res K m (d i) + res M m (b i) ⊗ₜ[A] res K m (c i)) →
          T.val.restrictₛₗ l.op (s j) = chartRingSection Y D
            ((representedGlobalSectionsEvaluation (Spec A)).symm ((Scheme.ΓSpecIso A).inv r)) •
            T.val.restrictₛₗ k.op (s i) := by
  intro U w L N O T V a b c d E h
  obtain ⟨e,g,he,hg,H⟩ := bigJFixed_mixed_chart hY M K hM hK
  have H' := fun i => H (R i) (t i) (ht i) (a i) (b i) (c i) (d i) (E i) (h i)
  let s := fun i => (H' i).choose
  refine ⟨s,fun i => (H' i).choose_spec.1,?_⟩
  intro i j A f f' hu α r u D k l m n res hr
  have hi := (H' i).choose_spec.2 A u hu k
  have hj := (H' j).choose_spec.2 A u hu l
  let y := CategoryTheory.Functor.Elements.initialYonedaObj (Spec A)
  have hi' : (k.α y.1 y.2).hom = 𝟙 _ := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp k.iso ⟨y.1⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
    rfl
  have hj' : (l.α y.1 y.2).hom = (α.hom.as.app ⟨op (Spec A)⟩).toNatTrans.app ⟨⟨𝟙 _⟩⟩ := by
    change (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp l.iso ⟨y.1⟩)).hom.app _ = _
    rw [Cat.Hom.toNatIso_hom,Pseudofunctor.StrongTrans.isoApp_hom]
  dsimp only at hi hj
  erw [hi', CategoryTheory.Functor.map_id, Category.id_comp] at hi
  erw [hj'] at hj
  let φ := ((toSheafify (etaleTopology Y.toSchPseudofunctor)
    (structurePresheaf Y.toSchPseudofunctor)).app (op D)).hom.comp
    ((representedGlobalSectionsEvaluation (Spec A)).symm.toRingHom.comp (Scheme.ΓSpecIso A).inv.hom)
  have hh := bigJFixed_tensor_scalar O (N M) (N K) (op D) φ (e A u hu) (g A u hu)
    (he A u hu) (hg A u hu) (res M m (a i)) (res M m (b i)) (res M n (a j)) (res M n (b j))
    (res K m (c i)) (res K m (d i)) (res K n (c j)) (res K n (d j)) r hr
  rw [chartRingSection_eq]
  exact hj.trans (hh.trans (congrArg (fun z : T.val.obj (op D) => φ r • z) hi.symm))
end HodgeAtoms.Stack
