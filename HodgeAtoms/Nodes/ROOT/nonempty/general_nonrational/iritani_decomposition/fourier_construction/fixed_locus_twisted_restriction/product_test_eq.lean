module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_product_map
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.def.chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.def.chow.trivial_action_mixed_stage_projection
import HodgeAtoms.Nodes.def.stack_layer.strong_trans_to_of_presheaf
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)

/-- The two test evaluations agree after smooth change of ambient product.
The matching immersion is the Cartesian pullback of the diagonal. -/
theorem bigJFixed_product_test_eq (Y : SmoothProjectiveComplexVariety)
    {L R : Over S} (a : L ⟶ Y.over) (b : R ⟶ Y.over) {l m : ℕ}
    [SmoothOfRelativeDimension l a.left] [SmoothOfRelativeDimension m b.left]
    {P : StackOver S} :
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let T := Over.mk (pullback.fst L.hom R.hom ≫ L.hom)
    let B := Over.mk (pullback.fst Y.over.hom Y.over.hom ≫ Y.over.hom)
    ∀ (inc : W.left ⟶ T.left)
      (_ : inc ≫ pullback.fst L.hom R.hom = pullback.fst a.left b.left)
      (_ : inc ≫ pullback.snd L.hom R.hom = pullback.snd a.left b.left)
      (t : StackOver.Hom P (schemeOverStack T)) (g : StackOver.Hom P (schemeOverStack B))
      (_ : ∀ V z, ((t.left.app V).toFunctor.obj z).down.as ≫ pullback.fst L.hom R.hom ≫ a.left =
        ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.fst Y.over.hom Y.over.hom)
      (_ : ∀ V z, ((t.left.app V).toFunctor.obj z).down.as ≫ pullback.snd L.hom R.hom ≫ b.left =
        ((g.left.app V).toFunctor.obj z).down.as ≫ pullback.snd Y.over.hom Y.over.hom),
      ∃ (v : StackOver.Hom (schemeOverStack T) (schemeOverStack B))
        (w : StackOver.Hom (schemeOverStack W) (schemeOverStack Y.over)),
        IsFlatMorphismDMStacks v.left ∧ IsPureRelativeDimensionDMStacks v.left (l+m) ∧
        IsTwoCartesian w.left (schemeStackMap inc)
          (schemeStackMap (pullback.diagonal Y.over.hom)) v.left ∧
        t.left.vcomp v.left = g.left := by
  intro W T B inc hx hy t g h₁ h₂
  let f := pullback.map L.hom R.hom Y.over.hom Y.over.hom a.left b.left (𝟙 S)
    (by rw [Category.comp_id, Over.w]) (by rw [Category.comp_id, Over.w])
  have hf : SmoothOfRelativeDimension (l+m) f := bigJFixed_smooth_product_map a b
  have : Smooth a.left := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension (n := l) a.left).mp inferInstance).1
  have : Smooth b.left := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension (n := m) b.left).mp inferInstance).1
  have : Smooth f := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mp hf).1
  have hf' : PureRelativeDimension (l+m) f :=
    ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension f).mp hf).2
  let v : T ⟶ B := Over.homMk f (by
    change f ≫ pullback.fst _ _ ≫ _ = pullback.fst _ _ ≫ _
    rw [← Category.assoc]
    simp only [f, pullback.map, pullback.lift_fst, Category.assoc, Over.w])
  let w : W ⟶ Y.over := Over.homMk (pullback.fst a.left b.left ≫ a.left) (Category.assoc _ _ _)
  refine ⟨schemeOverStackMap v, schemeOverStackMap w, ?_⟩
  rw [schemeOverStackMap_left, schemeOverStackMap_left]
  refine ⟨schemeStackMap_isFlatMorphismDMStacks (φ := f),
    schemeStackMap_isPureRelativeDimensionDMStacks (φ := f),
    schemePullbackIsTwoCartesian (flatMatching_pullbackSquare_flat Y a b inc hx hy).1, ?_⟩
  rw [schemeStackMap_def]
  apply strongTrans_ofPresheaf_ext
  intro V z
  change ((t.left.app V).toFunctor.obj z).down.as ≫ f = ((g.left.app V).toFunctor.obj z).down.as
  apply pullback.hom_ext
  · have hx' : f ≫ pullback.fst Y.over.hom Y.over.hom = pullback.fst L.hom R.hom ≫ a.left := by
      simp only [f, pullback.map, pullback.lift_fst]
    exact (Category.assoc _ f _).trans ((congrArg (fun k => ((t.left.app V).toFunctor.obj z).down.as ≫ k) hx').trans (h₁ V z))
  · have hy' : f ≫ pullback.snd Y.over.hom Y.over.hom = pullback.snd L.hom R.hom ≫ b.left := by
      simp only [f, pullback.map, pullback.lift_snd]
    exact (Category.assoc _ f _).trans ((congrArg (fun k => ((t.left.app V).toFunctor.obj z).down.as ≫ k) hy').trans (h₂ V z))

end HodgeAtoms
