module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.cut_diagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».chow.bivariant_cap.scheme_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

/-- Pasting the tail product square identifies the next evaluation target
with a product and realizes its inclusion by the regular matching diagonal. -/
theorem bigJFixed_matching_target (Y L U R : SmoothProjectiveComplexVariety)
    {D m : ℕ} [SmoothOfRelativeDimension D L.over.hom] [SmoothOfRelativeDimension m U.over.hom]
    (a : L.over ⟶ Y.over) (b : R.over ⟶ Y.over) (s : R.over ⟶ U.over)
    [Flat a.left] (hr : IsPullback b.left s.left Y.over.hom U.over.hom) :
    let W := Over.mk (pullback.fst a.left b.left ≫ (a.left ≫ Y.over.hom))
    let T := Over.mk (pullback.fst L.over.hom R.over.hom ≫ L.over.hom)
    IsPullback (pullback.fst a.left b.left) (pullback.snd a.left b.left ≫ s.left)
      L.over.hom U.over.hom ∧
    AlgebraicGeometry.IsIntegral W.left ∧ IsProjective W.hom ∧
    SmoothOfRelativeDimension (D + m) W.hom ∧
    IsSeparatedDMFiniteType (schemeOverStack L.over) ∧
    IsSeparatedDMFiniteType (schemeOverStack R.over) ∧
    IsSeparatedDMFiniteType (schemeOverStack T) ∧ IsSeparatedDMFiniteType (schemeOverStack W) ∧
    ∃ (x : StackOver.Hom (schemeOverStack T) (schemeOverStack L.over))
      (y : StackOver.Hom (schemeOverStack T) (schemeOverStack R.over)),
      x.left = schemeStackMap (pullback.fst L.over.hom R.over.hom) ∧
      y.left = schemeStackMap (pullback.snd L.over.hom R.over.hom) ∧
      IsTwoCartesian x.left y.left (schemeOverStack L.over).toBase (schemeOverStack R.over).toBase ∧
      ∃ (inc : W.left ⟶ T.left) (ι : StackOver.Hom (schemeOverStack W) (schemeOverStack T)),
        inc ≫ pullback.fst L.over.hom R.over.hom = pullback.fst a.left b.left ∧
        inc ≫ pullback.snd L.over.hom R.over.hom = pullback.snd a.left b.left ∧
        ι.left = schemeStackMap inc ∧
        IsStackRegularClosedImmersionOfCodimension (TopologicalSpace.dim Y.over.left) ι.left := by
  intro W T
  have h := (IsPullback.of_hasPullback a.left b.left).paste_vert hr
  rw [Over.w] at h
  have h₁ : pullback.fst a.left b.left ≫ L.over.hom = W.hom := by
    change _ = _ ≫ a.left ≫ _
    rw [Over.w]
  have h₂ : pullback.snd a.left b.left ≫ R.over.hom = W.hom := by
    rw [← h₁,← Over.w b,← Over.w a,← Category.assoc,← pullback.condition,Category.assoc]
  let l : W ⟶ L.over := Over.homMk _ h₁
  let r : W ⟶ R.over := Over.homMk _ h₂
  obtain ⟨hi,hp,hd,_⟩ := bigJFixed_product_target L U (D := D) (m := m) l (r ≫ s) h
  let inc := pullback.lift _ _ (h₁.trans h₂.symm)
  have hb : Flat b.left := MorphismProperty.of_isPullback hr.flip inferInstance
  obtain ⟨hW,hT,ι,hι,hreg⟩ := flatMatching_isRegularClosedImmersion Y a b inc
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  let x : T ⟶ L.over := Over.homMk (pullback.fst _ _) rfl
  let y : T ⟶ R.over := Over.homMk (pullback.snd _ _) pullback.condition.symm
  refine ⟨h,hi,hp,hd,schemeStackOver_dm_ft _,schemeStackOver_dm_ft _,hT,hW,
    schemeOverStackMap x,schemeOverStackMap y,schemeOverStackMap_left x,schemeOverStackMap_left y,
    ?_,inc,ι,pullback.lift_fst _ _ _,pullback.lift_snd _ _ _,hι,hreg⟩
  have base (G : Over S) : (schemeOverStack G).toBase = schemeStackMap G.hom := by
    change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom =
      HodgeAtoms.schemeStackMap G.hom
    rw [schemeStackMap_def, Spaces.AlgSpace.ofScheme_map_hom]
  rw [schemeOverStackMap_left,schemeOverStackMap_left,base,base]
  exact schemePullbackIsTwoCartesian (IsPullback.of_hasPullback L.over.hom R.over.hom)

end HodgeAtoms
