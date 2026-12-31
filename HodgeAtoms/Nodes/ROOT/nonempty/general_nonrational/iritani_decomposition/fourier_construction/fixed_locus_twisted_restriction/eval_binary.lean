module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_target
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_map
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.Equidimensional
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
open scoped Pseudofunctor.StrongTrans
set_option quotPrecheck false in
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

/-- The simultaneous endpoint and tail evaluation has a smooth projective
target with the required product square and dimension. -/
theorem bigJFixed_eval_binary (F U : SmoothProjectiveComplexVariety)
    {m : ℕ} [SmoothOfRelativeDimension m U.over.hom] {X : StackOver S}
    (c : StackOver.Hom X (schemeOverStack F.over))
    (f : StackOver.Hom X (schemeOverStack U.over)) :
    ∃ (R : SmoothProjectiveComplexVariety) (b : R.over ⟶ F.over) (s : R.over ⟶ U.over)
      (g : StackOver.Hom X (schemeOverStack R.over)),
      Flat b.left ∧ IsProper b.left ∧ IsPullback b.left s.left F.over.hom U.over.hom ∧
      SmoothOfRelativeDimension (TopologicalSpace.dim F.over.left + m) R.over.hom ∧
      ∀ V z, (pt(g,V).obj z).down.as ≫ b.left = (pt(c,V).obj z).down.as ∧
        (pt(g,V).obj z).down.as ≫ s.left = (pt(f,V).obj z).down.as := by
  let T := Over.mk (pullback.fst F.over.hom U.over.hom ≫ F.over.hom)
  let b : T ⟶ F.over := Over.homMk (pullback.fst _ _) rfl
  let s : T ⟶ U.over := Over.homMk (pullback.snd _ _) pullback.condition.symm
  have h : IsPullback b.left s.left F.over.hom U.over.hom := IsPullback.of_hasPullback _ _
  obtain ⟨hi,hp,hd,hb,_,hpr,_⟩ := bigJFixed_product_target F U
    (D := TopologicalSpace.dim F.over.left) (m := m) b s h
  have : Smooth T.hom := SmoothOfRelativeDimension.smooth (TopologicalSpace.dim F.over.left + m) T.hom
  have : Flat b.left := MorphismProperty.of_isPullback h.flip inferInstance
  let R : SmoothProjectiveComplexVariety := ⟨T.left,T.hom⟩
  have sq : IsTwoCartesian (schemeOverStackMap b).left (schemeOverStackMap s).left
      (schemeOverStack F.over).toBase (schemeOverStack U.over).toBase := by
    have base (G : Over S) : (schemeOverStack G).toBase = schemeStackMap G.hom := by
      change HodgeAtoms.Stack.ofPresheafHom (Spaces.AlgSpace.ofScheme.map G.hom).hom =
        HodgeAtoms.schemeStackMap G.hom
      rw [schemeStackMap_def, Spaces.AlgSpace.ofScheme_map_hom]
    rw [schemeOverStackMap_left,schemeOverStackMap_left,base,base]
    exact schemePullbackIsTwoCartesian h
  obtain ⟨g,_,_,hg⟩ := bigJFixed_product_map _ _ sq b s
    (schemeOverStackMap_left b) (schemeOverStackMap_left s) c f
  exact ⟨R,b,s,g,inferInstance,hpr,h,hd,hg⟩
end HodgeAtoms
