module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_translates.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.target_point
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (St A).obj ⟨op S⟩
local notation "S₀" => Spec (CommRingCat.of ℂ)
open scoped MonObj
/-- The target action on the relative map gives translation of the absolute evaluations. -/
theorem bigJFixed_loop_target (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over S₀)) [ModObj T.X Y.over]
    (U : Over S₀) (g : U ⟶ T.X)
    (a : ∀ V : Scheme.{0}, (V ⟶ U.left) → ob(schemeStack T.X.left,V))
    (ha : ∀ V t, (a V t).down.as = t ≫ g.left)
    {X : SchemePresheaf.{0}} (p : X ⟶ yoneda.obj U.left)
    (b : X ⟶ yoneda.obj (pullback Y.structureMap U.hom))
    (hb : b ≫ yoneda.map (pullback.snd Y.structureMap U.hom) = p) :
    bigJFixed_prefix_translates (Y := Y) (schemeTargetAction T Y.over).choose a p
      (b ≫ yoneda.map (pullback.fst Y.structureMap U.hom))
      (b ≫ yoneda.map (((TargetPresheafAction.ofModObj T Y.over).act U g).hom ≫
        pullback.fst Y.structureMap U.hom)) := by
  apply (bigJFixed_prefix_translates_iff _ _ _ _ _).mpr
  intro V t k hk
  let f := yoneda.preimage (k ≫ b)
  have hf : yoneda.map f = k ≫ b := yoneda.map_preimage _
  have hv : f ≫ pullback.snd Y.structureMap U.hom = t := by
    apply yoneda.map_injective
    rw [yoneda.map_comp,hf,Category.assoc,hb,hk]
  let v : Over.mk (t ≫ U.hom) ⟶ U := Over.homMk t
  let x : Over.mk (t ≫ U.hom) ⟶ Y.over := Over.homMk (f ≫ pullback.fst Y.structureMap U.hom)
    (by change (_ ≫ _) ≫ Y.structureMap = t ≫ U.hom
        rw [Category.assoc,pullback.condition,← Category.assoc,hv])
  let y : ob(schemeStack Y.scheme,V) := ⟨⟨x.left⟩⟩
  have he : (a V t).down.as ≫ T.X.hom = y.down.as ≫ Y.structureMap := by
    rw [ha,Category.assoc,Over.w]
    exact (Over.w x).symm
  let M : StackOver S₀ := ⟨schemeStack Y.scheme,schemeStackMap Y.structureMap⟩
  let z : ob((groupSchemeActionProduct T.X M).X,V) := ⟨a V t,y,eqToIso
    (congrArg (fun h : V ⟶ S₀ => (⟨⟨h⟩⟩ : ob(schemeStack S₀,V))) he)⟩
  refine ⟨z,rfl,?_,?_⟩
  · rw [← Category.assoc,← hf,← yoneda.map_comp]
    rfl
  · rw [← Category.assoc,← hf,← yoneda.map_comp]
    apply congrArg yoneda.map
    exact (schemeTargetAction_point T Y.over U g f v x hv rfl).trans
      ((schemeTargetAction T Y.over).choose_spec V z (v ≫ g) x (ha V t) rfl).symm
end HodgeAtoms.Stack
