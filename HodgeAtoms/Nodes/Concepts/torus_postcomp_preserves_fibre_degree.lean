module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.act
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.ofModObj
public import HodgeAtoms.Nodes.«def».concept.gw.marked_map_fibre_degree
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.point_homotopy
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.split_torus_points
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.target_action_first_projection
import HodgeAtoms.Nodes.Concepts.torus_postcomp_preserves_fibre_degree.fibre_degree_of_map

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

/-- Postcomposition of a marked map over `Spec ℂ` by the automorphism of the target
induced by a `ℂ`-point of a split torus acting on a smooth projective complex variety
does not change its fibre degree in `H₂(Y(ℂ), ℤ)`: the torus point can be joined to the
identity by a path in the complex split torus, so the automorphism is homotopic to the
identity and induces the identity on integral singular homology. -/
@[blueprint "torus_postcomp_preserves_fibre_degree"]
theorem markedMapFibreDegree_torusPostcompAct
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (n : ℕ)
    (fib : MarkedMapObject Y.structureMap (𝟙 (Spec (.of ℂ))) n)
    (t : Over.mk (𝟙 (Spec (.of ℂ))) ⟶ T.X) :
    markedMapFibreDegree Y.scheme Y.structureMap n
        ((markedMapPostcompAct (TargetPresheafAction.ofModObj T Y.over) n
          (Over.mk (𝟙 (Spec (.of ℂ)))) t).obj fib) =
      markedMapFibreDegree Y.scheme Y.structureMap n fib := by
  obtain ⟨⟨⟨c, m, w⟩, hc⟩⟩ := fib
  let O : Over (Spec (CommRingCat.of ℂ)) := Over.mk (𝟙 (Spec (.of ℂ)))
  let θ : pullback Y.structureMap (𝟙 (Spec (.of ℂ))) ⟶ pullback Y.structureMap (𝟙 (Spec (.of ℂ))) :=
    ((TargetPresheafAction.ofModObj T Y.over).act O t).hom
  have hθ : θ ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) = pullback.snd _ _ :=
    (TargetPresheafAction.ofModObj T Y.over).act_snd O t
  let C : Over (Spec (CommRingCat.of ℂ)) := Over.mk c.toBase
  have hf : (m ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) ≫ Y.structureMap =
      c.toBase := by
    rw [Category.assoc, pullback.condition, Category.comp_id, w]
  have w' : (m ≫ θ) ≫ pullback.snd Y.structureMap (𝟙 (Spec (.of ℂ))) = c.toBase := by
    rw [Category.assoc, hθ, w]
  have hf' : ((m ≫ θ) ≫ pullback.fst Y.structureMap (𝟙 (Spec (.of ℂ)))) ≫ Y.structureMap =
      c.toBase := by
    rw [Category.assoc, pullback.condition, Category.comp_id, w']
  let f : C ⟶ Y.over := Over.homMk (m ≫ pullback.fst _ _) hf
  let f' : C ⟶ Y.over := Over.homMk ((m ≫ θ) ≫ pullback.fst _ _) hf'
  have hff' : f' = ((Over.homMk C.hom : C ⟶ O) ≫ t) • f := by
    let P : Over (Spec (CommRingCat.of ℂ)) := Over.mk (pullback.snd Y.over.hom O.hom ≫ O.hom)
    let q : P ⟶ O := Over.homMk (pullback.snd Y.over.hom O.hom)
    let y : P ⟶ Y.over := Over.homMk (pullback.fst Y.over.hom O.hom) pullback.condition
    let k : C ⟶ P := Over.homMk m (by
      change m ≫ pullback.snd Y.over.hom O.hom ≫ 𝟙 _ = c.toBase
      rw [Category.comp_id]
      exact w)
    have h₁ : k ≫ q = Over.homMk C.hom := by
      apply Over.OverMorphism.ext
      exact w
    have h₂ : k ≫ y = f := by
      apply Over.OverMorphism.ext
      rfl
    have h₃ : f' = k ≫ ((q ≫ t) • y) := by
      apply Over.OverMorphism.ext
      change (m ≫ θ) ≫ pullback.fst _ _ = m ≫ ((q ≫ t) • y).left
      rw [Category.assoc]
      exact congrArg (m ≫ ·) (ofModObj_act_fst T Y.over O t)
    rw [h₃, ModObj.comp_smul, ← Category.assoc, h₁, h₂]
  have := splitTorus_complexPoints_pathConnectedSpace T hT
  have key : IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f') =
      IntegralKronecker.integralHomologyMap 2 (complexAnalytification.map f) := by
    rw [hff']
    exact integralHomologyMap_eq_of_homotopic 2 _ _
      (complexAnalytification_map_smul_homotopic t f)
  exact markedMapFibreDegree_eq_of_homologyMap_eq Y.scheme Y.structureMap n c hc (m ≫ θ) m
    w' w hf' hf key

end HodgeAtoms
