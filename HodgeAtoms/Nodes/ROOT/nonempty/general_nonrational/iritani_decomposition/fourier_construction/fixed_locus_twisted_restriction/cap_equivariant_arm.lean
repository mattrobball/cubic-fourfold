module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_equivariant_pull
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space_map.api
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor

local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)
local notation "real" => complexAlgebraicSpaceRealization


local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- When the tower evaluation factors through the arm evaluation on families,
the algebraic-space map induced by the scheme composite is equivariant. -/
theorem bigJFixed_cap_equivariant_arm {G F : StackOver S}
    (hg : IsSeparatedDMFiniteType G) (hf : IsSeparatedDMFiniteType F)
    (g : StackOver.Hom G F) {A B : Over (AlgSpace.ofScheme.obj S)}
    (a : StackOver.Hom G (StackOver.ofAlgSpace A))
    (ha : coarseModuliSpaceDMStack G hg.1 hg.2.1 hg.2.2 A.left a.left)
    (b : StackOver.Hom F (StackOver.ofAlgSpace B))
    (hb : coarseModuliSpaceDMStack F hf.1 hf.2.1 hf.2.2 B.left b.left)
    (Y : Over S) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (p : StackOver.Hom F Rep(Y)) {W : Over S} (ev : StackOver.Hom G Rep(W)) (v : W ⟶ Y)
    (eq : ∀ V x, (pt(ev,V).obj x).down.as ≫ v.left = (pt(cmp g p,V).obj x).down.as) :
    let q := cmp ev (StackOver.ofAlgSpaceMap ((Over.post AlgSpace.ofScheme).map v))
    let U := (real).obj A
    let V := (real).obj B
    letI : MulAction ℂˣ U := Action.instMulAction (Action.trivial (V := Type) ℂˣ U)
    letI : MulAction ℂˣ V := Action.instMulAction (Action.trivial (V := Type) ℂˣ V)
    let j := (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Y (𝟙 _)).hom
      (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Y)).symm.toContinuousMap
    let f := j.comp ((real).map (coarseModuliFactorOver hf b hb p).val).hom
    let e := j.comp ((real).map (coarseModuliFactorOver hg a ha q).val).hom
    (∀ (t : ℂˣ) (x : V), f (t • x) = t • f x) →
    ∀ (t : ℂˣ) (x : U), e (t • x) = t • e x := by
  intro q
  refine bigJFixed_cap_equivariant_pull hg hf g a ha b hb Y p q ?_
  intro V x
  have h : q.left = ev.left.vcomp (ofPresheafHom ((Over.post AlgSpace.ofScheme).map v).left.hom) :=
    congrArg (fun u => ev.left.vcomp u) (StackOver.ofAlgSpaceMap_left _)
  rw [h]
  exact (eq V x).symm

end HodgeAtoms
