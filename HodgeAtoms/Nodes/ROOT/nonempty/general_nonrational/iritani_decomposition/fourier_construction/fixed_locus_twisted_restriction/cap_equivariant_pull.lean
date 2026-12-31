module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_factor_word
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cap_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.arm_target
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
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

/-- An evaluation agreeing on families with the pullback of a fixed arm
evaluation is equivariant on the coarse space of the matching tower. -/
theorem bigJFixed_cap_equivariant_pull {G F : StackOver S}
    (hg : IsSeparatedDMFiniteType G) (hf : IsSeparatedDMFiniteType F)
    (g : StackOver.Hom G F) {A B : Over (AlgSpace.ofScheme.obj S)}
    (a : StackOver.Hom G (StackOver.ofAlgSpace A))
    (ha : coarseModuliSpaceDMStack G hg.1 hg.2.1 hg.2.2 A.left a.left)
    (b : StackOver.Hom F (StackOver.ofAlgSpace B))
    (hb : coarseModuliSpaceDMStack F hf.1 hf.2.1 hf.2.2 B.left b.left)
    (Y : Over S) [MulAction ℂˣ (ComplexPoint Y)] [ContinuousSMul ℂˣ (ComplexPoint Y)]
    (p : StackOver.Hom F Rep(Y)) (q : StackOver.Hom G Rep(Y))
    (eq : ∀ V x, (pt(p,V).obj (pt(g,V).obj x)).down.as = (pt(q,V).obj x).down.as) :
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
  intro U V j f e h t x
  let u := coarseModuliFactorOver hg a ha
    (@CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _ g b)
  let P := coarseModuliFactorOver hf b hb p
  have fac : u.val ≫ P.val = (coarseModuliFactorOver hg a ha q).val := by
    refine (coarseModuliFactorOver_existsUnique hg a ha q).unique ?_
      (coarseModuliFactorOver hg a ha q).property
    apply modification_pointwise_iff.mpr
    intro T z
    exact (congrArg (P.val.left.hom.app (op T)) (modification_pointwise_iff.mp u.property T z)).trans
      ((modification_pointwise_iff.mp P.property T (pt(g,⟨op T⟩).obj z)).trans (eq _ z))
  unfold e
  rw [← fac, Functor.map_comp]
  exact h t (((real).map u.val).hom x)

end HodgeAtoms
