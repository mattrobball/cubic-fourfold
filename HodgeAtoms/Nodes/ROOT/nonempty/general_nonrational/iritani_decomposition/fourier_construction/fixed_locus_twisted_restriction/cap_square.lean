module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
public section
open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false
local notation "pt(" f "," V ")" => (Over.Hom.left f |>.app V).toFunctor
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack S)) inferInstance _ _ _

/-- The component and tower evaluation maps to an algebraic space agree
on coarse spaces when their restrictions agree on objects of every family. -/
theorem bigJFixed_cap_square {G F Q : StackOver S}
    (hg : IsSeparatedDMFiniteType G) (hf : IsSeparatedDMFiniteType F) (hq : IsSeparatedDMFiniteType Q)
    (g : StackOver.Hom G F) (i : StackOver.Hom G Q)
    {A B C D : Over (AlgSpace.ofScheme.obj S)}
    (a : StackOver.Hom G (StackOver.ofAlgSpace A))
    (ha : coarseModuliSpaceDMStack G hg.1 hg.2.1 hg.2.2 A.left a.left)
    (b : StackOver.Hom F (StackOver.ofAlgSpace B))
    (hb : coarseModuliSpaceDMStack F hf.1 hf.2.1 hf.2.2 B.left b.left)
    (c : StackOver.Hom Q (StackOver.ofAlgSpace C))
    (hc : coarseModuliSpaceDMStack Q hq.1 hq.2.1 hq.2.2 C.left c.left)
    (u : A ⟶ B) (hu : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp (Stack.ofPresheafHom u.left.hom)) (g.left.vcomp b.left)))
    (v : A ⟶ C) (hv : Nonempty (Pseudofunctor.StrongTrans.Modification
      (a.left.vcomp (Stack.ofPresheafHom v.left.hom)) (i.left.vcomp c.left)))
    (p : StackOver.Hom F (StackOver.ofAlgSpace D)) (q : StackOver.Hom Q (StackOver.ofAlgSpace D))
    (eq : ∀ V x, (pt(p,V).obj (pt(g,V).obj x)).down.as = (pt(q,V).obj (pt(i,V).obj x)).down.as) :
    u ≫ (coarseModuliFactorOver hf b hb p).val = v ≫ (coarseModuliFactorOver hq c hc q).val := by
  let P := coarseModuliFactorOver hf b hb p
  let Q' := coarseModuliFactorOver hq c hc q
  apply (coarseModuliFactorOver_existsUnique hg a ha (cmp g p)).unique
  · apply modification_pointwise_iff.mpr
    intro T x
    exact (congrArg (P.val.left.hom.app (op T)) (modification_pointwise_iff.mp hu T x)).trans
      (modification_pointwise_iff.mp P.property T (pt(g,⟨op T⟩).obj x))
  · apply modification_pointwise_iff.mpr
    intro T x
    exact (congrArg (Q'.val.left.hom.app (op T)) (modification_pointwise_iff.mp hv T x)).trans
      ((modification_pointwise_iff.mp Q'.property T (pt(i,⟨op T⟩).obj x)).trans (eq _ x).symm)
end HodgeAtoms
