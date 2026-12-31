module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.coarse_moduli_factor_over
public import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization
import all HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.geometric_point_bijection.api
import Mathlib.Analysis.Complex.Polynomial.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "Rep(" V ")" => StackOver.ofAlgSpace ((Over.post AlgSpace.ofScheme).obj V)

set_option backward.isDefEq.respectTransparency false

/-- The geometric hit test for a moving endpoint controls the coarse
evaluation. If the test fails the images are disjoint. A chosen stack
factorization at complex objects gives the corresponding continuous map. -/
theorem bigJFixed_branch_endpoint {X : StackOver S} (hX : IsSeparatedDMFiniteType X)
    {M : Over (AlgSpace.ofScheme.obj S)} (π : StackOver.Hom X (StackOver.ofAlgSpace M))
    (hπ : coarseModuliSpaceDMStack X hX.1 hX.2.1 hX.2.2 M.left π.left)
    {F Y : Over S} (i : F ⟶ Y) (f : StackOver.Hom X Rep(Y)) :
    let ev := fun (Z : Over S) (g : StackOver.Hom X Rep(Z)) =>
      (IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).symm.toContinuousMap.comp
        (complexAlgebraicSpaceRealization.map (coarseModuliFactorOver hX π hπ g).val).hom
    let hit := ∃ (x : X.X.toSchPseudofunctor.obj ⟨op S⟩) (b : S ⟶ F.left),
      b ≫ i.left = ((f.left.app ⟨op S⟩).toFunctor.obj x).down.as
    (¬ hit → ∀ v q, Point.map i q ≠ ev Y f v) ∧
    (∀ g : StackOver.Hom X Rep(F),
      (∀ x, ((g.left.app ⟨op S⟩).toFunctor.obj x).down.as ≫ i.left =
        ((f.left.app ⟨op S⟩).toFunctor.obj x).down.as) →
      ev Y f = (Point.continuousMap i).comp (ev F g)) := by
  intro ev hit
  have lift (u : complexAlgebraicSpaceRealization.obj M) :
      ∃ t : X.X.toSchPseudofunctor.obj ⟨op S⟩, ∀ (Z : Over S) (g : StackOver.Hom X Rep(Z)),
        ((g.left.app ⟨op S⟩).toFunctor.obj t).down.as = (ev Z g u).left := by
    have hb : IsGeometricPointBijection X.X M.left π.left := hπ.2
    obtain ⟨t,ht⟩ := hb.exists_obj ℂ u.val
    refine ⟨t,fun Z g => ?_⟩
    let a := coarseModuliFactorOver hX π hπ g
    obtain ⟨α⟩ := a.property
    have h := hom_eq (yoneda.obj Z.left) ((α.app ⟨op S⟩).toNatTrans.app t)
    have hz : (complexAlgebraicSpaceRealization.map a.val) u =
        complexAlgebraicSpaceSchemeMap Z (𝟙 _) (ev Z g u) :=
      ((IsHomeomorph.homeomorph (complexAlgebraicSpaceSchemeMap Z (𝟙 _)).hom
        (isHomeomorph_complexAlgebraicSpaceSchemeMap_id Z)).apply_symm_apply _).symm
    have he : a.val.left.hom.app (op S) u.val = (ev Z g u).left ≫ 𝟙 Z.left :=
      congrArg (fun y : complexAlgebraicSpaceRealization.obj
        ((Over.post AlgSpace.ofScheme).obj Z) => (y.val : S ⟶ Z.left)) hz
    rw [Category.comp_id, ← ht] at he
    exact h.symm.trans he
  constructor
  · intro hn v q eq
    obtain ⟨t,ht⟩ := lift v
    exact hn ⟨t,q.left,(congrArg (fun a : ComplexPoint Y => a.left) eq).trans (ht Y f).symm⟩
  · intro g hg
    apply ContinuousMap.ext
    intro v
    obtain ⟨t,ht⟩ := lift v
    apply Over.OverMorphism.ext
    exact (ht Y f).symm.trans ((hg t).symm.trans (congrArg (· ≫ i.left) (ht F g)))

end HodgeAtoms
