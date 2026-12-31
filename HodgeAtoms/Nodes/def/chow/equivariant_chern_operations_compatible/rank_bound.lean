module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.atlas_geometric_lifts

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck

namespace HodgeAtoms.Stack

universe u

variable {Z : StackInGroupoids.{u}}

/-- The rank of a stack module at a test point only depends on the image point under a morphism of
test points. -/
@[blueprint "stack_locally_free_rank_hom"]
theorem stackFiniteLocallyFree_rank_hom (F : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) (t : y'.base) :
    (F.pullback y').rank t = (F.pullback y).rank (f.base t) := by
  have h := FiniteLocallyFreeSheaf.rank_eq_of_iso
    ((ObjectProperty.ι _).mapIso (stackFiniteLocallyFree_trans F f))
  rw [← h, FiniteLocallyFreeSheaf.rank_pullback_apply]

/-- A finite locally free module on a stack with a quasi-compact smooth atlas has bounded rank. -/
@[blueprint "stack_locally_free_rank_bounded"]
theorem stackFiniteLocallyFree_rank_bounded (A : SmoothAtlas Z.toSchPseudofunctor)
    [CompactSpace A.U] (F : StackFiniteLocallyFreeModule Z) :
    ∃ R : ℕ, ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (F.pullback y).rank t ≤ R := by
  let x0 : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨A.U, (A.map.app ⟨op A.U⟩).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩
  obtain ⟨R, hR⟩ := ((F.pullback x0).rank.range_finite).bddAbove
  refine ⟨R, fun y t => ?_⟩
  let k : Type u := AlgebraicClosure (y.base.residueField t)
  let s : Spec (CommRingCat.of k) ⟶ y.base :=
    Spec.map (CommRingCat.ofHom (algebraMap (y.base.residueField t) k)) ≫
      y.base.fromSpecResidueField t
  let pt : Spec (CommRingCat.of k) := IsLocalRing.closedPoint k
  have hs : s pt = t := by
    exact y.base.fromSpecResidueField_apply t _
  let z : Z.toSchPseudofunctor.CoGrothendieck :=
    ⟨Spec (CommRingCat.of k), (Z.toSchPseudofunctor.map s.op.toLoc).toFunctor.obj y.fiber⟩
  let f : z ⟶ y := ⟨s, 𝟙 _⟩
  obtain ⟨a, ⟨e⟩⟩ := A.lift_geometricPoint k z.fiber
  have h1 : ((schemeStack A.U).toSchPseudofunctor.map a.op.toLoc).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩) =
      (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of k) ⟶ A.U)) from ⟨⟨a⟩⟩) := by
    apply ULift.ext
    apply Discrete.ext
    exact Category.comp_id a
  let g : z ⟶ x0 := ⟨a, e.inv ≫
    eqToHom (congrArg (A.map.app ⟨op (Spec (CommRingCat.of k))⟩).toFunctor.obj h1.symm) ≫
      (A.map.naturality a.op.toLoc).hom.toNatTrans.app
        (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)⟩
  have hf := stackFiniteLocallyFree_rank_hom F f pt
  have hg := stackFiniteLocallyFree_rank_hom F g pt
  rw [show f.base = s from rfl, hs] at hf
  rw [← hf, hg]
  exact hR ⟨_, rfl⟩

end HodgeAtoms.Stack
