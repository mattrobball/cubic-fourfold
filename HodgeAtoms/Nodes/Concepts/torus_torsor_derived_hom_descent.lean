module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square

public import HodgeAtoms.Nodes.Concepts.dm_kernel_pair_arrow_equation
import HodgeAtoms.Nodes.Concepts.torus_torsor_derived_unit_split
import HodgeAtoms.Nodes.Concepts.torus_torsor_affine_test_schemes
import HodgeAtoms.Nodes.Concepts.dm_affine_flat_base_change
import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_preserves_small_qcoh
import HodgeAtoms.Nodes.Concepts.adjunction_kernel_pair_hom_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Data.Finsupp.Interval
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.Topology.Algebra.ProperAction.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Pullback along a split-torus torsor embeds derived Hom into derived Hom
upstairs. Its image is the equalizer with the canonical transport on the
kernel pair. The source may in particular be a descended two-term complex. -/
@[blueprint "torus_torsor_derived_hom_descent"]
theorem torusTorsorDerivedHomDescent {k : Type u} [Field k] (r : ℕ)
    {P Z : StackOver (Spec (CommRingCat.of k))} (q : StackOver.Hom P Z)
    (hP : IsDeligneMumford P.X) (hZ : IsDeligneMumford Z.X)
    (E K : DerivedCategory (DifferentialStackModules Z.X)) (hK : IsDmSmallQcoh hZ K) :
    let S := Spec (CommRingCat.of k)
    let T := TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
    let point := Over.mk (𝟙 S)
    let B := quotientStackOver T.X point
    ∀ (z : StackOver.Hom Z B) (e : StackOver.Hom (schemeOverStack point) B)
      (p : StackOver.Hom P (schemeOverStack point)),
      IsTwoCartesian q.left p.left z.left e.left →
      let L := dmStackDerivedPullback q.left hZ hP
      Function.Injective (fun v : E ⟶ K => L.map v) ∧
        ∀ w : L.obj E ⟶ L.obj K, (∃ v : E ⟶ K, L.map v = w) ↔
          DmKernelPairArrowEquation q.left hP hZ w := by
  dsimp only
  intro z e p cart
  let hR := dmStackFibreProduct_isDeligneMumford q.left q.left hP hZ hP
  let a : StackInGroupoids.Hom (twoFibreProductStack q.left q.left) P.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q.left q.left
  let b : StackInGroupoids.Hom (twoFibreProductStack q.left q.left) P.X := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q.left q.left
  let L := dmStackDerivedPullback q.left hZ hP
  let adj := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism q.left hZ hP)).derivedAdj
  let adjB := (Sheaf.derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism b hP hR)).derivedAdj
  let ca := dmDerivedPullbackCompIso q.left a hZ hP hR
  let cb := dmDerivedPullbackCompIso q.left b hZ hP hR
  let cell := dmEtaleDerivedTwoMorphism hZ hR (twoFibreProductComm.{u, u + 1} q.left q.left)
  let θ := ca.symm ≪≫ cell ≪≫ cb
  obtain ⟨s⟩ := torusTorsorDerivedUnitSplit r q hP hZ K hK z e p cart
  obtain ⟨hf, hg⟩ := torusTorsorAffineTestSchemes r q z e p cart
  apply adjunctionKernelPairHomDescent adj adjB θ E K s
  have bc := dmAffineFlatBaseChange q.left q.left hP hZ hP hf hg (L.obj K)
    (dmDerivedPullbackPreservesSmallQcoh q.left hP hZ K hK)
  change IsIso ((mateEquiv adj adjB (cb.symm ≪≫ cell.symm ≪≫ ca).hom).app (L.obj K)) at bc
  have heq : θ.inv = (cb.symm ≪≫ cell.symm ≪≫ ca).hom := by
    simp [θ, Category.assoc]
  rw [heq]
  exact @IsIso.mono_of_iso _ _ _ _ _ bc

end HodgeAtoms
