module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.stable_map_relabeling_data
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.relative_theory_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.cube_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.marking_symmetry.relabel_equivariance_virtual_class.cube_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.divisor_equation.forgetting_universal_curve.stable_map_relabeling_morphism.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.is_two_cartesian_with_cell_of_is_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.comm_eq_of_square_eq.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.square_mk.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A relabeling coherent with the target map carries the obstruction arrow to itself. -/
theorem StableMapRelabelingData.isBaseChangeCompatible
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {σ : Equiv.Perm (Fin n)} {B C : StackInGroupoids.{0}}
    {p : StackInGroupoids.Hom (stableMapDMRealization Y n β).X B}
    {q : StackInGroupoids.Hom C B}
    {L : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))) →
      StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y.scheme) → Prop}
    (D : StableMapRelativePOTData (U := twoFibreProductStack p q) Y.structureMap
      ((n : ℤ) - 3) (stableMapDMRealization Y n β) p q
      (TauCeti.Stack.twoFiberProduct.fst p q) (TauCeti.Stack.twoFiberProduct.snd p q)
      (twoFibreProductComm p q) L)
    (A : StableMapRelabelingData Y n β σ D.b D.h p q D.F (twoFibreProductComm p q))
    (hu : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack p q)))
    (hm : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology (stableMapDMRealization Y n β).X))
    (du : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (twoFibreProductStack p q))
    (dm : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal (stableMapDMRealization Y n β).X)
    (hs : ∀ (T : Scheme.{0}) (z : StackInGroupoids.Hom (schemeStack T) (stableMapDMRealization Y n β).X),
      ∃ (R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst p q) z)
        (W : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj W))
    (hf : HasPrestableGeometricFibres (X := twoFibreProductStack p q)
      (S := (stableMapDMRealization Y n β).X) (TauCeti.Stack.twoFiberProduct.fst p q)) :
    D.pot.IsBaseChangeCompatible D.pot (stableMapRelabelingMorphism Y n β σ).left A.iB.left A.e := by
  have hr := (StackInGroupoids.Hom.isFiberwiseEquiv_iff
    (stableMapRelabelingMorphism Y n β σ).left).mpr
      (stableMapRelabelingMorphism_isEquivalence Y n β σ)
  have hpt := relabelCube_app (twoFibreProductComm p q) A.eπ A.eρ A.e A.eC A.cube
  have hU := isFiberwiseEquiv_of_relabelCube p q A.rU _ _ _ hr A.hiB A.hiC
    A.eπ A.eρ A.e A.eC hpt
  obtain ⟨Q, ha, hk, hp, hw⟩ :=
    (isTwoCartesianWithCell_of_isFiberwiseEquiv (c := A.eπ) hU hr).exists_square
  let sq := TwoCartesianSquareAt.mk Q ha hk hp
  have hw' : cartesianSquareCell sq = A.eπ := by
    refine (cartesianSquareCell_eq_comm sq).trans ?_
    have h := sq.comm_heq
    erw [show sq.square = Q from TwoCartesianSquareAt.square_mk Q ha hk hp] at h
    exact eq_of_heq (h.trans hw)
  refine StableMapRelativePOTData.isBaseChangeCompatible_of_cartesian Y.over _ _
    _ _ (stableMapDMRealization Y n β).toBase _ _ _ _ _ _ _ _ _ _ D D _ hr _ hU _ A.hiB
    _ A.hiC sq A.e A.eC A.eρ ?_ ⟨A.eBase⟩ A.eF.some hu hm du dm hs hf
  rw [hw']
  exact hpt

end HodgeAtoms.Stack
