module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.separated_scheme_to_stack_quasi_compact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.separated_stack_scheme_pair_qc.quasi_compact_scheme_map_points_compact
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The projection from the two-fibre product of two schemes over a separated stack is
quasi-compact on points when the first scheme is quasi-compact over the base. -/
@[blueprint "separated_stack_scheme_pair_qc"]
theorem separated_stack_scheme_pair_qc {B U T : Scheme.{u}} {Y : StackOver B}
    (hY : dmFiniteTypeProperStacks.IsSeparatedStack Y)
    (a : StackInGroupoids.Hom (schemeStack U) Y.X)
    (t : StackInGroupoids.Hom (schemeStack T) Y.X)
    (ha : QuasiCompact (Y.str ((a.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))
    (V : Set (dmFiniteTypeProperStacks.points (schemeStack T)))
    (hVopen : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology _) V)
    (hV : @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology _) V) :
    @IsCompact _ (dmFiniteTypeProperStacks.pointsTopology (twoFibreProductStack a t))
      (Classical.choose (points_map_continuous (X := twoFibreProductStack a t)
        (Y := schemeStack T) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} a t)) ⁻¹' V) := by
  have hYqc : IsAlgebraicStack Y.X ∧
      ∀ (S : Scheme.{u}) (x y : StackInGroupoids.Hom (schemeStack S) Y.X),
        Y.str ((x.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) =
        Y.str ((y.app (.mk (op S))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩)) →
        ∀ R : SpaceRep x y, IsQuasiCompactHom R.isomToBase := by
    refine ⟨hY.1, ?_⟩
    intro S x y hxy R
    exact (hY.2 S x y hxy R).2.1.1
  have haQC := separated_scheme_to_stack_quasi_compact hYqc a ha
  exact (quasi_compact_scheme_map_points_compact a haQC) T t V hVopen hV

end HodgeAtoms.Stack
