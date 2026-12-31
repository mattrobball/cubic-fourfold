module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.conormalSurjectionTotalPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback_public.conormalSurjectionPullback

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped AlgebraicGeometry Bicategory DirectSum Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

variable {k : Type u} [Field k]

/-- The rational equivariant Chow total module of a stack without geometric points is a
subsingleton. -/
theorem equivariantChowTotalModule_subsingleton {r : ℕ} (Z : AffineEquivariantDMStack k r)
    (hZ : ¬ Nonempty (GeometricPoint Z.toStackOver.X)) :
    Subsingleton (equivariantChowTotalModule Z) := by
  have hsub : ∀ j, Subsingleton (EquivariantChowGroup Z j) := fun j =>
    equivariantChowGroup_subsingleton Z j hZ
  constructor
  intro x y
  have hzero : ∀ z : equivariantChowTotalModule Z, z = 0 := by
    intro z
    have hz : ∀ w : ⨁ j : ℤ, EquivariantChowGroup Z j, w = 0 := by
      intro w
      refine DirectSum.induction_on w rfl (fun j m => ?_) (fun a b ha hb => ?_)
      · rw [Subsingleton.elim m 0]
        exact map_zero _
      · rw [ha, hb, add_zero]
    exact hz z
  rw [hzero x, hzero y]

/-- The total conormal pullback does not depend on the conormal surjection when the target
stack has no geometric points: both sides are zero maps. -/
theorem conormalSurjectionTotalPullback_eq_of_target_empty {F X : AffineEquivariantDMStack k 1}
    (i : F.action.action ⟶ X.action.action)
    (hi : IsClosedImmersion
      (coherentActionUnderlyingMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1)))
        F.stack F.action X.stack X.action i).left)
    {N N' : StackFiniteLocallyFreeModule (stackActionQuotient
      (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F.stack F.action).X}
    (q : StackConormalSurjection (equivariantQuotientMap F X i) N)
    (q' : StackConormalSurjection (equivariantQuotientMap F X i) N')
    (hF : ¬ Nonempty (GeometricPoint F.toStackOver.X)) :
    conormalSurjectionTotalPullback i hi q = conormalSurjectionTotalPullback i hi q' := by
  have hsub := equivariantChowTotalModule_subsingleton F hF
  exact LinearMap.ext fun x => @Subsingleton.elim _ hsub _ _

end HodgeAtoms

