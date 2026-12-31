module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.closed_quotient
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.quotient_dimension
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.chart_lift
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.nodal_virtual_class_bundle_equiv_helpers

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Pulling an integral closed substack back through a split torus quotient gives
a stable closed substack of the expected dimension presenting the original one. -/
theorem equivariantIntegralSubstackLift :
    ∀ (U : AffineEquivariantDMStack k r) (M : StackOver (Spec (CommRingCat.of k)))
      (_ : IsSeparatedDMFiniteType M)
      (g : StackOver.Hom (stackActionQuotient Tgrp U.stack U.action) M),
      g.left.IsFiberwiseEquiv →
      ∀ (I : IntegralSubstack.IntegralClosedSubstack M) (d : ℕ),
        I.dimension = WithBot.some (d : ℕ∞) →
        ∃ (V : AffineEquivariantDMStack k r) (j : V.action.action ⟶ U.action.action)
          (l : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action) (I.W.toStackOver M)),
          Nonempty (GeometricPoint V.toStackOver.X) ∧
          IsPureRelativeDimensionDMStacks V.toStackOver.toBase (d + r) ∧
          IsClosedImmersion (coherentActionUnderlyingMap Tgrp V.stack V.action
            U.stack U.action j).left ∧ l.left.IsFiberwiseEquiv ∧
          Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
            (l.left.vcomp (I.W.inclusionOver M).left)
            ((equivariantQuotientMap V U j).vcomp g.left)) := by
  intro U M hM g hg I d hd
  let Q := stackActionQuotient Tgrp U.stack U.action
  let J := I.W.inverseImage g.left
  obtain ⟨p, ⟨sq⟩⟩ := cartier_inverseImage_isTwoCartesian g I.W
  have hp : p.left.IsFiberwiseEquiv :=
    isFiberwiseEquiv_of_isTwoCartesian_bottom
      (left := (J.inclusionOver Q).left) (right := (I.W.inclusionOver M).left)
      ⟨sq.square, sq.apex_eq, sq.fst_heq, sq.snd_heq⟩ hg
  obtain ⟨V, j, l, hj, hl, ⟨e⟩⟩ := equivariantClosedSubstackLift U J
  let t : StackOver.Hom (stackActionQuotient Tgrp V.stack V.action) (I.W.toStackOver M) :=
    show StackOver.toOver (stackActionQuotient Tgrp V.stack V.action) ⟶
        StackOver.toOver (I.W.toStackOver M) from
      (show StackOver.toOver (stackActionQuotient Tgrp V.stack V.action) ⟶
        StackOver.toOver (J.toStackOver Q) from l) ≫
      (show StackOver.toOver (J.toStackOver Q) ⟶
        StackOver.toOver (I.W.toStackOver M) from p)
  have ht : t.left.IsFiberwiseEquiv := hl.comp hp
  obtain ⟨hne, hdim⟩ := equivariantIntegralSubstackDimension hM I d hd V t ht
  refine ⟨V, j, t, hne, hdim, hj, ht, ⟨?_⟩⟩
  let X := (stackActionQuotient Tgrp V.stack V.action).X.toSchPseudofunctor
  let Y := (J.toStackOver Q).X.toSchPseudofunctor
  let Z := (I.W.toStackOver M).X.toSchPseudofunctor
  let a : X ⟶ Y := l.left
  let b : Y ⟶ Z := p.left
  let c : Z ⟶ M.X.toSchPseudofunctor := (I.W.inclusionOver M).left
  let i : Y ⟶ Q.X.toSchPseudofunctor := (J.inclusionOver Q).left
  let q : X ⟶ Q.X.toSchPseudofunctor := equivariantQuotientMap V U j
  let u : Q.X.toSchPseudofunctor ⟶ M.X.toSchPseudofunctor := g.left
  let s₁ : b ≫ c ≅ i ≫ u := sq.comm
  let s₂ : a ≫ i ≅ q := e
  change (a ≫ b) ≫ c ≅ q ≫ u
  exact (α_ a b c) ≪≫ whiskerLeftIso a s₁ ≪≫ (α_ a i u).symm ≪≫ whiskerRightIso s₂ u

end HodgeAtoms.Stack
