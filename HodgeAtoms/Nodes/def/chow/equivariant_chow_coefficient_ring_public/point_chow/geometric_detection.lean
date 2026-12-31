module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.detection
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.integral_lift
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.point_chow.to_point

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "inc[" Z ", " i "]" => DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup Z v) i

/-- Detection reduces to realizing integral closed substacks of a DM
quotient by equivariant closed substacks of the expected pure dimension. -/
theorem equivariantOperationalClass_eq_zero_of_quotient_substacks
    (lift : ∀ (U : AffineEquivariantDMStack k r) (M : StackOver (Spec (CommRingCat.of k)))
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
            ((equivariantQuotientMap V U j).vcomp g.left))) :
    let P := equivariantChowPoint (k := k) r
    ∀ p : ℤ, ∀ c : EquivariantOperationalChowClass P p,
      equivariantChowOperatorAt c.val P (𝟙 _) (inc[P, 0]
        (equivariantChowFundamentalClass P 0 (equivariantChowPoint_nonempty k r))) = 0 →
      c = 0 := by
  intro P
  refine equivariantOperationalClass_eq_zero_of_integral_lifts ?_
  intro Z hZ i b _ U f hf hd e hU he cell _ I hi
  obtain ⟨w⟩ := cell
  obtain ⟨g, hg, _, ⟨unitIso⟩⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv e he
  let d := (i + b.pair.dimension - r : ℤ).toNat
  obtain ⟨V, j, l, hV, hv, hj, hl, ⟨τ⟩⟩ :=
    lift U _ ((Z.comparisons i).mixedDM b) g hg I d hi.1
  obtain ⟨hjp, heq⟩ := equivariantChowFlatPullback_integral_lift U Z hU hZ i b f hf hd
    e he w I hi V hV j hj g hg unitIso l hl τ
  obtain ⟨hflat, hpure⟩ := equivariantChowToPoint_flat_pure V (d+r) hv
  refine ⟨V, hV, j, hjp, equivariantChowToPoint V, d+r, hflat, hpure, ?_, heq⟩
  have := hi.2
  unfold d
  omega

end HodgeAtoms.Stack
