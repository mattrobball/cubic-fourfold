module

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.change_leg
import HodgeAtoms.Nodes.«def».chow.coherent_action_fibre_projection.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point.api
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.cartier_finite_chart_projection.two_cartesian_comp_full
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {s : ℕ}

local notation "H" => TauCeti.SplitTorus.groupScheme k (ULift (Fin s))

/-- The quotient of an equivariant product with the free open is the mixed
space, compatibly with the first projection. -/
theorem equivariantProductQuotient_mixed (Z U E : AffineEquivariantDMStack k s)
    {j d : ℤ} (a : EdidinGrahamStablePair (K := k) s j d)
    (hU : letI := a.pair.action
          letI := a.pair.openTorsor.act
          U.action.action = (schemeActionPoints H a.pair.openTorsor.E ⋙
            discreteCat.{u, u + 1}).toPseudofunctor')
    (f : E.action.action ⟶ coherentActionTwoFibreProduct.{_, _, u, u + 1} (yonedaGrp.obj H)
        (equivariantChowToPoint Z) (equivariantChowToPoint U))
    (hf : ∀ x, (f.app x).toFunctor.IsEquivalence) :
    let p := coherentActionFibreProjection (yonedaGrp.obj H)
      (equivariantChowToPoint Z) (equivariantChowToPoint U) f
    let z := stackActionQuotientForget H Z.stack Z.action
    ∃ q : StackOver.Hom (stackActionQuotient H E.stack E.action) (a.mixed z),
      (∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      ∃ c : Pseudofunctor.StrongTrans.Modification
        (q.left.vcomp (a.toQuotient z).left)
        (stackActionQuotientMap H E.stack Z.stack E.action Z.action p).left,
        ∀ x, IsIso (c.app x) := by
  letI := a.pair.action
  let P := equivariantChowPoint (k := k) s
  let v := stackActionQuotientForget H P.stack P.action
  have hv : v.left.IsFiberwiseEquiv :=
    stackActionQuotientForget_point_isFiberwiseEquiv H P.stack P.action
      (equivariantChowPoint_action s)
  have hff : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      (v.left.app b).toFunctor.Full ∧ (v.left.app b).toFunctor.Faithful := by
    intro b
    have : (v.left.app b).toFunctor.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hv b.as.unop
    exact ⟨inferInstance, inferInstance⟩
  obtain ⟨l, sq⟩ := exists_isTwoCartesian_coherentActionFibreProjection H
    P.stack Z.stack U.stack E.stack P.action Z.action U.action E.action
    (equivariantChowToPoint Z) (equivariantChowToPoint U) f hf
  obtain ⟨iZ⟩ := stackActionQuotientMap_forget_iso H Z.stack P.stack Z.action P.action
    (equivariantChowToPoint Z)
  obtain ⟨iU⟩ := stackActionQuotientMap_forget_iso H U.stack P.stack U.action P.action
    (equivariantChowToPoint U)
  have sq' := isTwoCartesian_of_iso_bottom iU
    (isTwoCartesian_swap (isTwoCartesian_of_iso_bottom iZ
      (isTwoCartesian_comp_full (v := v.left) hff sq)))
  obtain ⟨e, he, ⟨c⟩⟩ := quotientStack_openTorsor_equiv H a.pair.quotient
    a.pair.torsorObject U.stack U.action hU a.classifying a.classifies
  exact cartesianApex_changeSecondFactor
    (stackActionQuotientMap H E.stack Z.stack E.action Z.action
      (coherentActionFibreProjection (yonedaGrp.obj H)
        (equivariantChowToPoint Z) (equivariantChowToPoint U) f))
    l (stackActionQuotientForget H Z.stack Z.action)
    (stackActionQuotientForget H U.stack U.action) a.classifying sq' e he c

end HodgeAtoms.Stack
