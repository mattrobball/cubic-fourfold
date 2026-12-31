module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- An open whose closed points are exactly those without a limit at one end is stable. -/
@[blueprint "no_limit_open_stable"]
theorem OrbitLimits.representative_stable
    {V : Scheme} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v]
    [LocallyOfFiniteType v] [QuasiCompact v]
    (normal : ∀ x : V, IsIntegrallyClosed (V.presheaf.stalk x))
    [ModObj 𝐆 (Over.mk v)] (e : Bool) (U : V.Opens)
    (hU : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.2.1 e U) :
    letI := ClosedPointAction.action v
    ∀ (u : Kˣ) (x : closedPoints V), x.val ∈ U → (u • x).val ∈ U := by
  let := ClosedPointAction.action v
  intro u x hx
  have h := (OrbitLimits.construction v normal).property
  have hstab : x ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 e →
      u • x ∈ (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 e :=
    h.2.2.2.2.2.2.2.2.2.2.2.2.1 e u x
  have hU' : (OrbitLimits.construction v normal).val.2.2.2.2.2.2.1 e =
    {x : closedPoints V | x.val ∈ U} := hU
  rw [hU'] at hstab
  exact hstab hx

end HodgeAtoms
