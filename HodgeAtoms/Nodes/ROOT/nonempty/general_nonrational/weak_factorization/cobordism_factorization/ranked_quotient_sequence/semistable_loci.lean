module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limits
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.orbit_limit_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points.api

public section

open AlgebraicGeometry CategoryTheory
open scoped MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

/-- The closed points of an open representing the non-extension locus of a stable open `P` are
those of `P` without a limit in `P`. -/
theorem mem_image_iff_of_representative
    {V : Scheme.{0}} (v : V ⟶ 𝐒) [IsIntegral V] [IsSeparated v] [LocallyOfFiniteType v]
    [QuasiCompact v] (normal : ∀ z : V, IsIntegrallyClosed (V.presheaf.stalk z))
    [ModObj 𝐆 (Over.mk v)] (P : V.Opens) [IsIntegral P.toScheme] [QuasiCompact (P.ι ≫ v)]
    (normalP : ∀ z : P.toScheme, IsIntegrallyClosed (P.toScheme.presheaf.stalk z))
    (stable : letI := action v
      ∀ (u : ℂˣ) (x : closedPoints V), x.val ∈ P → (u • x).val ∈ P)
    (b : Bool) (U : P.toScheme.Opens)
    (hU : letI := openAction v P stable
      (OrbitLimits.construction (P.ι ≫ v) normalP).val.2.2.2.2.2.2.2.1 b U)
    (x : closedPoints V) :
    x.val ∈ P.ι ''ᵁ U ↔ x.val ∈ P ∧ ¬∃ y : closedPoints V, y.val ∈ P ∧
      (OrbitLimits.construction v normal).val.2.2.2.2.2.1 b x y := by
  let := openAction v P stable
  have key : ∀ z : closedPoints P.toScheme, P.ι z.val = x.val →
      (z.val ∈ U ↔ ¬∃ y : closedPoints V, y.val ∈ P ∧
        (OrbitLimits.construction v normal).val.2.2.2.2.2.1 b x y) := by
    intro z hz
    have h1 : (OrbitLimits.construction (P.ι ≫ v) normalP).val.2.2.2.2.2.2.1 b =
        {w : closedPoints P.toScheme | w.val ∈ U} := hU
    have h2 : z.val ∈ U ↔
        ¬Nonempty ((OrbitLimits.construction (P.ι ≫ v) normalP).val.2.2.2.1 b z) :=
      (Set.ext_iff.1 h1 z).symm
    rw [h2, not_iff_not, OrbitLimits.orbitLimit_open_iff v normal P normalP stable b z]
    have hx : closedPointEquiv v ((closedPointEquiv (P.ι ≫ v)).symm z ≫
        (Over.homMk P.ι rfl : Over.mk (P.ι ≫ v) ⟶ Over.mk v)) = x := by
      apply Subtype.ext
      rw [closedPointEquiv_val, ← hz]
      change P.ι (((closedPointEquiv (P.ι ≫ v)).symm z).left (IsLocalRing.closedPoint ℂ)) = _
      rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
    rw [hx]
    exact exists_congr fun y => and_comm
  have hclosed : ∀ hx : x.val ∈ P, IsClosed ({⟨x.val, hx⟩} : Set P.toScheme) := by
    intro hx
    have h1 : ({⟨x.val, hx⟩} : Set P.toScheme) = P.ι ⁻¹' {x.val} := by
      ext w
      exact ⟨fun h => h ▸ rfl, fun h => Subtype.ext h⟩
    rw [h1]
    exact (mem_closedPoints_iff.mp x.2).preimage P.ι.continuous
  constructor
  · rintro ⟨w, hw, hwx⟩
    have hx : x.val ∈ P := hwx ▸ w.property
    have hwz : w = ⟨x.val, hx⟩ := Subtype.ext hwx
    refine ⟨hx, (key ⟨⟨x.val, hx⟩, hclosed hx⟩ rfl).1 ?_⟩
    exact hwz ▸ hw
  · rintro ⟨hx, hn⟩
    exact ⟨⟨x.val, hx⟩, (key ⟨⟨x.val, hx⟩, hclosed hx⟩ rfl).2 hn, rfl⟩

end HodgeAtoms
