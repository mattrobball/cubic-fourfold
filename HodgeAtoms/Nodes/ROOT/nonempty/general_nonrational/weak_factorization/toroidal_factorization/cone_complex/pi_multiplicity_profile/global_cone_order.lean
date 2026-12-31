module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Logic.Relation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone.api
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# The face order on the global cones of a cobordism

The face inclusions in the individual fans generate a partial order on the global cones: the
dimension of a cone does not change under restriction to a face of its cell, and a proper face of
a cone has strictly smaller dimension.
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}


/-- The dimension of a cone over a cell is unchanged by restriction to a face of the cell. -/
theorem CellCone.IsFaceRestriction.finrank_span_eq {x y : B.CellCone}
    (hxy : x.IsFaceRestriction y) :
    Module.finrank ℝ (Submodule.span ℝ (x.cone : Set ((K.rays x.cell → ℝ) × ℝ))) =
      Module.finrank ℝ (Submodule.span ℝ (y.cone : Set ((K.rays y.cell → ℝ) × ℝ))) := by
  obtain ⟨-, h, hvan, e⟩ := isFaceRestriction_iff.1 hxy
  set R := (LinearMap.funLeft ℝ ℝ (Set.inclusion h)).prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ) with hR
  set p := Submodule.span ℝ (x.cone : Set ((K.rays x.cell → ℝ) × ℝ)) with hp
  have hspan : Submodule.span ℝ (y.cone : Set ((K.rays y.cell → ℝ) × ℝ)) = p.map R := by
    rw [hp, Submodule.map_span, e]
    rfl
  have hpvan : ∀ v ∈ p, ∀ r : K.rays x.cell, r.1 ∉ K.rays y.cell → v.1 r = 0 := by
    intro v hv r hr
    have : p ≤ LinearMap.ker ((LinearMap.proj r).comp (LinearMap.fst ℝ (K.rays x.cell → ℝ) ℝ)) :=
      Submodule.span_le.2 fun w hw => hvan w hw r hr
    exact this hv
  have hinj : Function.Injective (R.domRestrict p) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨v, hv⟩ h0
    have h0' : R v = 0 := h0
    have h1 : ∀ r : K.rays y.cell, v.1 (Set.inclusion h r) = 0 := fun r =>
      congrFun (congrArg Prod.fst h0') r
    have h2 : v.2 = 0 := congrArg Prod.snd h0'
    refine Subtype.ext (Prod.ext (funext fun r => ?_) h2)
    by_cases hr : r.1 ∈ K.rays y.cell
    · exact h1 ⟨r.1, hr⟩
    · exact hpvan v hv r hr
  rw [hspan, ← LinearMap.finrank_range_of_inj hinj, LinearMap.range_domRestrict]

/-- A cone of a fan over a cell that is a face of another and represents a different global cone
has strictly smaller dimension. -/
theorem CellCone.eq_or_finrank_span_lt_of_isFaceOf {c : K.Cell}
    {σ τ : PointedCone ℝ ((K.rays c → ℝ) × ℝ)} (h : σ.IsFaceOf τ) :
    σ = τ ∨ Module.finrank ℝ (Submodule.span ℝ (σ : Set ((K.rays c → ℝ) × ℝ))) <
      Module.finrank ℝ (Submodule.span ℝ (τ : Set ((K.rays c → ℝ) × ℝ))) := by
  have : Finite K.Ray := (PreConeComplex.isRegular_iff.1 K.isRegular).2.1
  have hle : Submodule.span ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) ≤
      Submodule.span ℝ (τ : Set ((K.rays c → ℝ) × ℝ)) := Submodule.span_mono h.le
  rcases (Submodule.finrank_mono hle).eq_or_lt with heq | hlt
  · left
    refine le_antisymm h.le fun v hv => ?_
    have hv' : v ∈ Submodule.span ℝ (σ : Set ((K.rays c → ℝ) × ℝ)) := by
      rw [Submodule.eq_of_le_of_finrank_eq hle heq]
      exact Submodule.subset_span hv
    obtain ⟨p, hp, n, hn, hpn⟩ := PointedCone.mem_span.1 hv'
    refine h.mem_of_add_mem_left hv (h.le hn) ?_
    rw [hpn, sub_add_cancel]
    exact hp
  · exact Or.inr hlt






end ConeComplex.Cobordism

end HodgeAtoms
