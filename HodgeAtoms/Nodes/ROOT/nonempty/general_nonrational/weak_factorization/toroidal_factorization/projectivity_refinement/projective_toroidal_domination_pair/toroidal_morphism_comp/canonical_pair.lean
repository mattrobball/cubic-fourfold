module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.smooth_star_subdivision_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.is_regular.api

/-!
# The smallest cell of a cone of a subdivision
-/

public section

open TauCeti.Toric

namespace HodgeAtoms.ConeComplex.Subdivision

variable {K : ConeComplex.{0}} (Δ : K.Subdivision) (c : K.Cell)

/-- Every cone of the fan of a cell is the extension of a cone over a face of the cell which meets
the interior of the orthant of that face. -/
@[blueprint "exists_interior_face_cone"]
theorem exists_interior_face_cone (κ : (Δ.fan c).cones) :
    ∃ (d : K.Cell) (h : K.rays d ⊆ K.rays c) (τ : (Δ.fan d).cones), K.faceLE d c ∧
      κ.1 = τ.1.map (ConeComplex.faceExtend h) ∧ ∃ v ∈ τ.1, ∀ r : K.rays d, 0 < v r := by
  classical
  obtain ⟨-, -, -, -, -, -, hface, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  let T : Set K.Ray := {r | ∃ h : r ∈ K.rays c, ∃ v ∈ κ.1, v ⟨r, h⟩ ≠ 0}
  have hT : T ⊆ K.rays c := fun r hr => hr.1
  obtain ⟨d, ⟨hdc, hdT⟩, -⟩ := hface c T hT
  have h : K.rays d ⊆ K.rays c := hdT ▸ hT
  have hsupp : ∀ v ∈ κ.1, ∀ r : K.rays c, r.1 ∉ K.rays d → v r = 0 := by
    intro v hv r hr
    by_contra h0
    exact hr (hdT ▸ ⟨r.2, v, hv, h0⟩)
  let τ₀ : PointedCone ℝ (K.rays d → ℝ) := κ.1.map (LinearMap.funLeft ℝ ℝ (Set.inclusion h))
  have hτ : τ₀ ∈ (Δ.fan d).cones := by
    rw [Δ.face_compat c d h hdc]
    exact ⟨κ.1, ⟨κ.2, hsupp⟩, rfl⟩
  refine ⟨d, h, ⟨τ₀, hτ⟩, hdc, (ConeComplex.map_faceExtend_restrict h hsupp).symm, ?_⟩
  have hpos : ∀ v ∈ κ.1, ∀ r : K.rays c, 0 ≤ v r := by
    intro v hv r
    have h1 : v ∈ (Δ.fan c).support := (Δ.fan c).mem_support.2 ⟨κ.1, κ.2, hv⟩
    rw [Δ.support_eq] at h1
    exact (PointedCone.mem_positive ℝ _).1 h1 r
  obtain ⟨s, hs⟩ := ((Δ.fan c).isToricCone κ.2).fg
  have hsκ : ∀ x ∈ s, x ∈ κ.1 := fun x hx => hs ▸ Submodule.subset_span hx
  let v : K.rays c → ℝ := ∑ x ∈ s, x
  have hv : v ∈ κ.1 := sum_mem hsκ
  refine ⟨LinearMap.funLeft ℝ ℝ (Set.inclusion h) v, ⟨v, hv, rfl⟩, fun r => ?_⟩
  obtain ⟨hrc, w, hw, hw0⟩ : r.1 ∈ T := hdT ▸ r.2
  have hex : ∃ x ∈ s, x ⟨r.1, hrc⟩ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hw0 ?_
    have hle : κ.1 ≤ PointedCone.ofSubmodule
        (LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ => ℝ) ⟨r.1, hrc⟩)) := by
      rw [← hs]
      exact Submodule.span_le.2 fun x hx => hcon x hx
    exact hle hw
  obtain ⟨x, hx, hx0⟩ := hex
  change 0 < (∑ x ∈ s, x) ⟨r.1, hrc⟩
  rw [Finset.sum_apply]
  exact Finset.sum_pos' (fun y hy => hpos y (hsκ y hy) _)
    ⟨x, hx, lt_of_le_of_ne (hpos x (hsκ x hx) _) (Ne.symm hx0)⟩

/-- A cone determines the face of the cell and the interior cone it extends. -/
@[blueprint "interior_face_cone_unique"]
theorem interior_face_cone_unique {α : Sort*}
    (F : ∀ (d : K.Cell) (τ : (Δ.fan d).cones),
      (∃ v ∈ τ.1, ∀ r : K.rays d, 0 < v r) → α)
    {d₁ d₂ : K.Cell} {h₁ : K.rays d₁ ⊆ K.rays c} {h₂ : K.rays d₂ ⊆ K.rays c}
    (hle₁ : K.faceLE d₁ c) (hle₂ : K.faceLE d₂ c) {τ₁ : (Δ.fan d₁).cones}
    {τ₂ : (Δ.fan d₂).cones} (hp₁ : ∃ v ∈ τ₁.1, ∀ r : K.rays d₁, 0 < v r)
    (hp₂ : ∃ v ∈ τ₂.1, ∀ r : K.rays d₂, 0 < v r)
    (h : τ₁.1.map (ConeComplex.faceExtend h₁) = τ₂.1.map (ConeComplex.faceExtend h₂)) :
    F d₁ τ₁ hp₁ = F d₂ τ₂ hp₂ := by
  obtain ⟨-, -, -, -, -, -, hface, -⟩ := PreConeComplex.isRegular_iff.1 K.isRegular
  have hsub : ∀ {d e : K.Cell} (hd : K.rays d ⊆ K.rays c) (he : K.rays e ⊆ K.rays c)
      (τ : PointedCone ℝ (K.rays d → ℝ)) (τ' : PointedCone ℝ (K.rays e → ℝ)),
      (∃ v ∈ τ, ∀ r : K.rays d, 0 < v r) →
      τ.map (ConeComplex.faceExtend hd) = τ'.map (ConeComplex.faceExtend he) →
      K.rays d ⊆ K.rays e := by
    intro d e hd he τ τ' ⟨v, hv, hpos⟩ heq r hr
    have h1 : ConeComplex.faceExtend hd v ∈ τ'.map (ConeComplex.faceExtend he) :=
      heq ▸ ⟨v, hv, rfl⟩
    obtain ⟨w, -, hw⟩ := h1
    by_contra hre
    change ConeComplex.faceExtend he w = ConeComplex.faceExtend hd v at hw
    have h2 := congrFun hw ⟨r, hd hr⟩
    rw [ConeComplex.faceExtend_apply, dite_eq_right hre, ConeComplex.faceExtend_apply, dite_eq_left hr] at h2
    exact (hpos ⟨r, hr⟩).ne h2
  obtain rfl : d₁ = d₂ := (hface c (K.rays d₁) h₁).unique ⟨hle₁, rfl⟩
    ⟨hle₂, Set.Subset.antisymm (hsub h₂ h₁ _ _ hp₂ h.symm) (hsub h₁ h₂ _ _ hp₁ h)⟩
  have hinj : Function.Injective (ConeComplex.faceExtend h₁) :=
    Function.LeftInverse.injective (ConeComplex.funLeft_faceExtend h₁)
  obtain rfl : τ₁ = τ₂ := Subtype.ext (SetLike.ext fun v => by
    constructor
    · intro hv
      obtain ⟨w, hw, hwv⟩ := h.le ⟨v, hv, rfl⟩
      exact hinj hwv ▸ hw
    · intro hv
      obtain ⟨w, hw, hwv⟩ := h.ge ⟨v, hv, rfl⟩
      exact hinj hwv ▸ hw)
  rfl

end HodgeAtoms.ConeComplex.Subdivision
