module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_iso

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace HodgeAtoms

universe u

set_option quotPrecheck false in
local notation "kp[" K ", " a ", " U ", " e "]" =>
  RingHom.comp (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE a U ⊤ e))

local notation "pb[" f ", " V ", " T ", " e "]" =>
  CommRingCat.Hom.hom (Scheme.Hom.appLE f V T e)

/-- The pullback along `Spec ψ ≫ fromSpec_V` of a function on `V` is its image under `ψ`. -/
theorem kpoint_specMap_fromSpec {X : Scheme.{u}} {V : X.Opens} (hV : IsAffineOpen V)
    {S : Type u} [CommRing S] (ψ : Γ(X, V) →+* S)
    (e : (⊤ : (Spec (.of S)).Opens) ≤ (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec) ⁻¹ᵁ V)
    (x : Γ(X, V)) :
    (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of S)).hom)
      (pb[Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec, V, ⊤, e] x) = ψ x := by
  have h1 := IsAffineOpen.SpecMap_appLE_fromSpec (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec)
    hV (isAffineOpen_top (Spec (.of S))) e
  rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Category.assoc,
    ← Spec.map_comp] at h1
  have h2 : (Spec.map (CommRingCat.ofHom ψ) ≫ hV.fromSpec).appLE V ⊤ e =
      CommRingCat.ofHom ψ ≫ (Scheme.ΓSpecIso (.of S)).inv :=
    Spec.map_injective ((cancel_mono hV.fromSpec).mp h1)
  have h3 := congrArg (fun φ : Γ(X, V) ⟶ Γ(Spec (.of S), ⊤) => φ.hom x) h2
  have h4 := congrArg (fun φ : CommRingCat.of S ⟶ CommRingCat.of S => φ.hom (ψ x))
    (Scheme.ΓSpecIso (.of S)).inv_hom_id
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_id,
    RingHom.id_apply] at h3 h4
  rw [h3]
  exact h4

variable {X : Scheme.{u}} {K : Type u} [Field K]

/-- A `K`-point which does not vanish at a function lies in the locus where the function is
invertible. -/
theorem kpoint_mem_basicOpen {a : Spec (.of K) ⟶ X} {U : X.Opens} (e : ⊤ ≤ a ⁻¹ᵁ U)
    (f : Γ(X, U)) (hf : kp[K, a, U, e] f ≠ 0) : a (IsLocalRing.closedPoint K) ∈ X.basicOpen f := by
  have hu : IsUnit ((a.appLE U ⊤ e).hom f) := by
    have h1 : (a.appLE U ⊤ e).hom f =
        (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
          (kp[K, a, U, e] f) := by
      have := congrArg (fun φ : Γ(Spec (.of K), ⊤) ⟶ Γ(Spec (.of K), ⊤) =>
        φ.hom ((a.appLE U ⊤ e).hom f)) (Scheme.ΓSpecIso (CommRingCat.of K)).hom_inv_id
      simp at this ⊢
    rw [h1]
    exact (isUnit_iff_ne_zero.mpr hf).map _
  have h2 : (Spec (.of K)).basicOpen ((a.appLE U ⊤ e).hom f) = ⊤ :=
    Scheme.basicOpen_of_isUnit _ hu
  rw [Scheme.basicOpen_appLE] at h2
  have : IsLocalRing.closedPoint K ∈ a ⁻¹ᵁ X.basicOpen f := by
    have h3 : (⊤ : (Spec (.of K)).Opens) ⊓ a ⁻¹ᵁ X.basicOpen f = ⊤ := h2
    have h4 : (⊤ : (Spec (.of K)).Opens) ≤ a ⁻¹ᵁ X.basicOpen f := by
      rw [← h3]
      exact inf_le_right
    exact h4 trivial
  exact this

/-- Two `K`-points of an affine open which pull functions back alike are equal. -/
theorem kpoint_ext {a b : Spec (.of K) ⟶ X} {U : X.Opens} (hU : IsAffineOpen U)
    (ea : ⊤ ≤ a ⁻¹ᵁ U) (eb : ⊤ ≤ b ⁻¹ᵁ U) (h : kp[K, a, U, ea] = kp[K, b, U, eb]) : a = b := by
  refine hom_eq_of_appLE_eq hU a b ea eb ?_
  ext x
  exact (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.injective
    (congrArg (fun φ => φ x) h)

/-- The ring map of a `K`-point is compatible with the pullback along a morphism. -/
theorem kpoint_comp {Y : Scheme.{u}} (g : X ⟶ Y) {V : Y.Opens} {U : X.Opens}
    (hVU : U ≤ g ⁻¹ᵁ V) {a : Spec (.of K) ⟶ X} (e : ⊤ ≤ a ⁻¹ᵁ U)
    (e' : ⊤ ≤ (a ≫ g) ⁻¹ᵁ V) (x : Γ(Y, V)) :
    kp[K, a, U, e] (pb[g, V, U, hVU] x) = kp[K, a ≫ g, V, e'] x := by
  have h := congrArg (fun φ => φ.hom x) (Scheme.Hom.appLE_comp_appLE a g V U ⊤ hVU e)
  have h' := congrArg (fun φ => (CommRingCat.Hom.hom (Scheme.ΓSpecIso (CommRingCat.of K)).hom) φ)
    h
  exact h'

end HodgeAtoms
