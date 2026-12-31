module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_cotangent_weight
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.normalization_lift»

public section
open CategoryTheory AlgebraicGeometry Limits HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
namespace HodgeAtoms

/-- A pointed automorphism preserving a component lifts to its normalization
and preserves all the special points there. -/
theorem bigJFixed_special_lift {S Y : Scheme.{0}} (sY : Y ⟶ S)
    {K : Type} [Field K] [IsAlgClosed K] (k : Spec (.of K) ⟶ S) (n : ℕ)
    (ξ : MarkedMapObject sY k n) {E : Set ξ.of.obj.curve.total} (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total) :
    let C := ξ.of.obj.curve
    let f := C.total.fromSpecResidueField hE.1.genericPoint
    let ν := f.fromNormalization
    let W : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
      ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
    ∀ φ : Aut C.total, φ.asIso.hom '' E = E →
      φ.asIso.hom ≫ C.toBase = C.toBase →
      (∀ j, C.marking j ≫ φ.asIso.hom = C.marking j) →
      ∃ L : f.normalization ≅ f.normalization,
        L.hom ≫ ν = ν ≫ φ.asIso.hom ∧ ∀ x ∈ W, L.hom x ∈ W := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let W : Set f.normalization := {x | ν x ∉ C.toBase.smoothLocus ∨
    ∃ j : Fin n, ν x ∈ Set.range (C.marking j)}
  refine fun φ hE_eq hbase hmark => ?_
  have hgenE : IsGenericPoint hE.1.genericPoint E :=
    hE.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents E hE)
  have hgen_img : IsGenericPoint (φ.asIso.hom hE.1.genericPoint) E := by
    have h1 := IsGenericPoint.image hgenE φ.asIso.hom.continuous
    rwa [hE_eq, (isClosed_of_mem_irreducibleComponents E hE).closure_eq] at h1
  have hfixη : φ.asIso.hom hE.1.genericPoint = hE.1.genericPoint :=
    IsGenericPoint.eq hgen_img hgenE
  obtain ⟨L, hL⟩ := exists_normalizationIso_fromSpecResidueField_of_hom_apply_eq
    hE.1.genericPoint φ.asIso hfixη
  refine ⟨L, hL, ?_⟩
  intro x hx
  have hνL : ν (L.hom x) = φ.asIso.hom (ν x) := by
    change (L.hom ≫ ν) x = (ν ≫ φ.asIso.hom) x
    rw [hL]
  rcases hx with hsm | ⟨j, a, ha⟩
  · left
    change ν (L.hom x) ∉ C.toBase.smoothLocus
    rw [hνL]
    intro hmem
    apply hsm
    have hpre : φ.asIso.hom ⁻¹' (C.toBase.smoothLocus : Set C.total) =
        (C.toBase.smoothLocus : Set C.total) := by
      have hsm_eq : ∀ {g₁ g₂ : C.total ⟶ Spec (.of K)}
          [LocallyOfFinitePresentation g₁] [LocallyOfFinitePresentation g₂],
          g₁ = g₂ → g₁.smoothLocus = g₂.smoothLocus := by
        rintro g _ _ _ rfl; rfl
      have h := (Scheme.Hom.preimage_smoothLocus_eq φ.asIso.hom C.toBase).trans (hsm_eq hbase)
      exact congrArg SetLike.coe h
    have hx' : ν x ∈ φ.asIso.hom ⁻¹' (C.toBase.smoothLocus : Set C.total) := hmem
    rwa [hpre] at hx'
  · right
    refine ⟨j, a, ?_⟩
    change C.marking j a = ν (L.hom x)
    rw [hνL, ← ha]
    change C.marking j a = (C.marking j ≫ φ.asIso.hom) a
    rw [hmark j]

end HodgeAtoms
