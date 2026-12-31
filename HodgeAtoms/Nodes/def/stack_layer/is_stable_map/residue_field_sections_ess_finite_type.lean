module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ResidueField

/-!
# Sections of `Spec κ(x) ⟶ X` over an affine open are essentially of finite type

For a scheme `X`, a point `x` and an affine open `U` of `X`, the ring of sections of
`Spec κ(x)` over the preimage of `U` under `Spec κ(x) ⟶ X` is an essentially finite type
algebra over `Γ(X, U)`: it is `κ(x)` (a quotient of the localization `𝒪_{X,x}` of `Γ(X, U)`)
when `x ∈ U`, and the zero ring otherwise.
-/

@[expose] public section

universe u

open CategoryTheory Opposite CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- For a scheme `Y`, a point `x` and an affine open `U` of `Y`, the sections over `U` of the
canonical morphism `f : Spec κ(x) ⟶ Y` make `Γ(Spec κ(x), f ⁻¹ᵁ U)` an essentially finite type
`Γ(Y, U)`-algebra. -/
@[blueprint "def.stack_layer.is_stable_map.residue_field_sections_ess_finite_type"]
theorem essFiniteType_app_fromSpecResidueField
    {Y : Scheme.{u}} (x : Y) {U : Y.Opens} (hU : IsAffineOpen U) :
    letI := ((Y.fromSpecResidueField x).app U).hom.toAlgebra
    Algebra.EssFiniteType Γ(Y, U)
      Γ(Spec (Y.residueField x), (Y.fromSpecResidueField x) ⁻¹ᵁ U) := by
  set f := Y.fromSpecResidueField x with hf
  letI := (f.app U).hom.toAlgebra
  by_cases hx : x ∈ U
  ·
    letI := (Y.presheaf.algebra_section_stalk ⟨x, hx⟩)
    haveI : IsLocalization.AtPrime (Y.presheaf.stalk x)
        (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
      hU.isLocalization_stalk ⟨x, hx⟩
    have hstalk : Algebra.EssFiniteType Γ(Y, U) (Y.presheaf.stalk x) :=
      Algebra.EssFiniteType.of_isLocalization (Y.presheaf.stalk x)
        (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    letI : Algebra Γ(Y, U) (Y.residueField x) := (Y.evaluation U x hx).hom.toAlgebra
    let ψ : Y.presheaf.stalk x →ₐ[Γ(Y, U)] Y.residueField x :=
      { toFun := (Y.residue x).hom
        map_one' := map_one _
        map_mul' := map_mul _
        map_zero' := map_zero _
        map_add' := map_add _
        commutes' := fun a => by
          change (Y.residue x).hom ((Y.presheaf.germ U x hx).hom a) =
            (Y.evaluation U x hx).hom a
          have h := congr_arg (fun φ : Γ(Y, U) ⟶ Y.residueField x => φ.hom a)
            (Y.germ_residue x hx)
          simpa [CommRingCat.hom_comp, RingHom.comp_apply] using h }
    haveI : Algebra.EssFiniteType Γ(Y, U) (Y.presheaf.stalk x) := hstalk
    have hκ : Algebra.EssFiniteType Γ(Y, U) (Y.residueField x) :=
      Algebra.EssFiniteType.of_surjective ψ (Y.residue_surjective x)
    let eIso : Γ(Spec (Y.residueField x), f ⁻¹ᵁ U) ≅ Y.residueField x :=
      Scheme.residueFieldSectionsIso x hx
    have happ : f.app U ≫ eIso.hom = Y.evaluation U x hx :=
      Scheme.fromSpecResidueField_app_residueFieldSectionsIso_hom x hx
    exact (Algebra.EssFiniteType.iff_of_algEquiv
      (AlgEquiv.ofRingEquiv (e := eIso.commRingCatIsoToRingEquiv) (fun a => by
        change eIso.hom.hom ((f.app U).hom a) = (Y.evaluation U x hx).hom a
        have h := congr_arg (fun φ : Γ(Y, U) ⟶ Y.residueField x => φ.hom a) happ
        simpa [CommRingCat.hom_comp] using h))).mpr hκ
  · have hpre : f ⁻¹ᵁ U = ⊥ := by
      ext y
      rw [SetLike.mem_coe, SetLike.mem_coe, Scheme.Hom.mem_preimage,
        Scheme.fromSpecResidueField_apply, TopologicalSpace.Opens.mem_bot]
      exact ⟨fun h => absurd h hx, fun h => h.elim⟩
    have hsub : Subsingleton Γ(Spec (Y.residueField x), f ⁻¹ᵁ U) :=
      hpre ▸ (inferInstance : Subsingleton Γ(Spec (Y.residueField x), ⊥))
    have : Algebra.FiniteType Γ(Y, U) Γ(Spec (Y.residueField x), f ⁻¹ᵁ U) :=
      Algebra.FiniteType.of_surjective (Algebra.ofId _ _) fun b => ⟨0, hsub.elim _ _⟩
    infer_instance

end HodgeAtoms
