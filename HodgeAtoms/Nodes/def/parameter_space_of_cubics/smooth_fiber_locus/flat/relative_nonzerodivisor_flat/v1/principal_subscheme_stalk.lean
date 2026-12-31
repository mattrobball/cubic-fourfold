module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Stalk of a locally principal closed subscheme -/

public section

open AlgebraicGeometry CategoryTheory

universe u

@[blueprint "def.parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.principal_subscheme_stalk"]
theorem principalSubschemeStalk {X : Scheme.{u}} (I : X.IdealSheafData)
    (z : I.subscheme) (U : X.affineOpens) (hz : I.subschemeι z ∈ U.1)
    (a : Γ(X, U)) (ha : I.ideal U = Ideal.span {a}) :
    ∃ θ : (X.presheaf.stalk (I.subschemeι z) ⧸
        Ideal.span {X.presheaf.germ U.1 (I.subschemeι z) hz a}) ≃+*
          I.subscheme.presheaf.stalk z,
      θ.toRingHom.comp (Ideal.Quotient.mk _) = (I.subschemeι.stalkMap z).hom ∧
      ∀ (S : Scheme.{u}) (f : X ⟶ S),
        θ.toRingHom.comp ((Ideal.Quotient.mk _).comp
          (f.stalkMap (I.subschemeι z)).hom) =
            ((I.subschemeι ≫ f).stalkMap z).hom := by
  let i := I.subschemeι
  let V : I.subscheme.Opens := i ⁻¹ᵁ U.1
  have hV : IsAffineOpen V := U.2.preimage i
  let p := U.2.primeIdealOf ⟨i z, hz⟩
  let q := hV.primeIdealOf ⟨z, hz⟩
  let g := (i.app U.1).hom
  have hpq : q.asIdeal.comap g = p.asIdeal := by
    have h := IsAffineOpen.comap_primeIdealOf_appLE U.1 U.2 V hV le_rfl hz
    simpa [Scheme.Hom.appLE, g, q, p, V] using congrArg PrimeSpectrum.asIdeal h
  let :=  X.presheaf.algebra_section_stalk ⟨i z, hz⟩
  let :=  I.subscheme.presheaf.algebra_section_stalk ⟨z, (show z ∈ V from hz)⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (i z)) p.asIdeal :=
    U.2.isLocalization_stalk ⟨i z, hz⟩
  have : IsLocalization.AtPrime (I.subscheme.presheaf.stalk z) q.asIdeal :=
    hV.isLocalization_stalk ⟨z, hz⟩
  have hmap : p.asIdeal.primeCompl.map g = q.asIdeal.primeCompl := by
    simpa only [hpq] using
      Ideal.map_primeCompl_comap_of_surjective g (I.subschemeι_app_surjective U) q.asIdeal
  have hstalk : (i.stalkMap z).hom =
      (IsLocalization.map (I.subscheme.presheaf.stalk z) g
        (hmap.symm ▸ p.asIdeal.primeCompl.le_comap_map) :
          X.presheaf.stalk (i z) →+* I.subscheme.presheaf.stalk z) := by
    apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
    ext b
    simp only [RingHom.comp_apply, IsLocalization.map_eq]
    exact i.germ_stalkMap_apply U.1 z hz b
  have hker : RingHom.ker (i.stalkMap z).hom =
      Ideal.span {X.presheaf.germ U.1 (i z) hz a} := by
    rw [hstalk, IsLocalization.ker_map _ g hmap]
    change (RingHom.ker (I.subschemeι.app U.1).hom).map
      (X.presheaf.germ U.1 (i z) hz).hom = _
    rw [I.ker_subschemeι_app U, ha, Ideal.map_span]
    simp only [Set.image_singleton]
  let θ := (Ideal.quotEquivOfEq hker.symm).trans
    ((i.stalkMap z).hom.quotientKerEquivOfSurjective (i.stalkMap_surjective z))
  have hθ : θ.toRingHom.comp (Ideal.Quotient.mk _) = (i.stalkMap z).hom := by
    ext b
    exact RingHom.quotientKerEquivOfSurjective_apply_mk (i.stalkMap_surjective z) b
  refine ⟨θ, hθ, ?_⟩
  intro S f
  rw [← RingHom.comp_assoc, hθ]
  exact congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp i f z).symm
