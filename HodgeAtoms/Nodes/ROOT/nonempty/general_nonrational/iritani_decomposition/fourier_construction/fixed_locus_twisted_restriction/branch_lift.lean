module

public import TauCeti.AlgebraicGeometry.Morphisms.Etale.FormallyEtale

public section
open CategoryTheory AlgebraicGeometry
namespace HodgeAtoms

/-- A first-order branch through the chosen point lifts uniquely to any étale chart. -/
theorem bigJFixed_branch_lift {R B L : Type} [CommRing R] [CommRing B]
    [AddCommGroup L] [Module R L] [Module (MulOpposite R) L] [IsCentralScalar R L]
    {D : Scheme.{0}} (g : Spec (.of B) ⟶ D) [Etale g] (σ : B →+* R)
    (b : Spec (.of (TrivSqZeroExt R L)) ⟶ D)
    (hb : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R L).toRingHom) ≫ b =
      Spec.map (CommRingCat.ofHom σ) ≫ g) :
    ∃! ρ : B →+* TrivSqZeroExt R L, (∀ z, (ρ z).fst = σ z) ∧
      Spec.map (CommRingCat.ofHom ρ) ≫ g = b := by
  let _ := TauCeti.AlgebraicGeometry.FormallyEtale.of_etale g
  let π := CommRingCat.ofHom (TrivSqZeroExt.fstHom R R L).toRingHom
  let _ : TauCeti.AlgebraicGeometry.IsFirstOrderThickening (Spec.map π) :=
    TauCeti.AlgebraicGeometry.IsFirstOrderThickening.SpecMap_fstHom
  obtain ⟨l, ⟨hl, hlg⟩, hu⟩ :=
    TauCeti.AlgebraicGeometry.FormallyEtale.existsUnique_lift (f := g)
      (Spec.map π) (Spec.map (CommRingCat.ofHom σ)) b hb.symm
  obtain ⟨φ, rfl⟩ := Spec.map_surjective l
  rw [← Spec.map_comp] at hl
  refine ⟨φ.hom, ⟨fun z => DFunLike.congr_fun
    (congrArg CommRingCat.Hom.hom (Spec.map_injective hl)) z, hlg⟩, ?_⟩
  rintro ψ ⟨hψ, hψg⟩
  have he : CommRingCat.ofHom ψ ≫ π = CommRingCat.ofHom σ := by
    ext z
    exact hψ z
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective
    (hu (Spec.map (CommRingCat.ofHom ψ)) ⟨by rw [← Spec.map_comp, he], hψg⟩))

end HodgeAtoms
