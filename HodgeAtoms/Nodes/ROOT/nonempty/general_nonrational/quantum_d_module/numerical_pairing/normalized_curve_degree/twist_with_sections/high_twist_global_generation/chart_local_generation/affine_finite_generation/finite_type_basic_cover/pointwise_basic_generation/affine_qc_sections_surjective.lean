module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation.affine_qc_sections_surjective.affine_global_sections_surjective
public import Mathlib.AlgebraicGeometry.Modules.Tilde

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation.affine_qc_sections_surjective"]
theorem affine_qc_sections_surjective
    (A : CommRingCat.{u}) (G H : (Spec A).Modules)
    [G.IsQuasicoherent] [H.IsQuasicoherent] (α : G ⟶ H)
    (hα : ∀ p : Spec A,
      Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p).map α.mapPresheaf))
    (f : A) :
    Function.Surjective (α.app (PrimeSpectrum.basicOpen f)) := by
  -- View D(f) as the affine scheme Spec(A_f) via the localization open immersion.
  let j : Spec (.of (Localization.Away f)) ⟶ Spec A :=
    Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away f)))
  let α' : G.restrict j ⟶ H.restrict j := (restrictFunctor j).map α
  have hα' : ∀ x : Spec (.of (Localization.Away f)),
      Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α'.mapPresheaf) := by
    intro x
    let η := restrictStalkNatIso (f := j) x
    let sα := (toPresheaf (Spec A) ⋙ TopCat.Presheaf.stalkFunctor _ (j x)).map α
    let sα' :=
      (restrictFunctor j ⋙ toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor _ x).map α
    have horig : Function.Surjective (sα : _ → _) := hα (j x)
    have hcomp : Function.Surjective (η.hom.app G ≫ sα : _ → _) := by
      change Function.Surjective (sα ∘ η.hom.app G)
      exact horig.comp (ConcreteCategory.bijective_of_isIso (η.hom.app G)).2
    have hcomp' : Function.Surjective (sα' ≫ η.hom.app H : _ → _) := by
      rw [η.hom.naturality α]
      exact hcomp
    exact Function.Surjective.of_comp_left hcomp'
      (ConcreteCategory.bijective_of_isIso (η.hom.app H)).1
  have hsurj :=
    affine_global_sections_surjective (.of (Localization.Away f))
      (G.restrict j) (H.restrict j) α' hα'
  have hU : j ''ᵁ ⊤ = PrimeSpectrum.basicOpen f := by
    rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_localizationAway]
  change Function.Surjective (α.app (j ''ᵁ ⊤)) at hsurj
  exact hU ▸ hsurj

end HodgeAtoms
