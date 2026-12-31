module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import Hironaka.Manifold.Snc.Spreading
public import Hironaka.Algebra.RegularSmooth.Stalk
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.smooth_cotangent_locally_free.frame_gluing_with_finite_presentation

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace KaehlerDifferential

/-- On an affine open, a basis of ordinary relative Kähler differentials
for the section algebra induced by `f`, with its universal derivation values,
gives the corresponding basis of sections of the project's actual differential
sheaf. The scalar algebra is fixed to the morphism-induced `f.hironaka_sectionsAlgebra U`.
-/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.adapted_coordinates.affine_spread.affine_sheaf_basis_transfer"]
theorem affine_sheaf_basis_transfer
    (Y : Scheme) (f : Y ⟶ Spec (.of ℂ)) (U : Y.Opens) (hU : IsAffineOpen U) :
    letI := f.hironaka_sectionsAlgebra U
    ∀ {ι : Type} [Finite ι] (F : ι → Γ(Y, U))
      (b : Module.Basis ι Γ(Y, U) Ω[Γ(Y, U)⁄ℂ])
      (_hb : ∀ j, b j = D ℂ Γ(Y, U) (F j)),
      ∃ b' : Module.Basis ι Γ(Y, U) Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), U),
        ∀ j, b' j = (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op U) (F j) := by
  classical
  intro ι _ F b hb
  let I : Y.affineOpens := ⟨U, hU⟩
  let := f.hironaka_sectionsAlgebra U
  obtain ⟨e, he, _⟩ := kahler_affine_comparison_natural Y f
  let E : Ω[Γ(Y, U)⁄ℂ] ≃ₗ[Γ(Y, U)] Γ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).relativeDifferentials ℂ), U) :=
    (e I).symm.toLinearEquiv
  refine ⟨b.map E, ?_⟩
  intro j
  rw [Module.Basis.map_apply, hb j]
  change (e I).inv.hom (CommRingCat.KaehlerDifferential.d (F j)) = _
  calc
    _ = (e I).inv.hom ((e I).hom.hom
        ((letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op U) (F j))) :=
      congrArg (e I).inv.hom (he I (F j)).symm
    _ = (letI : (Y).Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩; (Y).universalDerivation ℂ).d (X := op U) (F j) :=
      Iso.hom_inv_id_apply (e I) _

