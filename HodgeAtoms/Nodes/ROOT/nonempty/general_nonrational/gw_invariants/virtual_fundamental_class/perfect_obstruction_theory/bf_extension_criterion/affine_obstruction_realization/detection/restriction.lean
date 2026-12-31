module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.ringed
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.scheme_etale_case_finite_interval_single.direct_image_eval
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.etale_associated_module_functor
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.coefficients
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.affine_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.affine_scheme_base.affine_square

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "O(" X ")" => ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack X)))
local notation "D(" X ")" => schemeStack_isDeligneMumford X
set_option quotPrecheck false in
local notation "A(" R ", " U ", " e ", " M ")" =>
  (SheafOfModules.restrictScalars (structureSheafComparison (schemeStack U)).hom).obj
    ((etaleAssociatedModuleFunctor R U e).obj M)
set_option quotPrecheck false in
local notation "G(" R ", " e ")" =>
  ((Scheme.ΓSpecIso R).symm ≪≫ Scheme.Γ.mapIso (Iso.op e)).commRingCatIsoToRingEquiv

local notation "Φ(" f ", " U ", " T ")" =>
  inducedEtaleRingedToposMorphism (schemeStackMap f) (D(U)) (D(T))

/-- Restriction of scalars on the affine rings computes the étale direct image. -/
theorem affineDirectImage_restrictScalars {T U : Scheme.{u}} (f : T ⟶ U)
    [IsAffine T] [IsAffine U] (R B : CommRingCat.{u}) (eU : U ≅ Spec R) (eT : T ≅ Spec B)
    (ρ : R →+* B) (hρ : ∀ r, G(B, eT) (ρ r) = f.appTop (G(R, eU) r))
    (N : ModuleCat.{u} B) :
    Nonempty (A(R, U, eU, ((ModuleCat.restrictScalars ρ).obj N)) ≅
      (moduleDirectImage (Φ(f, U, T))).obj (A(B, T, eT, N))) := by
  obtain ⟨hN, z, hz⟩ := affineCoefficient_terminal_sections B T eT N
  refine affineDirectImage_iso_of_sections f R eU _ hN ((ModuleCat.restrictScalars ρ).obj N) z ?_
  intro r n
  change z (ρ r • (show N from n)) = _
  rw [hz, hρ]
  rfl

end HodgeAtoms.Stack
