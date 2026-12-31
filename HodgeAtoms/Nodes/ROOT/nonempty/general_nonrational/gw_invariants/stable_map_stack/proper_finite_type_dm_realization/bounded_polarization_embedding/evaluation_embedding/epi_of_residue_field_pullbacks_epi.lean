module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.ResidueField
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteType
import TauCeti.AlgebraicGeometry.Modules.Stalk.Exact
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Stalk
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import Mathlib.RingTheory.LocalRing.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.evaluation_embedding.epi_of_residue_field_pullbacks_epi.residue_fibre_surjective

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

private theorem surjective_of_lTensor_residueField_surjective {R M N : Type*} [CommRing R]
    [IsLocalRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] (f : M →ₗ[R] N)
    (hf : Function.Surjective (f.lTensor (IsLocalRing.ResidueField R))) :
    Function.Surjective f := by
  rw [← LinearMap.range_eq_top, ← IsLocalRing.map_tensorProduct_mk_eq_top, eq_top_iff]
  rintro t -
  obtain ⟨u, rfl⟩ := hf t
  induction u using TensorProduct.inductionOn with
  | tmul c m =>
    obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective c
    have hr : IsLocalRing.residue R r ⊗ₜ[R] f m =
        r • TensorProduct.mk R (IsLocalRing.ResidueField R) N 1 (f m) := by
      rw [TensorProduct.mk_apply, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]
      rfl
    rw [LinearMap.lTensor_tmul, hr]
    exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (LinearMap.mem_range_self f m))
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb

private theorem finite_stalk_of_isFiniteType {X : Scheme.{u}} (N : X.Modules)
    [N.IsQuasicoherent] [N.IsFiniteType] (x : X) :
    Module.Finite (X.presheaf.stalk x) (N.presheaf.stalk x) := by
  obtain ⟨U, hU, hxU, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  obtain ⟨y, rfl⟩ : ∃ y : U, (y : X) = x := ⟨⟨x, hxU⟩, rfl⟩
  let := X.presheaf.algebra_section_stalk y
  have := hU.isLocalization_stalk y
  have := N.isLocalizedModule_germₗ y hU
  have := Scheme.Modules.finite_sections_of_isAffineOpen N U hU
  exact Module.Finite.of_isLocalizedModule (hU.primeIdealOf y).asIdeal.primeCompl (N.germₗ y)

/-- An epimorphism of quasi-coherent modules with finite-type target is detected after pullback
to the residue field of every point. -/
@[blueprint "epi_of_residue_field_pullbacks_epi"]
theorem epi_of_residueField_pullbacks_epi
    {X : Scheme.{u}} (M N : X.Modules)
    [M.IsQuasicoherent] [N.IsQuasicoherent] [N.IsFiniteType]
    (φ : M ⟶ N)
    (h : ∀ x : X,
      Epi ((Scheme.Modules.pullback (X.fromSpecResidueField x)).map φ)) :
    Epi φ := by
  have hsurj : ∀ x : X, Function.Surjective (φ.stalkₗ x) := fun x => by
    have := finite_stalk_of_isFiniteType N x
    exact surjective_of_lTensor_residueField_surjective _
      (residueField_lTensor_stalkₗ_surjective_of_epi_pullback M N φ x (h x))
  have hz : IsZero (cokernel φ) :=
    (Scheme.Modules.isZero_iff_forall_subsingleton_stalk _).2 fun x =>
      φ.subsingleton_stalk_cokernel_of_surjective_stalkₗ (hsurj x)
  exact Preadditive.epi_of_cokernel_zero (hz.eq_of_tgt _ _)

end HodgeAtoms
