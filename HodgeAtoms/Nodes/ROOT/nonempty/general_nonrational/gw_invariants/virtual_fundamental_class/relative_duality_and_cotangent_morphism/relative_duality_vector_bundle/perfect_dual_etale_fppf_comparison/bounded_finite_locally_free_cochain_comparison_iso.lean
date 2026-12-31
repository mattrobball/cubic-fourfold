module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.cochainComparison_isIso_of_flat_kflat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
import TauCeti.Algebra.Homology.Monoidal.KFlat.Basic
import TauCeti.Algebra.Homology.Monoidal.KFlat.Tensor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.KFlat

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The derived-to-degreewise pullback comparison is invertible on a bounded complex whose
terms are finite locally free. -/
@[blueprint "bounded_finite_locally_free_cochain_comparison_iso"]
theorem boundedFiniteLocallyFreeCochainComparisonIso
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    (φ : CategoryTheory.Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (a b : ℤ)
    (hPz : ∀ n : ℤ, (n < a ∨ b < n) → IsZero (P.X n))
    (hPf : ∀ n : ℤ, a ≤ n → n ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X n)) :
    IsIso ((CategoryTheory.Sheaf.ringedToposPullbackCochainComparison R S φ).app P) := by
  have hflat : ∀ n, Flat.{u} R (P.X n) := by
    intro n
    by_cases hn : n < a ∨ b < n
    · exact CategoryTheory.Sheaf.isZero_flat R (P.X n) (hPz n hn)
    · have hna : a ≤ n := by omega
      have hnb : n ≤ b := by omega
      exact CategoryTheory.Sheaf.isFiniteLocallyFree_flat R (P.X n) (hPf n hna hnb)
  have hge : P.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro n hn
    exact hPz n (Or.inl (by omega))
  have hle : P.IsStrictlyLE b := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    exact hPz n (Or.inr (by omega))
  have hfl : ∀ n, PreservesFiniteLimits (MonoidalCategory.tensorLeft (P.X n)) :=
    fun n => (hflat n).1
  letI := hge
  letI := hle
  letI := hfl
  have hPkflat : CochainComplex.IsKFlat P :=
    CochainComplex.isKFlat_of_bounded_flat P a b
  exact CategoryTheory.Sheaf.cochainComparison_isIso_of_flat_kflat
    R S φ P hflat hPkflat

end HodgeAtoms.Stack
