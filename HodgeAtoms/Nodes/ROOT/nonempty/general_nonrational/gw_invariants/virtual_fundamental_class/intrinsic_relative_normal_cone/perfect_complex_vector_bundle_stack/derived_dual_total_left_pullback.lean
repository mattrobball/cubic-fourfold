module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_dual_of_bounded_finite_locally_free
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed

public noncomputable section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms

universe u

/-- The total left derived pullback commutes with the derived dual on a bounded
complex of finite locally free modules: the pullback of the derived dual is the
derived dual of the pullback. -/
@[blueprint "HodgeAtoms.totalLeftPullback_derivedDual_of_bounded_finite_locally_free"]
theorem totalLeftPullback_derivedDual_of_bounded_finite_locally_free
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (T : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf T))]
    (v : Sheaf.RingedToposMorphism R T)
    (Kc : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ) (a b : ℤ)
    (hK : ∀ i, (i < a ∨ b < i) → Limits.IsZero (Kc.X i))
    (hKfree : ∀ i, a ≤ i → i ≤ b →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (Kc.X i)) :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure T
    letI := derived_symmetric_monoidal_tensor R
    letI := derived_symmetric_monoidal_tensor T
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
      derivedSheafMonoidalClosedData R
    letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))) :=
      derivedSheafMonoidalClosedData T
    Nonempty ((Sheaf.ringedToposTotalLeftPullback R T v).obj
        (((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
          (op (DerivedCategory.Q.obj Kc))) ≅
      ((MonoidalClosed.internalHom.flip).obj (𝟙_ _)).obj
        (op ((Sheaf.ringedToposTotalLeftPullback R T v).obj
          (DerivedCategory.Q.obj Kc)))) := by
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure T
  letI := derived_symmetric_monoidal_tensor R
  letI := derived_symmetric_monoidal_tensor T
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf R))) :=
    derivedSheafMonoidalClosedData R
  letI : MonoidalClosed (DerivedCategory (SheafOfModules.{u} (ringCatSheaf T))) :=
    derivedSheafMonoidalClosedData T
  let L := Sheaf.ringedToposTotalLeftPullback R T v
  letI : L.Braided := Sheaf.pullback_symmetric_monoidal R T v
  letI : ExactPairing (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op Kc)))
      (DerivedCategory.Q.obj Kc) :=
    Classical.choice (derivedQ_exactPairing_of_bounded_finite_locally_free R Kc a b hK hKfree)
  let f := monoidalInternalDualComparison L (DerivedCategory.Q.obj Kc)
  have hf : IsIso f := by
    change IsIso (monoidalInternalDualComparison L (DerivedCategory.Q.obj Kc))
    letI := L.ihomComparison_isIso_of_exactPairing
      (DerivedCategory.Q.obj ((sheafCochainDual R).obj (op Kc)))
      (DerivedCategory.Q.obj Kc)
    unfold monoidalInternalDualComparison
    infer_instance
  haveI := hf
  exact ⟨@asIso _ _ _ _ f hf⟩

end HodgeAtoms
