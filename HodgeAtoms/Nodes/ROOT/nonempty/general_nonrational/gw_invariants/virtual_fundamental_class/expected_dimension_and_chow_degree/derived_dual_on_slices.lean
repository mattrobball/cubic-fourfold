module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.monoidal_internal_dual_comparison_comp

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.slice_transition_morphisms.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.derived_slice_dual_comparison_is_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.ringed_topos_derived_pullback_square_monoidal

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.derived_slice_conservativity

public section

open CategoryTheory MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A ringed pullback inducing derived equivalences on corresponding slices
preserves arbitrary internal duals. -/
theorem derivedDualComparison_of_sliceEquivalences
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ x, (J.over x).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ x, (K.over x).HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [∀ x, HasWeakSheafify (J.over x) AddCommGrpCat.{u}]
    [∀ x, (J.over x).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ x, HasWeakSheafify (K.over x) AddCommGrpCat.{u}]
    [∀ x, (K.over x).WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    [∀ x, HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (R.over x)))]
    [∀ x, HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf (S.over x)))]
    (r : D ⥤ C)
    (φ : Sheaf.RingedToposMorphism R S)
    (squares : ∀ y : D, ∃ ψ : Sheaf.RingedToposMorphism (R.over (r.obj y)) (S.over y),
      (Sheaf.ringedToposTotalLeftPullback _ _ ψ).IsEquivalence ∧
      Nonempty (Sheaf.RingedToposMorphism.Iso (φ.comp (sliceProjectionStd S y))
        ((sliceProjectionStd R (r.obj y)).comp ψ))) :
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := derived_symmetric_monoidal_tensor R
    letI := derived_symmetric_monoidal_tensor S
    letI := derivedSheafMonoidalClosedData R
    letI := derivedSheafMonoidalClosedData S
    let F := Sheaf.ringedToposTotalLeftPullback R S φ
    letI : F.Braided := Sheaf.pullback_symmetric_monoidal R S φ
    ∀ P, IsIso (monoidalInternalDualComparison F P) := by
  intro F P
  let := derived_monoidal_structure R
  let := derived_monoidal_structure S
  let := derived_symmetric_monoidal_tensor R
  let := derived_symmetric_monoidal_tensor S
  let := derivedSheafMonoidalClosedData R
  let := derivedSheafMonoidalClosedData S
  let : F.Braided := Sheaf.pullback_symmetric_monoidal R S φ
  apply isIso_of_sliceProjectionStd_map S
  intro y
  let x := r.obj y
  obtain ⟨ψ, hE, ⟨sq⟩⟩ := squares y
  let := derived_monoidal_structure (R.over x)
  let := derived_monoidal_structure (S.over y)
  let := derived_symmetric_monoidal_tensor (R.over x)
  let := derived_symmetric_monoidal_tensor (S.over y)
  let := derivedSheafMonoidalClosedData (R.over x)
  let := derivedSheafMonoidalClosedData (S.over y)
  let p := sliceProjectionStd R x
  let q := sliceProjectionStd S y
  let G := Sheaf.ringedToposTotalLeftPullback R (R.over x) p
  let H := Sheaf.ringedToposTotalLeftPullback S (S.over y) q
  let E := Sheaf.ringedToposTotalLeftPullback (R.over x) (S.over y) ψ
  let : G.Braided := Sheaf.pullback_symmetric_monoidal _ _ p
  let : H.Braided := Sheaf.pullback_symmetric_monoidal _ _ q
  let : E.Braided := Sheaf.pullback_symmetric_monoidal _ _ ψ
  let a : G ⋙ E ≅ F ⋙ H := ringedToposDerivedPullbackSquareIso φ ψ p q sq
  have : NatTrans.IsMonoidal a.hom :=
    ringedToposDerivedPullbackSquareIso_isMonoidal φ ψ p q sq
  have hG : IsIso (monoidalInternalDualComparison G P) :=
    derivedSliceDualComparison_isIso x R p (eqToIso (sliceProjectionStd_geometric_L R x))
      (sliceProjectionStd_struct_underlying R x) P
  have hH : IsIso (monoidalInternalDualComparison H (F.obj P)) :=
    derivedSliceDualComparison_isIso y S q (eqToIso (sliceProjectionStd_geometric_L S y))
      (sliceProjectionStd_struct_underlying S y) (F.obj P)
  have hFH : IsIso (monoidalInternalDualComparison (F ⋙ H) P) :=
    isIso_monoidalInternalDualComparison_comp_of_equivalence (F := G) (G := E) a P hG
  have : NatTrans.IsMonoidal (Iso.refl F).hom := inferInstanceAs (NatTrans.IsMonoidal (𝟙 F))
  rw [(monoidalInternalDualCoherence F F H P P (𝟙 P) (Iso.refl F)).2.2.1] at hFH
  exact IsIso.of_isIso_comp_right (H.map (monoidalInternalDualComparison F P))
    (monoidalInternalDualComparison H (F.obj P))

end HodgeAtoms.Stack
