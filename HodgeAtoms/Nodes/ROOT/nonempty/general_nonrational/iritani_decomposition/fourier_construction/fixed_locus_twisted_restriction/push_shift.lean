module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.piece_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.two_shift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_shift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import StacksFrontier.AlgebraicGeometry.DeRham.RelativePoincareDuality.DeRhamTrace.GradedPushforwardCompShift

public section
open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
local notation "R*(" f "," hS "," hX ")" =>
  unboundedTotalDirectImage (inducedEtaleRingedToposMorphism f hS hX)
local notation "adj(" f "," hS "," hX ")" =>
  DerivedPullbackDirectImageAdjunctionData.derivedAdj (derivedPullbackDirectImageAdjunction _ _
    (inducedEtaleRingedToposMorphism f hS hX))

/-- The direct image comparison over the curve base respects the shifts
used in the pushed normalization triangle. -/
theorem bigJFixed_push_shift {M U : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U M) (k : StackInGroupoids.Hom U U)
    (c : Cell(U, M; π, k.vcomp π)) :
    letI := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism π hM hU)
    letI := unboundedTotalDirectImageCommShift (inducedEtaleRingedToposMorphism k hU hU)
    let e := dmEtaleDerivedTwoMorphism hM hU c ≪≫ dmDerivedPullbackCompIso π k hM hU hU
    NatTrans.CommShift
      ((((adj(π,hM,hU)).comp (adj(k,hU,hU))).ofNatIsoLeft e.symm).rightAdjointUniq
        (adj(π,hM,hU))).hom ℤ := by
  intro e
  let f := inducedEtaleRingedToposMorphism π hM hU
  let g := inducedEtaleRingedToposMorphism k hU hU
  let l := inducedEtaleRingedToposMorphism (k.vcomp π) hM hU
  let := unboundedTotalDirectImageCommShift f
  let := unboundedTotalDirectImageCommShift g
  let := unboundedTotalDirectImageCommShift l
  let := unboundedTotalDirectImageCommShift (f.comp g)
  let : (dmStackDerivedPullback (π) hM hU).CommShift ℤ := (adj(π,hM,hU)).leftAdjointCommShift ℤ
  let : (dmStackDerivedPullback (k) hU hU).CommShift ℤ := (adj(k,hU,hU)).leftAdjointCommShift ℤ
  let : (dmStackDerivedPullback (k.vcomp π) hM hU).CommShift ℤ := (adj(k.vcomp π,hM,hU)).leftAdjointCommShift ℤ
  let := (derivedPullbackDirectImageAdjunction _ _ (f.comp g)).derivedAdj.leftAdjointCommShift ℤ
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ f).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ g).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ l).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ l).choose_spec.2
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose
  let := (modulePullback_preserves_kflat_and_quasi_iso _ _ (f.comp g)).choose_spec.2
  have h : NatTrans.CommShift e.hom ℤ := by
    dsimp only [e]
    rw [dmEtaleDerivedTwoMorphism_eq,dmDerivedPullbackCompIso_eq]
    let : (ringedToposTotalLeftPullback _ _ f).CommShift ℤ :=
      (adj(π,hM,hU)).leftAdjointCommShift ℤ
    let : (ringedToposTotalLeftPullback _ _ g).CommShift ℤ :=
      (adj(k,hU,hU)).leftAdjointCommShift ℤ
    let : (ringedToposTotalLeftPullback _ _ l).CommShift ℤ :=
      (adj(k.vcomp π,hM,hU)).leftAdjointCommShift ℤ
    let : (ringedToposTotalLeftPullback _ _ (f.comp g)).CommShift ℤ :=
      (derivedPullbackDirectImageAdjunction _ _ (f.comp g)).derivedAdj.leftAdjointCommShift ℤ
    have h₁ := bigJFixed_two_shift (etaleRingedToposTwoCellIso hM hU c)
    have h₂ := bigJFixed_two_shift (etaleRingedToposCompositionIso π k hM hU hU)
    have h₃ := bigJFixed_pull_shift f g
    dsimp only at h₁ h₂ h₃
    exact @NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ (_) (_) (_) h₁
      (@NatTrans.CommShift.comp _ _ _ _ _ _ _ _ _ _ _ _ _ (_) (_) (_) h₂ h₃)
  let A : dmStackDerivedPullback π hM hU ⊣ R*(π,hM,hU) := adj(π,hM,hU)
  let K : dmStackDerivedPullback k hU hU ⊣ R*(k,hU,hU) := adj(k,hU,hU)
  have ha : A.CommShift ℤ := (adj(π,hM,hU)).commShift_of_rightAdjoint ℤ
  have hk : K.CommShift ℤ := (adj(k,hU,hU)).commShift_of_rightAdjoint ℤ
  exact Stacks.CategoryTheory.Adjunction.commShift_rightAdjointUniq_ofNatIsoLeft
    (A.comp K) A e.symm

end HodgeAtoms.Stack
