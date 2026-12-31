module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Dualizable
import StacksFrontier.Algebra.Homology.InternalHomComplex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose_single_pairing
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison.api.dmEtaleDerivedTwoMorphism_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.abstract_identity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bundle_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_qcoh
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_le
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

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

local notation "SDM" T:max =>
  algebraicSpace_isDeligneMumford (Spaces.AlgSpace.ofScheme.obj T)

/-- A bundle complex on a Deligne–Mumford stack has a left dual. -/
theorem mapDualBundlePair {Y : StackInGroupoids.{0}}
    {A : D[Y]} (hA : IsBundleComplex A) : ∃ B : D[Y], Nonempty (ExactPairing B A) := by
  obtain ⟨T, hT, ⟨e⟩⟩ := hA
  haveI : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks _
  haveI : T.IsLocallyFree := hT.1
  haveI : T.IsFinitePresentation := hT.2
  have hTdual : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf Ret[Y])
      ((ihom T).obj (𝟙_ (DifferentialStackModules Y))) :=
    SheafOfModules.isFiniteLocallyFree_ihom_unit T
  have hTf := isFiniteLocallyFree_flat Ret[Y] T hT
  have hDf := isFiniteLocallyFree_flat Ret[Y] _ hTdual
  haveI : ExactPairing
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        ((ihom T).obj (𝟙_ (DifferentialStackModules Y))))
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj T) :=
    exactPairing_singleDual_of_isFiniteLocallyFree T hT hTf hDf
  exact ⟨(DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
    ((ihom T).obj (𝟙_ (DifferentialStackModules Y))), ⟨exactPairingCongrRight e⟩⟩

/-- The projection morphism for a bundle complex on a nodal curve and the cotangent complex of its base is invertible. -/
theorem mapDualProjection
    {U M B : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hc : hasAffineNodalSchemeCharts π)
    {p : StackInGroupoids.Hom M B} (P : RelativeDmCotangentPresentation p)
    (hB : IsAlgebraicStack B) {V : D[U]} (hV : IsBundleComplex V) :
    IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 V (P.cotangentObject hM hB)) := by
  obtain ⟨T,hT,⟨e⟩⟩ := hV
  exact nodalBundleProjectionIso π hU hM hc T hT V e _
    ⟨0,relativeDmCotangent_isLE P hM hB⟩ (relativeDmCotangent_cohomology_isQuasicoherent P hM hB)

open CategoryTheory.MonoidalClosed Functor.OplaxMonoidal
set_option quotPrecheck false in
local notation "Dual[" X "]" => (ihom X).obj (𝟙_ _)
set_option quotPrecheck false in
local notation "Eval[" X "]" => (β_ (Dual[X]) X).hom ≫ (ihom.ev X).app (𝟙_ _)
set_option quotPrecheck false in
local notation "contract(" X "," W "," K "," t "," e ")" =>
  ((ρ_ X).inv ≫ X ◁ t ≫ (α_ X W K).inv ≫ (e) ▷ K ≫ (λ_ K).hom)
set_option quotPrecheck false in
local notation "proj(" a "," F "," R "," X "," K ")" =>
  ((a).homEquiv ((R).obj X ⊗ K) (X ⊗ (F).obj K)
    (δ F ((R).obj X) K ≫ tensorHom ((a).counit.app X) (𝟙 ((F).obj K))))

/-- Trace duality and a coefficient identification provide a duality isomorphism which recovers a morphism under the projection formula. -/
theorem mapDualRecoveryIso
    {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
    [SymmetricCategory C] [SymmetricCategory D] [MonoidalClosed C] [MonoidalClosed D]
    {F : C ⥤ D} [F.Braided] {R : D ⥤ C} (a : F ⊣ R)
    {V H A : D} (B : D) [ExactPairing B V] {K : C}
    (tr : R.obj H ⟶ 𝟙_ C) (b : A ⟶ Dual[V]) [IsIso b]
    (s : A ⟶ F.obj K)
    [IsIso (monoidalInternalDualComparison F (R.obj V))]
    [IsIso proj(a,F,R,V,K)] [IsIso proj(a,F,R,H,K)]
    (ht : IsIso (traceDualityMorphism a (traceEvalPair V H) tr)) :
    ∃ l : R.obj (A ⊗ H) ≅ Dual[R.obj V],
    (b ≫ (pre (a.counit.app V)).app (𝟙_ D) ≫
      inv (monoidalInternalDualComparison F (R.obj V)) ≫ F.map l.inv) ≫
      F.map (R.map ((β_ A H).hom ≫ H ◁ s) ≫ inv proj(a,F,R,H,K) ≫
        tr ▷ K ≫ (λ_ K).hom) = s := by
  let l := R.map (b ▷ H) ≫ traceDualityMorphism a (traceEvalPair V H) tr
  have hl : IsIso l := by unfold l; infer_instance
  refine ⟨asIso l,?_⟩
  have h := traceKernel_abstract_identity a B tr (𝟙 _) b s l (by unfold l; rw [(ihom (R.obj V)).map_id, Category.comp_id])
  rw [Category.comp_id] at h
  exact h

/-- Trace duality identifies the obstruction complex with the dual of the direct image of the coefficient. Pulling the obstruction arrow back and composing with the dual counit recovers the original differential. -/
theorem mapDualTraceRecovery
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    {V H A N : D[U]} {K : D[M]} (hV : IsBundleComplex V)
    (b : A ≅ complexDual V) (d : A ⟶ N)
    (c : (dmStackDerivedPullback π hM hU).obj K ⟶ N) [IsIso c]
    (τ : (R*(π,hM,hU)).obj H ⟶ 𝟙_ D[M])
    [hv : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 V K)]
    [hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H K)]
    [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))] :
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI : (ringedToposTotalLeftPullback (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
    IsIso (traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ) →
    ∃ l : (R*(π,hM,hU)).obj (A ⊗ H) ≅ complexDual ((R*(π,hM,hU)).obj V),
      (b.hom ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
        inv (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) ≫
        (dmStackDerivedPullback π hM hU).map l.inv) ≫
          (dmStackDerivedPullback π hM hU).map
            (universalCotangentMorphismComposite π hU hM A H N K d c τ) = d ≫ inv c := by
  let clM := derivedSheafMonoidalClosedData (Ret[M])
  let clU := derivedSheafMonoidalClosedData (Ret[U])
  let L := dmStackDerivedPullback π hM hU
  let R := R*(π,hM,hU)
  let br : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
  let br' : (ringedToposTotalLeftPullback (Ret[M]) (Ret[U]) (inducedEtaleRingedToposMorphism π hM hU)).Braided := br
  intro hi
  obtain ⟨B,⟨pair⟩⟩ := mapDualBundlePair hV
  have hχ' : IsIso (monoidalInternalDualComparison L (R.obj V)) := hχ
  simp only [universalCotangentMorphismComposite_def]
  exact @mapDualRecoveryIso D[M] D[U] _ _ _ _ _ _ clM clU L br R
    (adj(π,hM,hU)) V H A B pair K τ b.hom (Iso.isIso_hom b)
    (d ≫ inv c) hχ' hv hp hi

end HodgeAtoms.Stack
