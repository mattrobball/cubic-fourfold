module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_smooth

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_apply
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_recovery
public section

set_option autoImplicit false
set_option cleanup.letToHave false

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

/-- The duality computed from a specified coefficient isomorphism and the
trace recovers the obstruction arrow on the universal curve. -/
theorem bigJFixed_trace_on_curve
    {Y : Scheme.{0}} {U M B : StackInGroupoids.{0}} {π : StackInGroupoids.Hom U M}
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M) (hπ : IsProperNodalFamily π)
    {p : StackInGroupoids.Hom M B} (P : RelativeDmCotangentPresentation p) (hB : IsAlgebraicStack B)
    (F : StackInGroupoids.Hom U (schemeStack Y)) {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    {tr : SchemeNodalTraceFamily.{0}} (hnorm : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
    {A N : D[U]} (j : (dmStackDerivedPullback F (SDM Y) hU).obj K ≅ A) (d : A ⟶ N)
    (g : (dmStackDerivedPullback F (SDM Y) hU).obj K ⟶ N) (hj : j.hom ≫ d = g)
    (c : (dmStackDerivedPullback π hM hU).obj (P.cotangentObject hM hB) ⟶ N) [IsIso c]
    {E : D[M]} (φ : E ⟶ P.cotangentObject hM hB) :
    let traceData := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj traceData.line
    let τ := traceData.trace ≫ (etaleDerivedTensorUnitIso M).inv
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    ∀ [_hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (P.cotangentObject hM hB))]
      [hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V))]
      (i : E ≅ (R*(π,hM,hU)).obj (A ⊗ H)),
      i.hom ≫ universalCotangentMorphismComposite π hU hM A H N (P.cotangentObject hM hB) d c τ = φ →
      letI := derivedSheafMonoidalClosedData Ret[M]
    letI := derivedSheafMonoidalClosedData Ret[U]
    letI : (ringedToposTotalLeftPullback Ret[M] Ret[U]
      (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
    ∃ Θ : E ≅ complexDual ((R*(π,hM,hU)).obj V),
        Θ.hom = i.hom ≫ (R*(π,hM,hU)).map ((j.inv ≫ pullbackToDual hU (SDM Y) F K) ▷ H) ≫
          traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ ∧
        pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
          @inv _ _ _ _ (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) hχ ≫
          (dmStackDerivedPullback π hM hU).map (Θ.inv ≫ φ) = g ≫ inv c := by
  intro traceData H τ V hp hχ i hi
  have hV : IsBundleComplex V := mapDualPulledBundle hU F (complexDual_isBundleComplex hK)
  obtain ⟨T,hT,⟨eT⟩⟩ := hV
  have hv := mapDualProjection π hU hM hc P hB (V := V) ⟨T,hT,⟨eT⟩⟩
  have hb := pullbackToDual_isIso hU (SDM Y) F hK
  let b := asIso (pullbackToDual hU (SDM Y) F K)
  obtain ⟨uc,mc,ud,md,proper,flat,fp,charts⟩ := hπ
  have hd := exists_dual_traceDuality_isIso π hU hM uc mc ud md proper flat fp charts tr hnorm system hc hT eT
  obtain ⟨l,hl0,hl⟩ := bigJFixed_trace_recovery π hU hM (V := V) (H := H) ⟨T,hT,⟨eT⟩⟩
    (j.symm ≪≫ b) d c τ hd
  refine ⟨i ≪≫ l, ?_, mapDualTransportEquation (dmStackDerivedPullback π hM hU) i l φ _ hi j b
    (complexDualMap ((adj(π,hM,hU)).counit.app V)) (@inv _ _ _ _ (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) hχ)
    d g hj (inv c) hl⟩
  exact congrArg (i.hom ≫ ·) hl0

end HodgeAtoms.Stack
