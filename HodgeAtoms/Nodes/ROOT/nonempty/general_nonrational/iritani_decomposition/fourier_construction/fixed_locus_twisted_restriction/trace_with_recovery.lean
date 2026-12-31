module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_restrict.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_on_curve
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

/-- Evaluation at all marked sections using the very same trace identification
as the action on sections. -/
theorem bigJFixed_trace_with_recovery {Y S : Scheme.{0}} {y : Y ⟶ S} [Smooth y]
    {M U B C : StackInGroupoids.{0}} {p : StackInGroupoids.Hom M B}
    {q : StackInGroupoids.Hom C B} {π : StackInGroupoids.Hom U M} {ρ : StackInGroupoids.Hom U C}
    {e : Cell(U, B; π.vcomp p, ρ.vcomp q)} {hM : IsDeligneMumford M} {hB : IsAlgebraicStack B}
    {h : StackInGroupoids.Hom C (schemeStack S)} {F : StackInGroupoids.Hom U (schemeStack Y)}
    {P : RelativeDmCotangentPresentation p} {E : D[M]} {φ : E ⟶ P.cotangentObject hM hB}
    (hU : IsDeligneMumford U) (hπ : IsProperNodalFamily π) (hS : IsAlgebraicStack (schemeStack S))
    (d : StackInGroupoids.Hom B (schemeStack S)) (hd : Nonempty (Cell(C, schemeStack S; q.vcomp d, h)))
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]} (hK : IsBundleComplex K) (φY : K ≅ A.cotangentObject (SDM Y) hS)
    (hC : IsAlgebraicStack C) (eF : Cell(U, schemeStack S; F.vcomp (schemeStackMap y), ρ.vcomp h))
    (Q : RelativeDmCotangentPresentation ρ)
    {tr : SchemeNodalTraceFamily.{0}} (hnorm : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
    {Z : D[U]} (j : Z ≅ (dmStackDerivedPullback F (SDM Y) hU).obj K)
    (δ : Z ⟶ Q.cotangentObject hU hC)
    (hj : j.hom ≫ (dmStackDerivedPullback F (SDM Y) hU).map φY.hom ≫
      (RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val = δ) :
    let c₀ := (RelativeDmCotangentDescent hM hU hB hC p ρ π q e P Q).val
    let traceData := (system.descent π hU hM hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj traceData.line
    let τ := traceData.trace ≫ (etaleDerivedTensorUnitIso M).inv
    let V := (dmStackDerivedPullback F (SDM Y) hU).obj (complexDual K)
    ∀ [_bc : IsIso c₀] [_hp : IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).1 H (P.cotangentObject hM hB))]
      (i : E ≅ (R*(π,hM,hU)).obj (Z ⊗ H)),
      i.hom ≫ universalCotangentMorphismComposite π hU hM Z H (Q.cotangentObject hU hC) (P.cotangentObject hM hB) δ c₀ τ = φ →
      letI := derivedSheafMonoidalClosedData Ret[M]
    letI := derivedSheafMonoidalClosedData Ret[U]
    letI : (ringedToposTotalLeftPullback Ret[M] Ret[U]
      (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π hM hU)
    ∃ Θ : E ≅ complexDual ((R*(π,hM,hU)).obj V),
        Θ.hom = i.hom ≫ (R*(π,hM,hU)).map ((j.hom ≫ pullbackToDual hU (SDM Y) F K) ▷ H) ≫
          traceDualityMorphism (adj(π,hM,hU)) (traceEvalPair V H) τ ∧
      (∃ hχ : IsIso (dualPullback hM hU π ((R*(π,hM,hU)).obj V)),
        pullbackToDual hU (SDM Y) F K ≫ complexDualMap ((adj(π,hM,hU)).counit.app V) ≫
          @inv _ _ _ _ (dualPullback hM hU π ((R*(π,hM,hU)).obj V)) hχ ≫
          (dmStackDerivedPullback π hM hU).map (Θ.inv ≫ φ) =
        (dmStackDerivedPullback F (SDM Y) hU).map φY.hom ≫
          (RelativeDmCotangentDescent (SDM Y) hU hS hC (schemeStackMap y) ρ F h eF A Q).val ≫ inv c₀) ∧
      ∀ (s : StackInGroupoids.Hom M U)
        (c : Cell(M, M; Pseudofunctor.StrongTrans.id M.toSchPseudofunctor, s.vcomp π))
        (r : StackInGroupoids.Hom B C)
        (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
        (a : Cell(M, C; s.vcomp ρ, p.vcomp r))
        (_ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s e ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
        {t : StackInGroupoids.Hom M (schemeStack Y)} (ε : Cell(M, schemeStack Y; s.vcomp F, t))
        (dt : Cell(M, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp d)),
        pullbackToDual hM (SDM Y) t K ≫
            complexDualMap (mapValue hM hU (SDM Y) π F s c ε (complexDual K)) ≫ Θ.inv ≫ φ =
          (dmStackDerivedPullback t (SDM Y) hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) hM hS hB (schemeStackMap y) p t d dt A P).val := by
  intro c₀ traceData H τ V hbc hp i hi
  have hχ := mapDualPullbackIso hU hM hπ F (complexDual_isBundleComplex hK)
  obtain ⟨Θ,hΘ,hrec⟩ := bigJFixed_trace_on_curve hU hM hπ P hB F hK hnorm system hc
    j.symm δ _ (show j.inv ≫ δ = _ from (Iso.inv_comp_eq j).mpr hj.symm) c₀ φ i hi
  refine ⟨Θ, hΘ, ⟨hχ,hrec.trans (Category.assoc _ _ _)⟩, ?_⟩
  obtain ⟨hd⟩ := hd
  have hx := hrec.trans (Category.assoc _ _ _)
  intro s c r' b a₀ ha₀ t ε dt
  have hs₀ := mapDualSectionComparison (e := e) (hM := hM) (hB := hB)
    hU hC hS d hd eF A P Q s c r' b a₀ ha₀ ε dt
  have hr := mapDualRestrict hM hU π F s c ε K (Θ.inv ≫ φ)
  let w := (dmDerivedPullbackCompIso F s (SDM Y) hU hM).symm ≪≫ dmEtaleDerivedTwoMorphism (SDM Y) hM ε
  exact mapDualRecoveredValue (dmStackDerivedPullback F (SDM Y) hU)
    (dmStackDerivedPullback s hU hM) (dmStackDerivedPullback t (SDM Y) hM) w φY.hom
    _ _ _ _ _ hx hr hs₀

end HodgeAtoms.Stack

