module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_arrow
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_curve
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_dual_restrict.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_on_curve
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.trace_with_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_recovery
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_baseChange
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_obstruction_complex_with.api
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

/-- The given marked obstruction source, with its specified resolution
and coefficient isomorphisms, yields the evaluation identity at each mark. -/
theorem bigJFixed_marked_with_recovery
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    (baseDim : ℤ) (M : StackOver S)
    {B C U : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom M.X B) (q : StackInGroupoids.Hom C B)
    (π : StackInGroupoids.Hom U M.X) (ρ : StackInGroupoids.Hom U C)
    (eComm : Cell(U, B; π.vcomp p, ρ.vcomp q))
    {isTargetLift : StackInGroupoids.Hom C (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D : StableMapRelativePOTData (U := U) y baseDim M p q π ρ eComm isTargetLift)
    (hπ : IsProperNodalFamily π)
    (A : RelativeDmCotangentPresentation (schemeStackMap y))
    {K : D[schemeStack Y]} (hK : IsBundleComplex K)
    (φY : K ≅ A.cotangentObject (SDM Y) (SDM S).isAlgebraicStack)
    {Z : D[U]} (j : Z ≅ (dmStackDerivedPullback D.F (SDM Y) D.hU).obj K) :
    let Q := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ) D.hU D.hC D.a'
    let c₀ := (RelativeDmCotangentDescent D.hM D.hU D.hB D.hC p ρ π q eComm D.pot.presentation Q).val
    let traceData := (D.system.descent π D.hU D.hM D.hc).data
    let H := (DerivedCategory.singleFunctor (DifferentialStackModules U) (-1)).obj traceData.line
    let τ := traceData.trace ≫ (etaleDerivedTensorUnitIso M.X).inv
    let V := (dmStackDerivedPullback D.F (SDM Y) D.hU).obj (complexDual K)
    ∀ (δ : Z ⟶ Q.cotangentObject D.hU D.hC)
      (ψ : (R*(π,D.hM,D.hU)).obj (Z ⊗ H) ⟶ D.pot.presentation.cotangentObject D.hM D.hB)
      (i : DerivedCategory.Q.obj D.pot.resolution ≅ (R*(π,D.hM,D.hU)).obj (Z ⊗ H)),
      j.hom ≫ (dmStackDerivedPullback D.F (SDM Y) D.hU).map φY.hom ≫
        (RelativeDmCotangentDescent (SDM Y) D.hU (SDM S).isAlgebraicStack D.hC
          (schemeStackMap y) ρ D.F D.h D.eF A Q).val = δ →
      i.hom ≫ ψ = D.pot.morphism →
      UniversalCotangentMorphismBaseChange π D.hU D.hM p q ρ eComm D.hB D.hC
        D.pot.presentation Q D.system D.hc Z δ c₀ ψ →
      letI := derivedSheafMonoidalClosedData Ret[M.X]
    letI := derivedSheafMonoidalClosedData Ret[U]
    letI : (ringedToposTotalLeftPullback Ret[M.X] Ret[U]
      (inducedEtaleRingedToposMorphism π D.hM D.hU)).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism π D.hM D.hU)
    ∃ Θ : DerivedCategory.Q.obj D.pot.resolution ≅ complexDual ((R*(π,D.hM,D.hU)).obj V),
        Θ.hom = i.hom ≫ (R*(π,D.hM,D.hU)).map ((j.hom ≫ pullbackToDual D.hU (SDM Y) D.F K) ▷ H) ≫
          traceDualityMorphism (adj(π,D.hM,D.hU)) (traceEvalPair V H) τ ∧
      bigJFixed_curve_recovery D A φY Θ ∧
      ∀ (s : StackInGroupoids.Hom M.X U)
        (c : Cell(M.X, M.X; Pseudofunctor.StrongTrans.id M.X.toSchPseudofunctor, s.vcomp π))
        (r : StackInGroupoids.Hom B C)
        (b : Cell(B, B; Pseudofunctor.StrongTrans.id B.toSchPseudofunctor, r.vcomp q))
        (a : Cell(M.X, C; s.vcomp ρ, p.vcomp r))
        (_ha : Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) c p ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) s π p ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) s eComm ≪≫
          (Bicategory.associator (B := SchPseudofunctor.{0}) s ρ q).symm ≪≫
          Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) a q ≪≫
          Bicategory.associator (B := SchPseudofunctor.{0}) p r q =
          Bicategory.leftUnitor (B := SchPseudofunctor.{0}) p ≪≫
          (Bicategory.rightUnitor (B := SchPseudofunctor.{0}) p).symm ≪≫
          Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) p b)
        {t : StackInGroupoids.Hom M.X (schemeStack Y)} (ε : Cell(M.X, schemeStack Y; s.vcomp D.F, t))
        (dt : Cell(M.X, schemeStack S; t.vcomp (schemeStackMap y), p.vcomp D.b)),
        pullbackToDual D.hM (SDM Y) t K ≫
            complexDualMap (mapValue D.hM D.hU (SDM Y) π D.F s c ε (complexDual K)) ≫ Θ.inv ≫ D.pot.morphism =
          (dmStackDerivedPullback t (SDM Y) D.hM).map φY.hom ≫
            (RelativeDmCotangentDescent (SDM Y) D.hM (SDM S).isAlgebraicStack D.hB (schemeStackMap y) p t D.b dt A D.pot.presentation).val := by
  intro Q c₀ traceData H τ V δ ψ i hj hi hψ
  have hObs := (stableMapObstructionComplexWith_iff y p q π ρ eComm
    D.hM D.hU D.hB D.hC D.hρ D.h D.F D.eF D.system D.hc _ _).mp D.valid.2.2.2.2.2
  obtain ⟨hbc, hproj, hp, _⟩ := hObs.2.2.2
  have hc : IsIso c₀ := by unfold c₀; rw [hp]; exact hbc
  have ht : IsIso ((canonicalProjectionMorphism Ret[M.X] Ret[U]
      (inducedEtaleRingedToposMorphism π D.hM D.hU)).1 H
        (D.pot.presentation.cotangentObject D.hM D.hB)) := by rw [hp]; exact hproj
  have hm := bigJFixed_identity_baseChange π D.hU D.hM p q ρ eComm D.hB D.hC
    D.pot.presentation Q D.system D.hc Z δ c₀ ψ hψ
  obtain ⟨Θ,hΘ,⟨hχ,hr⟩,marks⟩ := bigJFixed_trace_with_recovery (φ := D.pot.morphism) D.hU hπ (SDM S).isAlgebraicStack
    D.b D.valid.2.1 A hK φY D.hC D.eF Q D.valid.2.2.2.1 D.system D.hc j δ hj i
    ((congrArg (i.hom ≫ ·) hm.symm).trans hi)
  exact ⟨Θ,hΘ,(bigJFixed_curve_recovery_iff ..).mpr ⟨hc,hχ,hr⟩,marks⟩
end HodgeAtoms.Stack

