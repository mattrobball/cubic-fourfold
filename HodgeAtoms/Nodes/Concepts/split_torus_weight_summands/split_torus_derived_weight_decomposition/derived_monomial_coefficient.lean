module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

open scoped Classical in
/-- The derived coefficient of an individual monomial action is the Kronecker delta. -/
theorem derivedMonomial_coefficient {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hK : IsDmSmallQcoh hY K)
    (ψ χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    da.homEquiv K (Ld.obj K)
        (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y ψ) (Ld.obj K)) ≫
      (splitTorusDerivedProjectionIso r Y hY K hK).hom ≫
      (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
          (groupAlgebraCoordProj Y.X r χ) ≫
        (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X).inv)) ≫ (ρ_ K).hom =
        if ψ = χ then 𝟙 K else 0 := by
  dsimp only
  classical
  obtain ⟨hc⟩ := derivedSheafMonoidalClosed (structureSheafCommRing Y.X.toSchPseudofunctor)
  let := hc
  have : (tensorLeft K).IsLeftAdjoint := (ihom.adjunction K).isLeftAdjoint
  have hcoord : ∀ m n : TauCeti.SplitTorus.characterGroup (Fin r),
      groupAlgebraCoordIncl Y.X r m ≫ groupAlgebraCoordProj Y.X r n =
        if m = n then 𝟙 _ else 0 := by
    intro m n
    rw [groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def, Sigma.ι_π]
    simp
  have h := tensorUnitFamily_retraction
    (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0) K
    (groupAlgebraCoordIncl Y.X r) (groupAlgebraCoordProj Y.X r) hcoord
    (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X) ψ χ
  have hm := inc_comp_splitTorusDerivedProjectionIso_inv r Y hY K hK ψ
  dsimp only at hm
  rw [← hm, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
  exact (Category.assoc _ _ _).symm.trans h

end HodgeAtoms
