module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.unit_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.derivedProjectionIso_inv.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.canonical_projection_morphism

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
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor flatCochainLocalization

/-- The `χ`-th inclusion into the group algebra, followed by the inverse derived projection-formula
isomorphism, is the adjoint of multiplication by the monomial `χ` on the derived pullback. -/
theorem inc_comp_splitTorusDerivedProjectionIso_inv {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X))
    (hK : IsDmSmallQcoh hY K)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing P.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let Ld := Sheaf.ringedToposTotalLeftPullback RX RP φ
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φ).derivedAdj
    (ρ_ K).inv ≫ (K ◁ ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X).hom ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
            (groupAlgebraCoordIncl Y.X r χ))) ≫
        (splitTorusDerivedProjectionIso r Y hY K hK).inv =
      da.homEquiv K (Ld.obj K)
        (derivedUnitAction (Z := P) (splitTorusMonomialMultiplication Y χ) (Ld.obj K)) := by
  intro T P hP p RX RP φ Ld da
  letI : Ld.Braided := Sheaf.pullback_symmetric_monoidal RX RP φ
  let pf := splitTorusProjectionFormula r Y hY
  let uY := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X
  let uP := HodgeAtoms.Stack.etaleDerivedTensorUnitIso P
  let Rφ := unboundedTotalDirectImage φ
  let A' := (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).obj
    (groupAlgebraSheaf Y.X r)
  let unitU := 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules P))
  let cpm := Sheaf.canonicalProjectionMorphism RX RP φ
  let jχ : 𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Y.X)) ⟶ A' :=
    uY.hom ≫ (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
      (groupAlgebraCoordIncl Y.X r χ)
  let d : Ld.obj (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Y.X))) ⟶ unitU :=
    (Functor.Monoidal.εIso Ld).inv ≫ uP.hom ≫
      (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map
        (splitTorusMonomialMultiplication Y χ) ≫ uP.inv
  have hInv : (splitTorusDerivedProjectionIso r Y hY K hK).inv =
      (((β_ A' K).inv ≫ (pf.derivedDirectImageUnitIso.inv ⊗ₘ 𝟙 K)) ≫
          cpm.1 unitU K) ≫
        Rφ.map (λ_ (Ld.obj K)).hom := by
    rw [splitTorusDerivedProjectionIso_eq r Y hY K hK]
    exact StackProjectionFormulaData.derivedProjectionIso_inv pf K hK
  have hL : (ρ_ K).inv ≫ (K ◁ jχ) ≫ (β_ A' K).inv = (λ_ K).inv ≫ (jχ ▷ K) := by
    rw [← SymmetricCategory.braiding_swap_eq_inv_braiding A' K,
      BraidedCategory.braiding_naturality_right, ← Category.assoc,
      CategoryTheory.rightUnitor_inv_braiding]
  have hdm : SplitTorusProjectionFormulaData.DerivedUnitMatchesMonomials pf :=
    ((isMonomialNormalized_iff pf).mp
      (splitTorusProjectionFormula_isMonomialNormalized r Y hY)).1
  have h1 : (DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0).map
        (groupAlgebraCoordIncl Y.X r χ) ≫ pf.derivedDirectImageUnitIso.inv =
      uY.inv ≫ da.homEquiv _ _ d :=
    (derivedUnitMatchesMonomials_iff pf).mp hdm χ
  have h2 : jχ ≫ pf.derivedDirectImageUnitIso.inv = da.homEquiv _ _ d := by
    refine (Category.assoc _ _ _).trans ?_
    rw [h1, uY.hom_inv_id_assoc]
  have h3 : (jχ ▷ K) ≫ (pf.derivedDirectImageUnitIso.inv ⊗ₘ 𝟙 K) = da.homEquiv _ _ d ▷ K := by
    rw [MonoidalCategory.tensorHom_id, ← MonoidalCategory.comp_whiskerRight, h2]
  have h4 : (ρ_ K).inv ≫ (K ◁ jχ) ≫ (splitTorusDerivedProjectionIso r Y hY K hK).inv =
      (λ_ K).inv ≫ (da.homEquiv _ _ d ▷ K) ≫ cpm.1 unitU K ≫ Rφ.map (λ_ (Ld.obj K)).hom := by
    rw [hInv]
    simp only [Category.assoc]
    rw [reassoc_of% hL, reassoc_of% h3]
  have h5 : (λ_ K).inv ≫ (da.homEquiv _ _ d ▷ K) ≫ cpm.1 unitU K ≫ Rφ.map (λ_ (Ld.obj K)).hom =
      da.homEquiv K (Ld.obj K)
        ((λ_ (Ld.obj K)).inv ≫ (((Functor.Monoidal.εIso Ld).hom ≫ d) ▷ Ld.obj K) ≫
          (λ_ (Ld.obj K)).hom) := by
    rw [cpm.2.1]
    exact unit_projection_transpose Ld da K d
  refine h4.trans (h5.trans (congrArg (da.homEquiv K (Ld.obj K)) ?_))
  rw [derivedUnitAction_def]
  simp only [d, Iso.hom_inv_id_assoc]
  rfl

end HodgeAtoms
