module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.reynolds_data
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_family
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import StacksFrontier.Homology.DerivedCategory.LocallySmall

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed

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

/-- Adjoint monomial maps detect equality of arrows out of the derived projection. -/
theorem splitTorusMonomial_hom_ext {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X)) (hK : IsDmSmallQcoh hY K) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing (groupSchemeActionProduct T.X Y).X.toSchPseudofunctor
    let φp := inducedEtaleRingedToposMorphism p hY hP
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φp).derivedAdj
    let L := Sheaf.ringedToposTotalLeftPullback RX RP φp
    let R := unboundedTotalDirectImage φp
    ∀ {E : Type*} [Category* E]
      (G : DerivedCategory.{u + 1} (DifferentialStackModules Y.X) ⥤ E)
      [PreservesColimitsOfShape (Discrete (ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)))) G]
      {W : E} (f g : G.obj (R.obj (L.obj K)) ⟶ W),
      (∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
        let i := da.homEquiv K (L.obj K) (derivedUnitAction (Z := (groupSchemeActionProduct T.X Y).X)
          (splitTorusMonomialMultiplication Y χ) (L.obj K))
        G.map i ≫ f = G.map i ≫ g) → f = g := by
  intro T hP p RX RP φp da L R E inst G hG W f g h
  let I := ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r))
  let F := DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0
  let e := splitTorusDerivedProjectionIso r Y hY K hK
  have hc : IsColimit (Cofan.mk (groupAlgebraSheaf Y.X r)
      fun i : I => groupAlgebraCoordIncl Y.X r i.down) := by
    have he : (fun i : I => groupAlgebraCoordIncl Y.X r i.down) =
        fun i => Sigma.ι (fun _ : I => SheafOfModules.unit (ringCatSheaf RX)) i := by
      funext i
      exact groupAlgebraCoordIncl_def Y.X r i.down
    rw [he]
    exact coproductIsCoproduct _
  have h₁ : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (DifferentialStackModules Y.X) 0) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete I)
      (HomologicalComplex.single (DifferentialStackModules Y.X) (ComplexShape.up ℤ) 0))
  have h₂ : PreservesColimitsOfShape (Discrete I)
      (DerivedCategory.Q (C := DifferentialStackModules Y.X)) :=
    Stacks.SmallDerivedCategory.derivedCategoryQ_preservesCoproducts
      (DifferentialStackModules Y.X) I
  have h₃ : PreservesColimitsOfShape (Discrete I)
      (CochainComplex.singleFunctor (DifferentialStackModules Y.X) 0 ⋙ DerivedCategory.Q) :=
    comp_preservesColimitsOfShape _ _
  have h₄ : PreservesColimitsOfShape (Discrete I) F :=
    (preservesColimitsOfShape_iff_of_natIso
      (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules Y.X) 0)).2 h₃
  have := preservesColimitsOfSize_derived_tensorRight RX K I
  have : PreservesColimitsOfShape (Discrete I) (tensorLeft K) :=
    preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight K).symm
  apply (cancel_epi (G.map e.inv)).mp
  refine tensorUnitFamily_hom_ext F G K (fun i : I => groupAlgebraCoordIncl Y.X r i.down)
    hc (Stack.etaleDerivedTensorUnitIso Y.X) (G.map e.inv ≫ f) (G.map e.inv ≫ g) ?_
  intro i
  have hi := h i.down
  dsimp only at hi
  rw [← inc_comp_splitTorusDerivedProjectionIso_inv r Y hY K hK i.down] at hi
  simpa only [Functor.map_comp, Category.assoc] using hi

/-- The zero coefficient of the adjoint monomial map is the Kronecker delta. -/
theorem splitTorusZeroRet_monomial {S : Scheme.{u}} (r : ℕ)
    [DecidableEq (TauCeti.SplitTorus.characterGroup (Fin r))]
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X)) (hK : IsDmSmallQcoh hY K) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let RP := structureSheafCommRing (groupSchemeActionProduct T.X Y).X.toSchPseudofunctor
    let φp := inducedEtaleRingedToposMorphism p hY hP
    let da := (Sheaf.derivedPullbackDirectImageAdjunction RX RP φp).derivedAdj
    let L := Sheaf.ringedToposTotalLeftPullback RX RP φp
    ∀ χ : TauCeti.SplitTorus.characterGroup (Fin r),
      da.homEquiv K (L.obj K) (derivedUnitAction (Z := (groupSchemeActionProduct T.X Y).X)
          (splitTorusMonomialMultiplication Y χ) (L.obj K)) ≫ splitTorusZeroRet r Y hY K hK =
        if χ = 1 then 𝟙 K else 0 := by
  intro T hP p RX RP φp da L χ
  have hc : ∀ m n : TauCeti.SplitTorus.characterGroup (Fin r),
      groupAlgebraCoordIncl Y.X r m ≫ groupAlgebraCoordProj Y.X r n =
        if m = n then 𝟙 _ else 0 := by
    intro m n
    split
    · next h =>
      subst h
      exact groupAlgebraCoordIncl_comp_groupAlgebraCoordProj Y.X r m
    · next h =>
      classical
      rw [groupAlgebraCoordIncl_def, groupAlgebraCoordProj_def]
      exact Limits.Sigma.ι_π_of_ne _ (fun e => h (congrArg ULift.down e))
  rw [← inc_comp_splitTorusDerivedProjectionIso_inv r Y hY K hK χ]
  dsimp only [splitTorusZeroRet, splitTorusZeroTail]
  obtain ⟨closed⟩ := derivedSheafMonoidalClosed RX
  letI := closed
  have : (tensorLeft K).IsLeftAdjoint := (ihom.adjunction K).isLeftAdjoint
  have he := tensorUnitFamily_retraction (DerivedCategory.singleFunctor
    (DifferentialStackModules Y.X) 0) K (groupAlgebraCoordIncl Y.X r)
    (groupAlgebraCoordProj Y.X r) hc (Stack.etaleDerivedTensorUnitIso Y.X) χ 1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using he

end HodgeAtoms
