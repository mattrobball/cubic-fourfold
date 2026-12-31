module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projection_summand
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.monomial_action
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.group_algebra_coord_retract
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsDmSmallQcoh.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIso.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusProjectionFormula.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_monomial_sections.api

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

/-- Tail of the weight-zero retraction on the coordinate split torus: project the group-algebra
factor to the trivial character and contract the tensor unit. -/
noncomputable def splitTorusZeroTail (Y : StackInGroupoids.{u}) (r : ℕ)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y)) :
    K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).obj
        (groupAlgebraSheaf Y r) ⟶ K :=
  (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules Y) 0).map
      (groupAlgebraCoordProj Y r 1) ≫ (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y).inv)) ≫
    (ρ_ K).hom

/-- Weight-zero retraction for the coordinate split torus on a Deligne–Mumford stack over a
scheme. -/
noncomputable def splitTorusZeroRet {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules Y.X)) (hK : IsDmSmallQcoh hY K) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y
    let φp := inducedEtaleRingedToposMorphism p hY hP
    (unboundedTotalDirectImage φp).obj ((dmStackDerivedPullback p hY hP).obj K) ⟶ K := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
  let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
    groupSchemeActionProjectionPseudofunctor T.X Y
  let φp := inducedEtaleRingedToposMorphism p hY hP
  exact (splitTorusDerivedProjectionIso r Y hY K hK).hom ≫ splitTorusZeroTail Y.X r K

/-- Naturality of the weight-zero retraction. -/
theorem splitTorusZeroRet_natural {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X)
    {K L : DerivedCategory.{u + 1} (DifferentialStackModules Y.X)}
    (hK : IsDmSmallQcoh hY K) (hL : IsDmSmallQcoh hY L) (f : K ⟶ L) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom (groupSchemeActionProduct T.X Y).X Y.X :=
      groupSchemeActionProjectionPseudofunctor T.X Y
    let φp := inducedEtaleRingedToposMorphism p hY hP
    (unboundedTotalDirectImage φp).map ((dmStackDerivedPullback p hY hP).map f) ≫
        splitTorusZeroRet r Y hY L hL =
      splitTorusZeroRet r Y hY K hK ≫ f := by
  intro T hP p φp
  let F := DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0
  let A := (F).obj (groupAlgebraSheaf Y.X r)
  let q := F.map (groupAlgebraCoordProj Y.X r 1) ≫
    (HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X).inv
  have hnat : (unboundedTotalDirectImage φp).map
        ((dmStackDerivedPullback p hY hP).map f) ≫
        (splitTorusDerivedProjectionIso r Y hY L hL).hom =
      (splitTorusDerivedProjectionIso r Y hY K hK).hom ≫ (f ⊗ₘ 𝟙 A) := by
    rw [splitTorusDerivedProjectionIso_eq r Y hY L hL,
      splitTorusDerivedProjectionIso_eq r Y hY K hK]
    exact StackProjectionFormulaData.derivedProjectionIso_natural
      (splitTorusProjectionFormula r Y hY) hK hL f
  have hTail : (f ⊗ₘ 𝟙 A) ≫ splitTorusZeroTail Y.X r L =
      splitTorusZeroTail Y.X r K ≫ f := by
    have hq : splitTorusZeroTail Y.X r L =
        (𝟙 L ⊗ₘ q) ≫ (ρ_ L).hom := rfl
    dsimp only [splitTorusZeroTail]
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      Category.comp_id, Category.id_comp]
    have h1 : (ρ_ K).hom ≫ f =
        (f ⊗ₘ 𝟙 (𝟙_ (DerivedCategory.{u + 1} (DifferentialStackModules Y.X)))) ≫ (ρ_ L).hom := by
      rw [MonoidalCategory.tensorHom_id]
      exact (MonoidalCategory.rightUnitor_naturality f).symm
    calc (f ⊗ₘ q) ≫ (ρ_ L).hom
        = ((𝟙 K ⊗ₘ q) ≫ (f ⊗ₘ 𝟙 _)) ≫ (ρ_ L).hom := by
          congr 1
          rw [MonoidalCategory.tensorHom_comp_tensorHom]
          simp
      _ = (𝟙 K ⊗ₘ q) ≫ ((f ⊗ₘ 𝟙 _) ≫ (ρ_ L).hom) := Category.assoc _ _ _
      _ = (𝟙 K ⊗ₘ q) ≫ ((ρ_ K).hom ≫ f) := by rw [← h1]
      _ = ((𝟙 K ⊗ₘ q) ≫ (ρ_ K).hom) ≫ f := (Category.assoc _ _ _).symm
  dsimp only [splitTorusZeroRet]
  rw [← Category.assoc, hnat, Category.assoc, hTail, Category.assoc]

/-- The Laurent monomial of the trivial character is the unit global function. -/
theorem splitTorusMonomial_zero {S : Scheme.{u}} {r : ℕ} :
    splitTorusMonomial S (0 : Fin r → ℤ) = 1 := by
  dsimp only [splitTorusMonomial]
  have hχ : (fun i : ULift.{u} (Fin r) => (0 : Fin r → ℤ) i.down) =
      (0 : ULift.{u} (Fin r) → ℤ) := by
    funext i
    rfl
  rw [hχ]
  have hw : TauCeti.SplitTorus.weightCharacter (0 : ULift.{u} (Fin r) → ℤ) = 1 := by
    rw [TauCeti.SplitTorus.weightCharacter_eq_one_iff]
  have hsingle : MonoidAlgebra.single
      (1 : Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) (1 : ULift.{u} ℤ) = 1 :=
    MonoidAlgebra.one_def.symm
  rw [hw, hsingle]
  simp only [map_one]

/-- The monomial endomorphism of the trivial character is the identity. -/
theorem splitTorusMonomialMultiplication_zero {S : Scheme.{u}} (Y : StackOver S) {r : ℕ} :
    splitTorusMonomialMultiplication Y (0 : Fin r → ℤ) =
      𝟙 (SheafOfModules.unit (ringCatSheaf
        (structureSheafCommRing (groupSchemeActionProduct
          (splitTorusOver S (ULift.{u} (Fin r))).X Y).X.toSchPseudofunctor))) := by
  classical
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let P := (groupSchemeActionProduct T.X Y).X
  let R := structurePresheaf P.toSchPseudofunctor
  let J := etaleTopology P.toSchPseudofunctor
  let F := ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor)
  let M := SheafOfModules.unit F
  obtain ⟨b, hb_val, hb_eq⟩ := splitTorusMonomialMultiplication_spec Y (0 : Fin r → ℤ)
  have hb_one : ∀ U : (AlgebraicSpaceEtaleObject P.toSchPseudofunctor)ᵒᵖ, b.val U = 1 := by
    intro U
    apply Subtype.ext
    funext j
    let pt := (U.unop.v.app ⟨j.1⟩).toFunctor.obj (ULift.up (Discrete.mk j.2))
    let t : j.1.unop ⟶ T.X.left := pt.fst.down.as
    have h := hb_val U.unop j
    change (show globalFunctions U.unop.V.obj from b.val U).val j = _
    rw [h, splitTorusMonomial_zero]
    exact map_one _
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  change (M.unitHomEquiv (splitTorusMonomialMultiplication Y (0 : Fin r → ℤ))).val U =
    (M.unitHomEquiv (𝟙 M)).val U
  have hL := hb_eq U
  rw [SheafOfModules.unitHomEquiv_apply_coe] at hL
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe]
  rw [hL, hb_one U]
  have hone : (ConcreteCategory.hom ((toSheafify J R).app U)) (1 : R.obj U) = 1 :=
    map_one (ConcreteCategory.hom ((toSheafify J R).app U))
  rw [hone]
  change (1 : F.obj.obj U) = ((𝟙 M : M ⟶ M).val.app U) (1 : F.obj.obj U)
  simp

/-- Unit law of the weight-zero retraction. -/
theorem splitTorusZeroRet_unit {S : Scheme.{u}} (r : ℕ)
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
    da.unit.app K ≫ splitTorusZeroRet r Y hY K hK = 𝟙 K := by
  intro T hP p RX RP φp da
  let F := DerivedCategory.singleFunctor (DifferentialStackModules Y.X) 0
  let u := HodgeAtoms.Stack.etaleDerivedTensorUnitIso Y.X
  let χ : TauCeti.SplitTorus.characterGroup (Fin r) := 1
  have hmon : splitTorusMonomialMultiplication Y χ = 𝟙 _ := by
    simpa [χ] using splitTorusMonomialMultiplication_zero (S := S) Y (r := r)
  have hcomp := inc_comp_splitTorusDerivedProjectionIso_inv r Y hY K hK χ
  have hcomp' : (ρ_ K).inv ≫ (K ◁ (u.hom ≫ F.map (groupAlgebraCoordIncl Y.X r χ))) ≫
      (splitTorusDerivedProjectionIso r Y hY K hK).inv = da.unit.app K := by
    rw [hcomp]
    have h1 : derivedUnitAction (Z := (groupSchemeActionProduct T.X Y).X)
        (splitTorusMonomialMultiplication Y χ)
        ((Sheaf.ringedToposTotalLeftPullback RX RP φp).obj K) = 𝟙 _ := by
      rw [hmon]
      exact derivedUnitAction_id _
    rw [h1]
    exact Adjunction.homEquiv_id (adj := da) K
  rw [← hcomp']
  dsimp only [splitTorusZeroRet, splitTorusZeroTail]
  let P := splitTorusDerivedProjectionIso r Y hY K hK
  let A := u.hom ≫ F.map (groupAlgebraCoordIncl Y.X r χ)
  let B := F.map (groupAlgebraCoordProj Y.X r χ) ≫ u.inv
  let tail := (𝟙 K ⊗ₘ B) ≫ (ρ_ K).hom
  change ((ρ_ K).inv ≫ ((K ◁ A) ≫ P.inv)) ≫ (P.hom ≫ tail) = 𝟙 K
  have hmid : A ≫ B = 𝟙 _ := by
    simp only [A, B, Category.assoc]
    exact derivedGroupAlgebraUnitRetraction Y.X r χ
  have hB : (𝟙 K ⊗ₘ B) = K ◁ B := by
    rw [MonoidalCategory.tensorHom_def']
    simp
  have hAB : (K ◁ A) ≫ (K ◁ B) = K ◁ (A ≫ B) :=
    (MonoidalCategory.whiskerLeft_comp K A B).symm
  calc ((ρ_ K).inv ≫ ((K ◁ A) ≫ P.inv)) ≫ (P.hom ≫ tail)
      = (ρ_ K).inv ≫ (((K ◁ A) ≫ P.inv) ≫ (P.hom ≫ tail)) := Category.assoc _ _ _
    _ = (ρ_ K).inv ≫ ((K ◁ A) ≫ (P.inv ≫ (P.hom ≫ tail))) := by
          congr 1
          exact Category.assoc _ _ _
    _ = (ρ_ K).inv ≫ ((K ◁ A) ≫ tail) := by
          congr 1
          rw [← Category.assoc P.inv P.hom tail, P.inv_hom_id, Category.id_comp]
    _ = (ρ_ K).inv ≫ (((K ◁ A) ≫ (K ◁ B)) ≫ (ρ_ K).hom) := by
          change (ρ_ K).inv ≫ ((K ◁ A) ≫ ((𝟙 K ⊗ₘ B) ≫ (ρ_ K).hom)) =
            (ρ_ K).inv ≫ (((K ◁ A) ≫ (K ◁ B)) ≫ (ρ_ K).hom)
          rw [hB]
          simp only [Category.assoc]
    _ = (ρ_ K).inv ≫ ((K ◁ (A ≫ B)) ≫ (ρ_ K).hom) := by
          rw [hAB]
    _ = (ρ_ K).inv ≫ ((K ◁ (𝟙 _)) ≫ (ρ_ K).hom) := by
          rw [hmid]
    _ = (ρ_ K).inv ≫ (ρ_ K).hom := by
          rw [MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = 𝟙 K := (ρ_ K).inv_hom_id
end HodgeAtoms

