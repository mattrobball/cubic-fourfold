module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.determinant_line_bundle.invertible
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
public import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_group_scheme.dual_finite_locally_free.restriction_internal_hom_isomorphism
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Component.Dimension
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.DimensionFormula
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Smooth.PointwiseDimension
public import Mathlib.CategoryTheory.Sites.LocalProperties
public import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.compatible_frames
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- The determinant of evaluation is one global pairing `det F ⊗ det(F∨) ⟶ 𝒪`: on every open,
for every frame of `F` and every frame of `F∨` pairing with it by the Kronecker delta under
evaluation, the induced local determinant frames (the sheafified top wedges of the two frames)
pair to the unit section. -/
noncomputable def determinantDualPresheafEvaluation
    (Y : Scheme.{u}) (F : Y.Modules) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    letI : MonoidalCategory Y.Modules := TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed Y.Modules := TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    let P := (Scheme.Modules.toPresheafOfModules Y).obj Fdual
    let Q := (Scheme.Modules.toPresheafOfModules Y).obj F
    P ⊗ Q ⟶ (SheafOfModules.unit Y.ringCatSheaf).val := by
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  letI : MonoidalCategory Y.Modules := TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed Y.Modules := TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
  let P := (Scheme.Modules.toPresheafOfModules Y).obj Fdual
  let Q := (Scheme.Modules.toPresheafOfModules Y).obj F
  exact (PresheafOfModules.sheafificationAdjunction
    (R := Y.ringCatSheaf) (𝟙 Y.ringCatSheaf.obj)).homEquiv (P ⊗ Q)
      (SheafOfModules.unit Y.ringCatSheaf)
      ((Fdual.tensorUnderlyingIso F).inv ≫
        ((β_ Fdual F).hom ≫ (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf)))

noncomputable def determinantDualCanonicalEvaluation
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    letI : MonoidalCategory Y.Modules := TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed Y.Modules := TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    let D := (SheafOfModules.exteriorPower Y.sheaf r).obj F
    let Ddual := (SheafOfModules.exteriorPower Y.sheaf r).obj Fdual
    D ⊗ Ddual ⟶ SheafOfModules.unit Y.ringCatSheaf := by
  classical
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  letI : MonoidalCategory Y.Modules := TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : MonoidalClosed Y.Modules := TauCeti.SheafOfModules.monoidalClosed Y.sheaf
  let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
  let P := (Scheme.Modules.toPresheafOfModules Y).obj Fdual
  let Q := (Scheme.Modules.toPresheafOfModules Y).obj F
  let b := determinantDualPresheafEvaluation Y F
  let A := (Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj Fdual
  let B := (Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F
  let detPairing := HodgeAtoms.presheafDeterminantPairing P Q r b
  let hSheafification := HodgeAtoms.sheafification_of_presheaf_pairing
    (R := Y.sheaf) A B detPairing
  let ψ := Classical.choose hSheafification
  let cmpF := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r F
  let cmpFdual := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r Fdual
  let D := (SheafOfModules.exteriorPower Y.sheaf r).obj F
  let Ddual := (SheafOfModules.exteriorPower Y.sheaf r).obj Fdual
  exact (β_ D Ddual).hom ≫ (cmpFdual.hom ⊗ₘ cmpF.hom) ≫ ψ

set_option backward.isDefEq.respectTransparency false in
/-- The inverse of the over-unit comparison iso is the identity. Proved by expanding
`overUnitIso_inv_eq`, cancelling the pushforward unit, and specializing `ε_η` on the
slice sheafification. -/
theorem overUnitIso_inv_eq_id (Y : Scheme.{u}) (U : Y.Opens) :
    letI : MonoidalCategory
        (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
    letI : (SheafOfModules.overFunctor Y.ringCatSheaf U).Monoidal :=
      SheafOfModules.overFunctorMonoidal (R := Y.sheaf) U
    letI : MonoidalCategory
        (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (Y.sheaf.over U)
    letI : (PresheafOfModules.pushforward (F := Over.forget U)
        (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).inv).Monoidal :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesObjFunctorOppositeRingCatIsSheafRingCatSheafOverOverObjSheafSheafPushforwardContinuousForgetPushforwardInvPushforwardRingIso
        Y.sheaf U
    letI : (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
    letI : (PresheafOfModules.sheafification
        (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
    (SheafOfModules.overUnitIso (R := Y.sheaf) U).inv =
      𝟙 (𝟙_ (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)))) := by
  letI : MonoidalCategory
      (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
  letI : (SheafOfModules.overFunctor Y.ringCatSheaf U).Monoidal :=
    SheafOfModules.overFunctorMonoidal (R := Y.sheaf) U
  letI : MonoidalCategory
      (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (Y.sheaf.over U)
  letI : (PresheafOfModules.pushforward (F := Over.forget U)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
        (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).inv).Monoidal :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesObjFunctorOppositeRingCatIsSheafRingCatSheafOverOverObjSheafSheafPushforwardContinuousForgetPushforwardInvPushforwardRingIso
      Y.sheaf U
  letI : (PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  letI : (PresheafOfModules.sheafification
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
  have hεR : Functor.LaxMonoidal.ε
        (PresheafOfModules.pushforward (F := Over.forget U)
          (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
            (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).inv) =
      𝟙 (𝟙_ (PresheafOfModules (Y.ringCatSheaf.over U).obj)) := by
    ext W
    rfl
  refine Eq.trans (SheafOfModules.overUnitIso_inv_eq U) ?_
  erw [Functor.LaxMonoidal.comp_ε]
  erw [TauCeti.SheafOfModules.sheafification_η Y.sheaf]
  erw [TauCeti.SheafOfModules.sheafificationUnitIso_hom Y.sheaf]
  erw [TauCeti.SheafOfModules.pushforwardSheafificationIso_inv_comp_map_counit
    (Over.forget U) (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
    (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))]
  erw [hεR]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.comp_id]
  have hεη :
      Functor.LaxMonoidal.ε
          (PresheafOfModules.sheafification
            (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)) ≫
        Functor.OplaxMonoidal.η
          (PresheafOfModules.sheafification
            (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)) =
      𝟙 _ :=
    Functor.Monoidal.ε_η _
  erw [TauCeti.SheafOfModules.sheafification_η (Y.sheaf.over U),
    TauCeti.SheafOfModules.sheafificationUnitIso_hom (Y.sheaf.over U)] at hεη
  exact hεη

/-- The braiding of the sheafified exterior powers, followed by the inverses of the
exterior-power comparisons and the canonical determinant evaluation, is the monoidal
tensorator of sheafification on the presheaf determinant pairing, then the sheafification
of that pairing, then the comparison from the sheafified unit presheaf to the unit sheaf. -/
theorem sheafifiedDeterminantPairing_braiding_eq
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    let SF := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      ((Scheme.Modules.toPresheafOfModules Y ⋙
        PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F)
    let SFdual := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
      ((Scheme.Modules.toPresheafOfModules Y ⋙
        PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj Fdual)
    let cmpF := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r F
    let cmpFdual := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r Fdual
    let ev := determinantDualCanonicalEvaluation Y r F
    let evSheafified := (cmpF.inv ⊗ₘ cmpFdual.inv) ≫ ev
    let S := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
    let A := (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj Fdual
    let B := (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F
    let detPairing := HodgeAtoms.presheafDeterminantPairing
      ((Scheme.Modules.toPresheafOfModules Y).obj Fdual)
      ((Scheme.Modules.toPresheafOfModules Y).obj F) r
      (determinantDualPresheafEvaluation Y F)
    (β_ SFdual SF).hom ≫ evSheafified =
      Functor.LaxMonoidal.μ S A B ≫ S.map detPairing ≫
        (TauCeti.SheafOfModules.sheafificationIso
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).hom := by
  classical
  dsimp only
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
  let SF := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
    ((Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F)
  let SFdual := (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).obj
    ((Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj Fdual)
  let cmpF := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r F
  let cmpFdual := SheafOfModules.exteriorPowerIso (R := Y.sheaf) r Fdual
  let ev := determinantDualCanonicalEvaluation Y r F
  let evSheafified := (cmpF.inv ⊗ₘ cmpFdual.inv) ≫ ev
  let S := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
  let A := (Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj Fdual
  let B := (Scheme.Modules.toPresheafOfModules Y ⋙
    PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F
  let detPairing := HodgeAtoms.presheafDeterminantPairing
    ((Scheme.Modules.toPresheafOfModules Y).obj Fdual)
    ((Scheme.Modules.toPresheafOfModules Y).obj F) r
    (determinantDualPresheafEvaluation Y F)
  have hcancel :
      (β_ SFdual SF).hom ≫ evSheafified =
        Classical.choose
          (HodgeAtoms.sheafification_of_presheaf_pairing (R := Y.sheaf) A B detPairing) := by
    dsimp only [evSheafified, ev]
    unfold determinantDualCanonicalEvaluation
    dsimp only
    erw [← BraidedCategory.braiding_naturality_assoc cmpFdual.inv cmpF.inv]
    erw [SymmetricCategory.braiding_swap_eq_inv_braiding]
    erw [Iso.inv_hom_id_assoc]
    erw [← Category.assoc]
    erw [MonoidalCategory.tensorHom_comp_tensorHom]
    erw [Iso.inv_hom_id, Iso.inv_hom_id]
    erw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
    erw [Category.id_comp]
  rw [hcancel]
  erw [Classical.choose_spec
    (HodgeAtoms.sheafification_of_presheaf_pairing (R := Y.sheaf) A B detPairing)]

/-- Comparison of the two evaluation pairings: the presheaf pairing
`determinantDualPresheafEvaluation`, constructed globally by sheafification adjunction from
the evaluation of `F` against its internal dual, agrees on tensors of frame generator
sections with the presheaf pairing induced by the slice evaluation morphism over `U`
(read through restriction to `U` and the unit comparison). This is only the comparison of
the two independently constructed evaluation morphisms; the Kronecker-delta conclusion
for the slice-induced pairing is `determinant_dual_evaluation_local_matrix`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.presheaf_eval_bridge"]
theorem determinant_dual_presheaf_eval_bridge
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) (U : Y.Opens)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ F.over U)
    (eDual : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)).over U) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalClosed (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalClosed Y.sheaf
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    ∀ (W : Over U) (j k : Fin r),
      (determinantDualPresheafEvaluation Y F).app' (.op W.left)
        (((eDual.hom.val.app (.op W))
          ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))) ⊗ₜ
          ((e.hom.val.app (.op W))
          ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)).val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))))) =
      ((TauCeti.SheafOfModules.forgetLaxMonoidal (Y.sheaf.over U)).μ
          (Fdual.over U) (F.over U) ≫
        (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U))).map
          (((Fdual.overTensorIso F U).inv ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf U).map
              ((β_ Fdual F).hom ≫
                ((ihom.adjunction F).homEquiv Fdual
                  (SheafOfModules.unit Y.ringCatSheaf)).symm (𝟙 Fdual))) ≫
          (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom)).app' (.op W)
        ((((Fdual.over U).freeHomEquiv eDual.hom (ULift.up j)).val (.op W)) ⊗ₜ
          (((F.over U).freeHomEquiv e.hom (ULift.up k)).val (.op W))) := by
  classical
  intro Fdual W j k
  have hunc : ((ihom.adjunction F).homEquiv Fdual
        (SheafOfModules.unit Y.ringCatSheaf)).symm (𝟙 Fdual) =
      (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf) :=
    (MonoidalClosed.homEquiv_symm_apply_eq (𝟙 Fdual)).trans
      (MonoidalClosed.uncurry_id_eq_ev F _)
  have hEval : determinantDualPresheafEvaluation Y F =
      Functor.LaxMonoidal.μ (SheafOfModules.forget Y.ringCatSheaf)
          Fdual F ≫
        (SheafOfModules.forget Y.ringCatSheaf).map
          ((β_ Fdual F).hom ≫
            (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf)) := by
    rw [TauCeti.SheafOfModules.forget_μ_comp_map (R := Y.sheaf)
      ((β_ Fdual F).hom ≫
        (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf))]
    unfold determinantDualPresheafEvaluation
    simp only [Adjunction.homEquiv_unit]
    refine Eq.symm ((Adjunction.homEquiv_unit _ _ _ _).trans ?_)
    exact congrArg
      (fun m => m ≫ (SheafOfModules.forget Y.ringCatSheaf).map
        ((SheafOfModules.tensorUnderlyingIso Fdual F).inv ≫
          (β_ Fdual F).hom ≫ (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf)))
      (TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app Y.sheaf
        (Fdual.val ⊗ F.val))
  have hsdual : ((Fdual.over U).freeHomEquiv eDual.hom (ULift.up j)).val (.op W) =
      (eDual.hom.val.app (.op W))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
          (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))) := rfl
  have hsF : ((F.over U).freeHomEquiv e.hom (ULift.up k)).val (.op W) =
      (e.hom.val.app (.op W))
        ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)).val.app
          (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))) := rfl
  letI : MonoidalCategory
      (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
  letI : (SheafOfModules.overFunctor Y.ringCatSheaf U).Monoidal :=
    SheafOfModules.overFunctorMonoidal (R := Y.sheaf) U
  letI : MonoidalCategory
      (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (Y.sheaf.over U)
  letI : (PresheafOfModules.pushforward (F := Over.forget U)
      (TauCeti.SheafOfModules.pushforwardRingIso (Over.forget U)
        (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).inv).Monoidal :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesObjFunctorOppositeRingCatIsSheafRingCatSheafOverOverObjSheafSheafPushforwardContinuousForgetPushforwardInvPushforwardRingIso
      Y.sheaf U
  letI : (PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  letI : (PresheafOfModules.sheafification
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
  have hε : (SheafOfModules.overUnitIso (R := Y.sheaf) U).inv = 𝟙 _ :=
    overUnitIso_inv_eq_id Y U
  have hhom :
      (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom = 𝟙 _ :=
    (Category.comp_id _).symm.trans (by
      rw [← hε]
      exact Iso.hom_inv_id _)
  have hunit : ∀ x : Y.ringCatSheaf.obj.obj (.op W.left),
      ((SheafOfModules.overUnitIso (R := Y.sheaf) U).hom.val.app
        (.op W)) x = x := by
    intro x
    rw [hhom]
    rfl
  rw [hsdual, hsF, hEval, hunc,
    SheafOfModules.overTensorIso_inv (R := Y.sheaf) U Fdual F]
  let p : Fdual ⊗ F ⟶ SheafOfModules.unit Y.ringCatSheaf :=
    (β_ Fdual F).hom ≫ (ihom.ev F).app (SheafOfModules.unit Y.ringCatSheaf)
  let s := (eDual.hom.val.app (.op W))
      ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
        (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
  let t := (e.hom.val.app (.op W))
      ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up k)).val.app
        (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
  -- Expand both μ-sides, then postcompose with evaluation before apps (coordinator).
  have hμcomp := SheafOfModules.overFunctor_comp_forget_μ (R := Y.sheaf) U Fdual F
  erw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at hμcomp
  erw [SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (Y.sheaf.over U)
    ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj Fdual)
    ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj F),
    SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ Y.sheaf Fdual F] at hμcomp
  have hpost :=
    congrArg
      (fun μ =>
        μ ≫
          (SheafOfModules.forget
              (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U))).map
            ((SheafOfModules.overFunctor Y.ringCatSheaf U).map p ≫
              (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom))
      hμcomp
  -- Reassociate and fuse forget.map(μ_over) ≫ forget.map(map p ≫ unit).
  erw [Category.assoc] at hpost
  change
      (Functor.LaxMonoidal.μ
          (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)))
          ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj Fdual)
          ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj F) ≫
        (SheafOfModules.forget
            (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U))).map
          (Functor.LaxMonoidal.μ
              (SheafOfModules.overFunctor Y.ringCatSheaf U) Fdual F) ≫
          (SheafOfModules.forget
              (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U))).map
            ((SheafOfModules.overFunctor Y.ringCatSheaf U).map p ≫
              (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom)) =
        _ at hpost
  erw [← CategoryTheory.Functor.map_comp] at hpost
  rw [hhom] at hpost ⊢
  have happ := congrArg (fun f => f.app' (.op W) (s ⊗ₜ t)) hpost
  exact happ.symm

end HodgeAtoms
