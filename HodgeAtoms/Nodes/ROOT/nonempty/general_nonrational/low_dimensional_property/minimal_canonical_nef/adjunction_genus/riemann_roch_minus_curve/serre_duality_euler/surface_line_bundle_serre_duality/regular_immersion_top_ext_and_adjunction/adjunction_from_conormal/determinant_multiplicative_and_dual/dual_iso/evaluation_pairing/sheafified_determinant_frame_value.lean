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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.presheaf_determinant_pairing_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.determinant_dual_pairing_sheafification
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.presheaf_eval_bridge

public section

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.MonoidalCategory

namespace HodgeAtoms

/-- On sheaves of modules over an open of a scheme, the inverse of the right unitor at the
unit sheaf is the inverse sheafification comparison, followed by the sheafification of the
inverse presheaf right unitor, followed by the oplax tensorator of sheafification, followed
by the tensor of the sheafification comparison and the unit comparison. -/
private theorem overSite_rightUnitor_inv_eq (Y : Scheme.{u}) (U : Y.Opens) :
    letI : MonoidalCategory
        (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
    letI : MonoidalCategory
        (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj) :=
      TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (Y.sheaf.over U)
    letI : (PresheafOfModules.sheafification
        (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
    let M0 := SheafOfModules.unit (Y.ringCatSheaf.over U)
    let SR := PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)).obj)
    let isoM := TauCeti.SheafOfModules.sheafificationIso
      (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)) M0
    let uiso := TauCeti.SheafOfModules.sheafificationUnitIso (Y.sheaf.over U)
    (ρ_ M0).inv =
      isoM.inv ≫ SR.map (ρ_ M0.val).inv ≫
        Functor.OplaxMonoidal.δ SR M0.val
          (𝟙_ (PresheafOfModules
            (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)).obj)) ≫
        (isoM.hom ⊗ₘ uiso.hom) := by
  dsimp only
  letI : MonoidalCategory
      (SheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U)) :=
    TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
  letI : MonoidalCategory
      (PresheafOfModules ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj) :=
    TauCeti.SheafOfModules.instMonoidalPresheafOfModulesRingCatSheaf (Y.sheaf.over U)
  letI : (PresheafOfModules.sheafification
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
  let M0 := SheafOfModules.unit (Y.ringCatSheaf.over U)
  let SR := PresheafOfModules.sheafification
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)).obj)
  let isoM := TauCeti.SheafOfModules.sheafificationIso
    (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U)) M0
  let uiso := TauCeti.SheafOfModules.sheafificationUnitIso (Y.sheaf.over U)
  have hρ := SheafOfModules.rightUnitor_hom_eq (R := Y.sheaf.over U) M0
  apply (cancel_mono (ρ_ M0).hom).1
  erw [Iso.inv_hom_id]
  erw [hρ]
  erw [Category.assoc, Category.assoc, Category.assoc]
  erw [MonoidalCategory.tensorHom_comp_tensorHom_assoc
    (self := TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U))]
  erw [Iso.hom_inv_id, Iso.hom_inv_id]
  erw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_whiskerRight]
  erw [Category.id_comp]
  erw [Functor.Monoidal.δ_μ_assoc]
  erw [← Functor.map_comp_assoc]
  erw [Iso.inv_hom_id]
  erw [SR.map_id]
  erw [Category.id_comp]
  erw [Iso.inv_hom_id]
  rfl

/-- The sheafification tensorator, on the images of two presheaf sections under the
sheafification unit and the forgetful tensorator, is the sheafification unit of their
tensor product. -/
private theorem sheafification_μ_on_unit_tensor
    (Y : Scheme.{u})
    (A B : PresheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj) :
    letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : (PresheafOfModules.sheafification
        (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
    let S := PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)
    let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit
    (η.app A ⊗ₘ η.app B) ≫
        Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
          (S.obj A) (S.obj B) ≫
        (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (Functor.LaxMonoidal.μ S A B) =
      η.app (A ⊗ B) := by
  letI : MonoidalCategory (SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : (PresheafOfModules.sheafification
      (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  let S := PresheafOfModules.sheafification
    (𝟙 (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).obj)
  let η := (TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)).unit
  have h := Adjunction.unit_app_tensor_comp_map_δ
    (adj := TauCeti.SheafOfModules.sheafificationForgetAdjunction (R := Y.sheaf)) A B
  have hprefix :
      ((η.app A ⊗ₘ η.app B) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))
            (S.obj A) (S.obj B)) ≫
        (SheafOfModules.forget
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)).map
          (Functor.LaxMonoidal.μ S A B) =
      η.app (A ⊗ B) := by
    rw [← h]
    rw [Category.assoc]
    rw [← CategoryTheory.Functor.map_comp]
    rw [Functor.Monoidal.δ_μ]
    rw [CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
  exact hprefix

/-- Child 2 of the sheafified determinant frame value: for a global pairing of sheaves of
modules, the slice pairing obtained by restriction to an open, read through the forgetful
tensorator on the slice, agrees on a pure tensor over the slice with the global forgetful
pairing read at the underlying open. -/
private theorem over_pairing_forget_apply_eq_left (Y : Scheme.{u}) (U : Y.Opens) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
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
    letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
    letI : (PresheafOfModules.sheafification
        (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
    letI : (SheafOfModules.forget Y.ringCatSheaf).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
    letI : (SheafOfModules.forget (Y.ringCatSheaf.over U)).LaxMonoidal :=
      TauCeti.SheafOfModules.forgetLaxMonoidal (Y.sheaf.over U)
    ∀ (M N : SheafOfModules Y.ringCatSheaf)
      (p : M ⊗ N ⟶ SheafOfModules.unit Y.ringCatSheaf)
      (W : Over U)
      (s : (M.over U).val.obj (.op W)) (t : (N.over U).val.obj (.op W)),
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget (Y.ringCatSheaf.over U))
          (M.over U) (N.over U) ≫
        (SheafOfModules.forget (Y.ringCatSheaf.over U)).map
          ((M.overTensorIso N U).inv ≫
            (SheafOfModules.overFunctor Y.ringCatSheaf U).map p ≫
            (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom)).app' (.op W)
        (s ⊗ₜ t)) =
      ((Functor.LaxMonoidal.μ (SheafOfModules.forget Y.ringCatSheaf) M N ≫
        (SheafOfModules.forget Y.ringCatSheaf).map p).app' (.op W.left) (s ⊗ₜ t)) := by
  intro M N p W s t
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
  rw [SheafOfModules.overTensorIso_inv (R := Y.sheaf) U M N]
  have hμcomp := SheafOfModules.overFunctor_comp_forget_μ (R := Y.sheaf) U M N
  erw [Functor.LaxMonoidal.comp_μ, Functor.LaxMonoidal.comp_μ] at hμcomp
  erw [SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ (Y.sheaf.over U)
    ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj M)
    ((SheafOfModules.overFunctor Y.ringCatSheaf U).obj N),
    SheafOfModules.sheafificationAdjunction_μ_eq_forget_μ Y.sheaf M N] at hμcomp
  have hpost :=
    congrArg
      (fun μ =>
        μ ≫
          (SheafOfModules.forget
              (TauCeti.SheafOfModules.ringCatSheaf (Y.sheaf.over U))).map
            ((SheafOfModules.overFunctor Y.ringCatSheaf U).map p ≫
              (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom))
      hμcomp
  erw [Category.assoc] at hpost
  erw [← CategoryTheory.Functor.map_comp] at hpost
  rw [hhom] at hpost ⊢
  simp only [Category.comp_id] at hpost ⊢
  have happ := congrArg (fun f => f.app' (.op W) (s ⊗ₜ t)) hpost
  convert happ using 1
  rfl

/-- Child 3 of the sheafified determinant frame value: precomposing the sheafified
pairing, read through the forgetful tensorator and the sheafification comparison, with
the tensor of the two sheafification units recovers the original presheaf pairing. -/
private theorem sheafification_pairing_precomp_unit_eq (Y : Scheme.{u})
    (A B : PresheafOfModules Y.ringCatSheaf.obj) :
    letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
      TauCeti.SheafOfModules.monoidalCategory Y.sheaf
    letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
      TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
    let S := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)
    let η := (PresheafOfModules.sheafificationAdjunction (𝟙 Y.ringCatSheaf.obj)).unit
    ∀ (d : A ⊗ B ⟶ 𝟙_ (PresheafOfModules Y.ringCatSheaf.obj)),
      (η.app A ⊗ₘ η.app B) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.forget Y.ringCatSheaf) (S.obj A) (S.obj B) ≫
        (SheafOfModules.forget Y.ringCatSheaf).map
          (Functor.LaxMonoidal.μ S A B ≫ S.map d ≫
            (TauCeti.SheafOfModules.sheafificationIso
              (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
              (SheafOfModules.unit
                (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).hom) = d := by
  intro S η d
  letI : MonoidalCategory (SheafOfModules Y.ringCatSheaf) :=
    TauCeti.SheafOfModules.monoidalCategory Y.sheaf
  letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  letI : (SheafOfModules.forget Y.ringCatSheaf).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
  have hμ := sheafification_μ_on_unit_tensor Y A B
  simp only [TauCeti.SheafOfModules.sheafificationForgetAdjunction_unit_app] at hμ
  have hfinal :=
    TauCeti.SheafOfModules.unit_comp_val_sheafification_map_comp_sheafificationIso_hom
      (M := SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)) d
  have step1 : (η.app A ⊗ₘ η.app B) ≫
        Functor.LaxMonoidal.μ (SheafOfModules.forget Y.ringCatSheaf) (S.obj A) (S.obj B) ≫
        (SheafOfModules.forget Y.ringCatSheaf).map
          (Functor.LaxMonoidal.μ S A B ≫ S.map d ≫
            (TauCeti.SheafOfModules.sheafificationIso
              (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).hom) =
      (((η.app A ⊗ₘ η.app B) ≫
          Functor.LaxMonoidal.μ (SheafOfModules.forget Y.ringCatSheaf) (S.obj A) (S.obj B)) ≫
        (SheafOfModules.forget Y.ringCatSheaf).map (Functor.LaxMonoidal.μ S A B)) ≫
        (SheafOfModules.forget Y.ringCatSheaf).map
          (S.map d ≫
            (TauCeti.SheafOfModules.sheafificationIso
              (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
              (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).hom) := by
    rw [CategoryTheory.Functor.map_comp]
    conv_rhs => erw [Category.assoc, Category.assoc]
  rw [step1]
  erw [hμ]
  rw [SheafOfModules.forget_map]
  exact hfinal

/-- Unit criterion for a pairing of sheaves of modules: if the forgetful tensorator
followed by the pairing sends the pure tensor of the two unit-section images to the
unit section at every site object, then the inverse right unitor followed by the
tensor of the two maps out of the unit and the pairing is the identity of the unit. -/
private theorem unit_pairing_eq_id_of_forget_apply_one
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    (M N : SheafOfModules.{u} (TauCeti.SheafOfModules.ringCatSheaf R))
    (a : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ⟶ M)
    (b : SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R) ⟶ N)
    (q : M ⊗ N ⟶ SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
    (h : ∀ X : C,
      ((TauCeti.SheafOfModules.forgetLaxMonoidal R).μ M N ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q).app' (.op X)
        (a.val.app' (.op X)
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
          b.val.app' (.op X)
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) :
    (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫ (a ⊗ₘ b) ≫ q =
      𝟙 (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) := by
  classical
  have hρ :
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom := by
    have h := (Functor.LaxMonoidal.right_unitality
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
      (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).symm
    have step1 :
        Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
            (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom =
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ◁
          Functor.LaxMonoidal.ε
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
            (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom := by
      have hw : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
            (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ◁
          Functor.LaxMonoidal.ε
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) = 𝟙 _ := by
        rw [TauCeti.SheafOfModules.forget_ε]
        exact CategoryTheory.MonoidalCategory.whiskerLeft_id _ _
      rw [hw]
      exact (Category.id_comp _).symm
    exact step1.trans h
  have hnat : ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map a ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map b) ≫
        Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N =
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map (a ⊗ₘ b) :=
    Functor.LaxMonoidal.μ_natural
      (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) a b
  have key : ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map a ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map b) ≫
        (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q) =
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((a ⊗ₘ b) ≫ q) := by
    have h1 := (Category.assoc
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map a ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map b)
      (Functor.LaxMonoidal.μ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N)
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q)).symm
    rw [hnat] at h1
    simp only [Category.assoc, ← CategoryTheory.Functor.map_comp] at h1
    exact h1
  have hswap : (a ⊗ₘ b) ≫ q =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).hom ≫
        ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫
          (a ⊗ₘ b) ≫ q) :=
    (Iso.hom_inv_id_assoc
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)))
      ((a ⊗ₘ b) ≫ q)).symm
  have hright :
      Functor.LaxMonoidal.μ
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((a ⊗ₘ b) ≫ q) =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫
            (a ⊗ₘ b) ≫ q) := by
    conv_lhs => rw [hswap]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, hρ]
    exact rfl
  have key2 : ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map a ⊗ₘ
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map b) ≫
        (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q) =
      (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom ≫
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫
            (a ⊗ₘ b) ≫ q) :=
    key.trans hright
  have hfapp : ∀ X : C,
      ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫
          (a ⊗ₘ b) ≫ q).val.app' (.op X)
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) := by
    intro X
    have happ := congrArg
      (fun (g : (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ⊗
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)) ⟶
        (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).obj
          (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))) =>
        g.app' (.op X)
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)))) key2
    have hρapp : (ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom.app'
          (.op X)
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) := by
      show (ρ_ (ModuleCat.of ↑(R.obj.obj (.op X)) ↑(R.obj.obj (.op X)))).hom
          ((1 : ↑(R.obj.obj (.op X))) ⊗ₜ (1 : ↑(R.obj.obj (.op X)))) =
        (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))
      exact (ModuleCat.MonoidalCategory.rightUnitor_hom_apply
        (M := ModuleCat.of ↑(R.obj.obj (.op X)) ↑(R.obj.obj (.op X)))
        (1 : ↑(R.obj.obj (.op X))) (1 : ↑(R.obj.obj (.op X)))).trans (one_smul _ _)
    change (Functor.LaxMonoidal.μ
            (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)) M N ≫
          (SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map q).app' (.op X)
        (a.val.app' (.op X)
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
          b.val.app' (.op X)
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X))) =
      ((SheafOfModules.forget (TauCeti.SheafOfModules.ringCatSheaf R)).map
          ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R))).inv ≫
            (a ⊗ₘ b) ≫ q)).app' (.op X)
        ((ρ_ (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).val).hom.app'
          (.op X)
          ((1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)) ⊗ₜ
            (1 : (TauCeti.SheafOfModules.ringCatSheaf R).obj.obj (.op X)))) at happ
    rw [hρapp, h X] at happ
    exact happ.symm
  apply (SheafOfModules.unit (TauCeti.SheafOfModules.ringCatSheaf R)).unitHomEquiv.injective
  ext Xc
  obtain ⟨X⟩ := Xc
  rw [SheafOfModules.unitHomEquiv_apply_coe, SheafOfModules.unitHomEquiv_apply_coe,
    SheafOfModules.id_val, PresheafOfModules.id_app]
  exact hfapp X

/-- The presheaf determinant pairing sends the tensor of the top wedges of two families
of sections to the unit section when the evaluation matrix of the families is the
Kronecker delta. -/
private theorem presheafDeterminantPairing_mk_eq_one_of_eval_eq
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) (U : Y.Opens) (W : Over U)
    (x : Fin r → (((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)).over U).val.obj (.op W))
    (y : Fin r → (F.over U).val.obj (.op W))
    (h : ∀ i j, (determinantDualPresheafEvaluation Y F).app' (.op W.left) (x i ⊗ₜ y j) =
      if i = j then (1 : Y.sheaf.obj.obj (.op W.left)) else 0) :
    (HodgeAtoms.presheafDeterminantPairing
        ((Scheme.Modules.toPresheafOfModules Y).obj
          ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)))
        ((Scheme.Modules.toPresheafOfModules Y).obj F) r
        (determinantDualPresheafEvaluation Y F)).app' (.op W.left)
      (ModuleCat.exteriorPower.mk x ⊗ₜ ModuleCat.exteriorPower.mk y) =
      (1 : Y.sheaf.obj.obj (.op W.left)) := by
  let xP : Fin r → ((Scheme.Modules.toPresheafOfModules Y).obj
      ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf))).obj (.op W.left) := x
  let yP : Fin r → ((Scheme.Modules.toPresheafOfModules Y).obj F).obj (.op W.left) := y
  refine Eq.trans
    (HodgeAtoms.presheafDeterminantPairing_app' _ _ r _ (.op W.left) xP yP) ?_
  have hmat : (fun i j =>
        (determinantDualPresheafEvaluation Y F).app' (.op W.left) (xP i ⊗ₜ yP j)) =
      (1 : Matrix (Fin r) (Fin r) (Y.sheaf.obj.obj (.op W.left))) := by
    ext i j
    rw [Matrix.one_apply]
    exact h i j
  erw [hmat]
  letI : CommRing ↑((PresheafOfModulesOfCommRing.unit
      ((sheafToPresheaf (Opens.grothendieckTopology ↥Y) CommRingCat).obj Y.sheaf)).obj
        (.op W.left)) :=
    inferInstanceAs (CommRing (Y.sheaf.obj.obj (.op W.left)))
  exact Matrix.det_one

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.regular_immersion_top_ext_and_adjunction.adjunction_from_conormal.determinant_multiplicative_and_dual.dual_iso.evaluation_pairing.sheafified_determinant_frame_value"]
theorem determinant_dual_evaluation_sheafified_frame_value
    (Y : Scheme.{u}) (r : ℕ) (F : Y.Modules) (U : Y.Opens)
    (e : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅ F.over U)
    (eDual : SheafOfModules.free (R := Y.ringCatSheaf.over U) (ULift.{u} (Fin r)) ≅
      ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)).over U)
    (hMatrix :
      let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
      let P := (Scheme.Modules.toPresheafOfModules Y).obj Fdual
      let Q := (Scheme.Modules.toPresheafOfModules Y).obj F
      let x : ∀ W : Over U, Fin r → P.obj (.op W.left) := fun W j =>
        (eDual.hom.val.app (.op W))
          ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
      let y : ∀ W : Over U, Fin r → Q.obj (.op W.left) := fun W j =>
        (e.hom.val.app (.op W))
          ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))
      ∀ (W : Over U) (j k : Fin r),
        (determinantDualPresheafEvaluation Y F).app' (.op W.left)
          (x W j ⊗ₜ y W k) =
            if j = k then (1 : Y.sheaf.obj.obj (.op W.left)) else 0)
    (hθF :
      ∀ W : Over U,
        (Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible Y r F).1 U e)).hom.val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)) =
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 Y.ringCatSheaf.obj)).unit.app
            ((Scheme.Modules.toPresheafOfModules Y ⋙
              PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F)).app
              (.op W.left)
            (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
              (fun j => (e.hom.val.app (.op W))
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
                  (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))))))
    (hθFdual :
      ∀ W : Over U,
        (Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible Y r
          ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf))).1 U eDual)).hom.val.app
            (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)) =
          ((PresheafOfModules.sheafificationAdjunction
            (𝟙 Y.ringCatSheaf.obj)).unit.app
            ((Scheme.Modules.toPresheafOfModules Y ⋙
              PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj
                ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)))).app (.op W.left)
            (exteriorPower.ιMulti (Y.presheaf.obj (.op W.left)) r
              (fun j => (eDual.hom.val.app (.op W))
                ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
                  (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left)))))) :
    letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
      TauCeti.SheafOfModules.monoidalCategory (Y.sheaf.over U)
    let Fdual : Y.Modules := (ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)
    let D := (SheafOfModules.exteriorPower Y.sheaf r).obj F
    let Ddual := (SheafOfModules.exteriorPower Y.sheaf r).obj Fdual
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
    let θF := Classical.choose ((HodgeAtoms.determinant_line_bundle_invertible Y r F).1 U e)
    let θFdual := Classical.choose
      ((HodgeAtoms.determinant_line_bundle_invertible Y r Fdual).1 U eDual)
    (ρ_ (SheafOfModules.unit (Y.ringCatSheaf.over U))).inv ≫
      (θFdual.hom ⊗ₘ θF.hom) ≫ (SFdual.overTensorIso SF U).inv ≫
      (SheafOfModules.overFunctor Y.ringCatSheaf U).map
        ((β_ SFdual SF).hom ≫ evSheafified) ≫
      (SheafOfModules.overUnitIso (R := Y.sheaf) U).hom =
        𝟙 (SheafOfModules.unit (Y.ringCatSheaf.over U)) := by
  classical
  dsimp only
  letI : MonoidalCategory (SheafOfModules (Y.ringCatSheaf.over U)) :=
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
  letI : (PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal Y.sheaf
  letI : (PresheafOfModules.sheafification
      (𝟙 ((TauCeti.SheafOfModules.ringCatSheaf Y.sheaf).over U).obj)).Monoidal :=
    TauCeti.SheafOfModules.sheafificationMonoidal (Y.sheaf.over U)
  letI : (SheafOfModules.forget (Y.ringCatSheaf.over U)).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal (Y.sheaf.over U)
  letI : (SheafOfModules.forget Y.ringCatSheaf).LaxMonoidal :=
    TauCeti.SheafOfModules.forgetLaxMonoidal Y.sheaf
  erw [sheafifiedDeterminantPairing_braiding_eq Y r F]
  set A := (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj
        ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)) with hAdef
  set B := (Scheme.Modules.toPresheafOfModules Y ⋙
      PresheafOfModulesOfCommRing.exteriorPower (R := Y.sheaf.obj) r).obj F with hBdef
  set d := HodgeAtoms.presheafDeterminantPairing
      ((Scheme.Modules.toPresheafOfModules Y).obj
        ((ihom F).obj (SheafOfModules.unit Y.ringCatSheaf)))
      ((Scheme.Modules.toPresheafOfModules Y).obj F) r
      (determinantDualPresheafEvaluation Y F) with hddef
  set S := PresheafOfModules.sheafification (𝟙 Y.ringCatSheaf.obj) with hSdef
  set p : (S.obj A) ⊗ (S.obj B) ⟶ SheafOfModules.unit Y.ringCatSheaf :=
    Functor.LaxMonoidal.μ S A B ≫ S.map d ≫
      (TauCeti.SheafOfModules.sheafificationIso
        (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf)
        (SheafOfModules.unit
          (TauCeti.SheafOfModules.ringCatSheaf Y.sheaf))).hom with hpdef
  refine unit_pairing_eq_id_of_forget_apply_one (Y.sheaf.over U) _ _ _ _ _ ?_
  intro W
  erw [over_pairing_forget_apply_eq_left Y U _ _ p W _ _]
  erw [hθFdual W, hθF W]
  set xvec := fun j => (eDual.hom.val.app (.op W))
    ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
      (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))) with hxvecdef
  set yvec := fun j => (e.hom.val.app (.op W))
    ((SheafOfModules.ιFree (R := Y.ringCatSheaf.over U) (ULift.up j)).val.app
      (.op W) (1 : Y.ringCatSheaf.obj.obj (.op W.left))) with hyvecdef
  have hpre := congrArg
    (fun (g : A ⊗ B ⟶ 𝟙_ (PresheafOfModules Y.ringCatSheaf.obj)) =>
      g.app' (.op W.left)
        (ModuleCat.exteriorPower.mk xvec ⊗ₜ ModuleCat.exteriorPower.mk yvec))
    (sheafification_pairing_precomp_unit_eq Y A B d)
  simp only [PresheafOfModules.comp_app, ConcreteCategory.comp_apply,
    PresheafOfModulesOfCommRing.tensorHom_app, TensorProduct.map_tmul] at hpre
  refine Eq.trans hpre ?_
  exact presheafDeterminantPairing_mk_eq_one_of_eval_eq Y r F U W xvec yvec
    (fun i j => hMatrix W i j)

end HodgeAtoms
