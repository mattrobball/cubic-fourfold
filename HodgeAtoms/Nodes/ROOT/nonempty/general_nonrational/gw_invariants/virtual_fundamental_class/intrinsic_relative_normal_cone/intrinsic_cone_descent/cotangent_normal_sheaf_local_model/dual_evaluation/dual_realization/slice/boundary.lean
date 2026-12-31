module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.dual_realization.slice.chart_dual_comparison.natural
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.sheaf_cochain_dual.api

/-!
# Boundaries in the pullback of the signed dual of a complex, on a chart
-/

public section

set_option autoImplicit false
set_option synthInstance.maxSize 512

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

/-- A signed relation between two maps, solved for the first one. -/
private theorem eq_neg_comp_of_comp_eq {A : Type*} [Category* A] [Preadditive A] {a b c d : A} {x : a ⟶ b}
    (s : b ≅ c) {r : a ⟶ d} {y : d ⟶ c} (h : x ≫ s.hom = -(r ≫ y)) : x = -(r ≫ y ≫ s.inv) := by
  rw [← Category.assoc, ← Preadditive.neg_comp, Iso.eq_comp_inv, h]

/-- The image under an additive functor of a map written as minus a composite. -/
private theorem map_eq_neg_comp {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {a b c d : A} {x : a ⟶ b} {r : a ≅ d} {y : d ⟶ c} {s : c ⟶ b}
    (h : x = -(r.hom ≫ y ≫ s)) : ∃ u : F.obj a ⟶ F.obj d, IsIso u ∧ F.map x = u ≫ F.map y ≫ F.map s := by
  refine ⟨-(F.mapIso r).hom, ⟨-(F.mapIso r).inv, ?_, ?_⟩, ?_⟩
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.hom_inv_id]
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, Iso.inv_hom_id]
  · rw [h, F.map_neg, F.map_comp, F.map_comp, Preadditive.neg_comp]
    rfl

section Global

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w}) (v : RingedToposMorphism R T)

/-- The differential of the signed dual of a complex `P` from degree zero to degree one is minus the dual of the
differential of `P` from degree minus one to degree zero. -/
private theorem sheafCochainDual_d_zero_one (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    ((sheafCochainDual R).obj (op P)).d 0 1 =
      -((CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0 :
          ((sheafCochainDual R).obj (op P)).X 0 ≅
            (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj (op (P.X 0))).hom ≫
        (pre (P.d (-1) 0)).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) ≫
          (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
            ((sheafCochainDual R).obj (op P)).X 1 ≅
              (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj
                (op (P.X (-1)))).inv) := by
  refine eq_neg_comp_of_comp_eq _ ?_
  have h := sheafCochainDual_d R P (-1) 0
  have hid : ∀ (X : SheafOfModules.{w} (ringCatSheaf R)) (hX : X = X),
      ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).mapIso
        (eqToIso hX).op).inv = 𝟙 _ := fun X hX =>
    (congrArg (fun q : X ⟶ X => (MonoidalClosed.internalHom.flip.obj
      (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map q.op) (eqToHom_refl X hX.symm)).trans
        ((MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map_id (op X))
  have h₁ := (congrArg (fun q => ((sheafCochainDual R).obj (op P)).d 0 1 ≫
    (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
      ((sheafCochainDual R).obj (op P)).X 1 ≅ (MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj (op (P.X (-1)))).hom ≫ q) (hid (P.X (-1)) rfl)).trans
          (congrArg (_ ≫ ·) (Category.comp_id _))
  have h₀ := (congrArg (fun q => (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 0 :
      ((sheafCochainDual R).obj (op P)).X 0 ≅ (MonoidalClosed.internalHom.flip.obj
        (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj (op (P.X 0))).hom ≫ q) (hid (P.X 0) rfl)).trans
          (Category.comp_id _)
  refine h₁.symm.trans (h.trans ?_)
  refine (congrArg (fun q => ((-0 + 1 : ℤ).negOnePow : ℤ) • (q ≫ (MonoidalClosed.internalHom.flip.obj
    (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).map (P.d (-1) 0).op)) h₀).trans ?_
  exact neg_one_smul ℤ _

/-- The differential of the pullback of the signed dual of `P` from degree zero to degree one is, up to an
isomorphism in degree zero, the pullback of the dual of the differential of `P`. -/
theorem exists_pulledDual_d_zero_one [(modulePullback R T v).Additive]
    (P : CochainComplex (SheafOfModules.{w} (ringCatSheaf R)) ℤ) :
    ∃ u : (((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).X 0 ⟶
        (modulePullback R T v).obj ((MonoidalClosed.internalHom.flip.obj
          (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj (op (P.X 0))),
      IsIso u ∧ (((modulePullback R T v).mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((sheafCochainDual R).obj (op P))).d 0 1 =
        u ≫ (modulePullback R T v).map ((pre (P.d (-1) 0)).app (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) ≫
          (modulePullback R T v).map
            (CochainComplex.scaleDifferentialXIso _ (fun j ↦ (j + 1).negOnePow) 1 :
              ((sheafCochainDual R).obj (op P)).X 1 ≅
                (MonoidalClosed.internalHom.flip.obj (𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))).obj
                  (op (P.X (-1)))).inv :=
  map_eq_neg_comp (modulePullback R T v) (sheafCochainDual_d_zero_one R P)

end Global

end HodgeAtoms.Stack
