module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  (R : Sheaf J CommRingCat.{u})

/-- If `E` and `E'` are finite free sheaves of modules with frames `e` and `e'`,
and a pairing `P : E' ⊗ E ⟶ 𝟙_` pairs the two frames as `δ`, then the map
`E' ⟶ ihom E 𝟙_` obtained by currying the braided pairing is an isomorphism. -/
theorem isIso_dualMap_of_free_frames
    {I : Type u} [Finite I]
    (E E' : SheafOfModules.{u} (ringCatSheaf R))
    (e : SheafOfModules.free (R := ringCatSheaf R) I ≅ E)
    (e' : SheafOfModules.free (R := ringCatSheaf R) I ≅ E')
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (hdiag : ∀ i : I,
      ((SheafOfModules.ιFree i ≫ e'.hom) ⊗ₘ
        (SheafOfModules.ιFree i ≫ e.hom)) ≫ P =
        (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom)
    (hoff : ∀ {i j : I}, i ≠ j →
      ((SheafOfModules.ιFree i ≫ e'.hom) ⊗ₘ
        (SheafOfModules.ιFree j ≫ e.hom)) ≫ P = 0) :
    IsIso (curry ((β_ E E').hom ≫ P)) := by
  let D : E' ⟶ (ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) :=
    curry ((β_ E E').hom ≫ P)
  let Q : SheafOfModules.free (R := ringCatSheaf R) I ⊗
      SheafOfModules.free (R := ringCatSheaf R) I ⟶
      𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) :=
    (e'.hom ⊗ₘ e.hom) ≫ P
  have hβrho :
      (β_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom ≫
        (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom =
      (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom := by
    rw [braiding_tensorUnit_right]
    have hLambdaRho :
        (λ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) =
        (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :=
      Iso.ext MonoidalCategory.unitors_equal
    rw [hLambdaRho]
    simp only [Category.assoc]
    rw [Iso.inv_hom_id, Category.comp_id]
  have hinner : ∀ (i l : I),
      (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫
          (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q =
        (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫
          ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I) := by
    intro i l
    have hQcomp :
        (SheafOfModules.ιFree l ⊗ₘ SheafOfModules.ιFree i) ≫
          ((e'.hom ⊗ₘ e.hom) ≫ P) =
        ((SheafOfModules.ιFree l ≫ e'.hom) ⊗ₘ
          (SheafOfModules.ιFree i ≫ e.hom)) ≫ P := by
      rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom]
    have hL :
        (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫
          (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q =
        (β_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
          (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).hom ≫
          (((SheafOfModules.ιFree l ≫ e'.hom) ⊗ₘ
            (SheafOfModules.ιFree i ≫ e.hom)) ≫ P) := by
      simp only [Q]
      rw [← Category.assoc]
      rw [BraidedCategory.braiding_naturality (SheafOfModules.ιFree i)
        (SheafOfModules.ιFree l)]
      rw [Category.assoc]
      rw [hQcomp]
      rfl
    by_cases hli : l = i
    · subst hli
      rw [hL, hdiag l, hβrho]
      exact (TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation (R := R) l).symm
    · rw [hL, hoff (i := l) (j := i) hli]
      rw [TauCeti.SheafOfModules.ιFree_tensorHom_ιFree_evaluation_of_ne (R := R)
        (i := i) (j := l) (Ne.symm hli)]
      simp
  have hbase : ∀ l : I,
      ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
          (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q =
        ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
          ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I) := by
    intro l
    -- Compare maps out of the free module tensored with the unit using the basis.
    have htoBasis : ∀ {X : SheafOfModules.{u} (ringCatSheaf R)}
        (T : SheafOfModules.free (R := ringCatSheaf R) I ⊗
          SheafOfModules.free (R := ringCatSheaf R) I ⟶ X)
        (i : I),
        (SheafOfModules.ιFree i ▷ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
            (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
              T) =
          (SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫ T := by
      intro X T i
      change ((SheafOfModules.ιFree (R := ringCatSheaf R) i ▷
          SheafOfModules.unit (ringCatSheaf R)) ≫
        ((SheafOfModules.free (R := ringCatSheaf R) I) ◁
          SheafOfModules.ιFree (R := ringCatSheaf R) l)) ≫ T =
        (SheafOfModules.ιFree (R := ringCatSheaf R) i ⊗ₘ
          SheafOfModules.ιFree (R := ringCatSheaf R) l) ≫ T
      rw [← MonoidalCategory.tensorHom_def
        (SheafOfModules.ιFree (R := ringCatSheaf R) i)
        (SheafOfModules.ιFree (R := ringCatSheaf R) l)]
    have hred : ∀ (T : SheafOfModules.free (R := ringCatSheaf R) I ⊗
          SheafOfModules.free (R := ringCatSheaf R) I ⟶
          𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) (i : I),
        SheafOfModules.ιFree i ≫
            ((ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                T)) =
          (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫
            ((SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫ T) := by
      intro T i
      calc SheafOfModules.ιFree i ≫
            ((ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                T))
          = (SheafOfModules.ιFree i ≫
              (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv) ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                T) := (Category.assoc _ _ _).symm
        _ = ((ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫
              (SheafOfModules.ιFree i ▷
                (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                T) := by
              rw [MonoidalCategory.rightUnitor_inv_naturality]
              rfl
        _ = (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫
              ((SheafOfModules.ιFree i ▷
                (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
                (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                  T)) := Category.assoc _ _ _
        _ = (ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫
              ((SheafOfModules.ιFree i ⊗ₘ SheafOfModules.ιFree l) ≫ T) := by
              rw [htoBasis T i]
    have hcomp :
        (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
            (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
              (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
                (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q) =
          (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
            (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
              ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
                (SheafOfModules.free (R := ringCatSheaf R) I)) := by
      apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
      intro i
      change SheafOfModules.ιFree i ≫ _ = SheafOfModules.ιFree i ≫ _
      rw [hred ((β_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q) i]
      rw [hred (ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)) i]
      exact congrArg
        ((ρ_ (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))).inv ≫ ·) (hinner i l)
    have hunit : ∀ (g : SheafOfModules.free (R := ringCatSheaf R) I ⊗
          𝟙_ (SheafOfModules.{u} (ringCatSheaf R)) ⟶
          𝟙_ (SheafOfModules.{u} (ringCatSheaf R))),
        (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫
            ((ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫ g) = g := by
      intro g
      rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
          (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q
        = (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫
            ((ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
                  (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q)) :=
              (hunit _).symm
      _ = (ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫
            ((ρ_ (SheafOfModules.free (R := ringCatSheaf R) I)).inv ≫
              (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
                ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
                  (SheafOfModules.free (R := ringCatSheaf R) I))) := by rw [hcomp]
      _ = ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
            ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
              (SheafOfModules.free (R := ringCatSheaf R) I) := hunit _
  have hD : IsIso D := by
    have hu_eq :
        e'.hom ≫ D ≫
            (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
          (TauCeti.ihomUnitIso (SheafOfModules.free (R := ringCatSheaf R) I) (SheafOfModules.free (R := ringCatSheaf R) I)).inv := by
      apply Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan I)
      intro l
      change SheafOfModules.ιFree l ≫
          (e'.hom ≫ D ≫
            (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) =
        SheafOfModules.ιFree l ≫
          (TauCeti.ihomUnitIso (SheafOfModules.free (R := ringCatSheaf R) I) (SheafOfModules.free (R := ringCatSheaf R) I)).inv
      apply MonoidalClosed.uncurry_injective
      have hb : MonoidalClosed.uncurry
          (SheafOfModules.ιFree l ≫
            (TauCeti.ihomUnitIso (SheafOfModules.free (R := ringCatSheaf R) I) (SheafOfModules.free (R := ringCatSheaf R) I)).inv) =
          ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
            ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
              (SheafOfModules.free (R := ringCatSheaf R) I) := by
        rw [MonoidalClosed.uncurry_eq]
        rw [whiskerLeft_comp]
        rw [Category.assoc]
        have hstep :
            ((SheafOfModules.free (R := ringCatSheaf R) I) ◁
                (TauCeti.ihomUnitIso (SheafOfModules.free (R := ringCatSheaf R) I) (SheafOfModules.free (R := ringCatSheaf R) I)).inv) ≫
              (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
                (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
            ε_ (SheafOfModules.free (R := ringCatSheaf R) I)
              (SheafOfModules.free (R := ringCatSheaf R) I) := by
          exact TauCeti.whiskerLeft_ihomUnitIso_inv_comp_ev
            (SheafOfModules.free (R := ringCatSheaf R) I)
            (SheafOfModules.free (R := ringCatSheaf R) I)
        rw [hstep]
      have ha : MonoidalClosed.uncurry
          (SheafOfModules.ιFree l ≫
            (e'.hom ≫ D ≫
              (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) =
          ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ SheafOfModules.ιFree l) ≫
            (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
              (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q := by
        rw [MonoidalClosed.uncurry_eq]
        rw [whiskerLeft_comp]
        rw [Category.assoc]
        have hu :
            ((SheafOfModules.free (R := ringCatSheaf R) I) ◁
              (e'.hom ≫ D ≫
                (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
              (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
                (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
            (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
              (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q := by
          have hDun : MonoidalClosed.uncurry D = (β_ E E').hom ≫ P := by
            dsimp only [D]
            exact MonoidalClosed.uncurry_curry _
          have hTE :
              ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                (e.hom ▷ E') = e.hom ⊗ₘ e'.hom := by
            rw [MonoidalCategory.tensorHom_def]
            exact MonoidalCategory.whisker_exchange e.hom e'.hom
          calc ((SheafOfModules.free (R := ringCatSheaf R) I) ◁
                (e'.hom ≫ D ≫
                  (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
                (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
                  (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
              = (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ D)) ≫
                  (((SheafOfModules.free (R := ringCatSheaf R) I) ◁
                    (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
                    (ihom.ev (SheafOfModules.free (R := ringCatSheaf R) I)).app
                      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) := by
                    simp only [whiskerLeft_comp, Category.assoc]
            _ = (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ D)) ≫
                  ((e.hom ▷ (ihom E).obj
                    (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
                    (ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) := by
                    rw [MonoidalClosed.id_tensor_pre_app_comp_ev e.hom
                      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))]
            _ = ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  ((((SheafOfModules.free (R := ringCatSheaf R) I) ◁ D) ≫
                    (e.hom ▷ (ihom E).obj
                      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
                    (ihom.ev E).app
                      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) := by
                    simp only [Category.assoc]
            _ = ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  (((e.hom ▷ E') ≫ (E ◁ D)) ≫
                    (ihom.ev E).app
                      (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) := by
                    rw [MonoidalCategory.whisker_exchange e.hom D]
            _ = ((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  (e.hom ▷ E') ≫
                    ((β_ E E').hom ≫ P) := by
                    rw [show ((e.hom ▷ E') ≫ (E ◁ D)) ≫
                        (ihom.ev E).app
                          (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) =
                          (e.hom ▷ E') ≫
                            ((E ◁ D) ≫ (ihom.ev E).app
                              (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) from
                          Category.assoc _ _ _]
                    rw [← MonoidalClosed.uncurry_eq D, hDun]
            _ = (((SheafOfModules.free (R := ringCatSheaf R) I) ◁ e'.hom) ≫
                  (e.hom ▷ E')) ≫
                    ((β_ E E').hom ≫ P) := by
                    rw [Category.assoc]
            _ = (e.hom ⊗ₘ e'.hom) ≫ ((β_ E E').hom ≫ P) := by
                    rw [hTE]
            _ = (β_ (SheafOfModules.free (R := ringCatSheaf R) I)
                  (SheafOfModules.free (R := ringCatSheaf R) I)).hom ≫ Q := by
                    rw [← Category.assoc,
                      BraidedCategory.braiding_naturality e.hom e'.hom]
                    simp only [Q, Category.assoc]
        rw [hu]
      rw [ha, hb, hbase l]
    have hcomp : IsIso (e'.hom ≫ D ≫
        (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) := by
      rw [hu_eq]
      infer_instance
    have hcomp2 : IsIso (D ≫
        (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :=
      IsIso.of_isIso_comp_left e'.hom
        (D ≫ (pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
    exact IsIso.of_isIso_comp_right D
      ((pre e.hom).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))
  exact hD

end HodgeAtoms.Stack
