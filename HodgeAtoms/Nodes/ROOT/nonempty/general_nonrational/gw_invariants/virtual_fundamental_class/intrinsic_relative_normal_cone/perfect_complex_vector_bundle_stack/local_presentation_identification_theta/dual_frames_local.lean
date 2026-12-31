module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocalIsomorphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Restriction.Closed
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.dual_frames

public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
  [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local instance sliceMonoidalCategory (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalCategory (R.over X)

local instance sliceSymmetricCategory (R : Sheaf J CommRingCat.{u}) (X : C) :
    SymmetricCategory (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.symmetricCategory (R.over X)

local instance sliceMonoidalClosed (R : Sheaf J CommRingCat.{u}) (X : C) :
    MonoidalClosed (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  TauCeti.SheafOfModules.monoidalClosed (R.over X)

variable (R : Sheaf J CommRingCat.{u})

/-- Restriction of a pairing to the slice over `X`. -/
def overPairing {E E' : SheafOfModules.{u} (ringCatSheaf R)}
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) (X : C) :
    E'.over X ⊗ E.over X ⟶
      𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over X)) :=
  (E'.overTensorIso E X).inv ≫ SheafOfModules.Hom.over P X ≫
    (SheafOfModules.overUnitIso (R := R) X).hom

/-- If frames of `E` and `E'` exist over a cover and the restricted pairing is
diagonal on the frames, then the curried braided pairing is an isomorphism. -/
theorem isIso_dualMap_of_local_free_frames
    {ι : Type u} (X : ι → C) (hX : J.CoversTop X)
    {I : ι → Type u} [∀ i, Finite (I i)]
    (E E' : SheafOfModules.{u} (ringCatSheaf R))
    (P : E' ⊗ E ⟶ 𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    (e : ∀ i, SheafOfModules.free (R := ringCatSheaf (R.over (X i))) (I i) ≅
      E.over (X i))
    (e' : ∀ i, SheafOfModules.free (R := ringCatSheaf (R.over (X i))) (I i) ≅
      E'.over (X i))
    (hdiag : ∀ (i : ι) (k : I i),
      ((SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e' i).hom) ⊗ₘ
        (SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e i).hom)) ≫
        overPairing (R := R) P (X i) =
      (ρ_ (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over (X i))))).hom)
    (hoff : ∀ (i : ι) {k l : I i}, k ≠ l →
      ((SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) k ≫ (e' i).hom) ⊗ₘ
        (SheafOfModules.ιFree (R := ringCatSheaf (R.over (X i))) l ≫ (e i).hom)) ≫
        overPairing (R := R) P (X i) = 0) :
    IsIso (curry ((β_ E E').hom ≫ P)) := by
  let D : E' ⟶ (ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) :=
    curry ((β_ E E').hom ≫ P)
  change IsIso D
  apply SheafOfModules.isIso_of_coversTop hX
  intro i
  let F : SheafOfModules.{u} (ringCatSheaf R) ⥤
      SheafOfModules.{u} ((ringCatSheaf R).over (X i)) :=
    SheafOfModules.overFunctor (ringCatSheaf R) (X i)
  change IsIso (F.map D)
  have hloc :
      IsIso (curry ((β_ (E.over (X i)) (E'.over (X i))).hom ≫
        overPairing (R := R) P (X i))) := by
    apply HodgeAtoms.Stack.isIso_dualMap_of_free_frames (R := R.over (X i))
      (E := E.over (X i)) (E' := E'.over (X i))
      (e := e i) (e' := e' i) (P := overPairing (R := R) P (X i))
    · intro k
      exact hdiag i k
    · intro k l hkl
      exact hoff i hkl
  have hpair :
      Functor.LaxMonoidal.μ F E' E ≫ F.map P ≫ Functor.OplaxMonoidal.η F =
        overPairing (R := R) P (X i) := by
    simp only [overPairing, F, SheafOfModules.overTensorIso_inv,
      SheafOfModules.overUnitIso_hom, SheafOfModules.Hom.over]
  have hcanon :
      F.map D ≫
          (F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
          (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F) =
        curry ((β_ (F.obj E) (F.obj E')).hom ≫ overPairing (R := R) P (X i)) := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_curry]
    rw [MonoidalClosed.uncurry_eq]
    have hb :
        (F.obj E ◁
          ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
            (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F))) ≫
          (ihom.ev (F.obj E)).app
            (𝟙_ (SheafOfModules.{u} ((ringCatSheaf R).over (X i)))) =
        Functor.LaxMonoidal.μ F E
            ((ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
          F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
          Functor.OplaxMonoidal.η F := by
      exact CategoryTheory.Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev
        (F := F) (Y := E)
    have hsplit :
        F.obj E ◁
          (F.map D ≫
            ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
              (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F))) =
        (F.obj E ◁ F.map D) ≫
          (F.obj E ◁
            ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
              (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F))) :=
      MonoidalCategory.whiskerLeft_comp _ _ _
    have hμ :
        (F.obj E ◁ F.map D) ≫
            Functor.LaxMonoidal.μ F E
              ((ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) =
          Functor.LaxMonoidal.μ F E E' ≫ F.map (E ◁ D) := by
      have hnat := Functor.LaxMonoidal.μ_natural F (𝟙 E) D
      rw [F.map_id, id_tensorHom, id_tensorHom] at hnat
      exact hnat
    have hmapD :
        F.map (E ◁ D) ≫
            F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) =
          F.map ((β_ E E').hom ≫ P) := by
      rw [← Functor.map_comp]
      have hDun : MonoidalClosed.uncurry D = (β_ E E').hom ≫ P := by
        dsimp only [D]
        exact MonoidalClosed.uncurry_curry _
      rw [← MonoidalClosed.uncurry_eq D, hDun]
    rw [hsplit, Category.assoc]
    rw [hb]
    calc (F.obj E ◁ F.map D) ≫
          Functor.LaxMonoidal.μ F E
            ((ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
          F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
          Functor.OplaxMonoidal.η F
        = ((F.obj E ◁ F.map D) ≫
            Functor.LaxMonoidal.μ F E
              ((ihom E).obj (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))))) ≫
            F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
            Functor.OplaxMonoidal.η F := by
            simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.μ F E E' ≫ F.map (E ◁ D)) ≫
            F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) ≫
            Functor.OplaxMonoidal.η F := by
            rw [hμ]
      _ = (Functor.LaxMonoidal.μ F E E' ≫
            (F.map (E ◁ D) ≫
              F.map ((ihom.ev E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))))) ≫
            Functor.OplaxMonoidal.η F := by
            simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.μ F E E' ≫
            F.map ((β_ E E').hom ≫ P)) ≫ Functor.OplaxMonoidal.η F := by
            rw [hmapD]
      _ = Functor.LaxMonoidal.μ F E E' ≫
            F.map ((β_ E E').hom ≫ P) ≫ Functor.OplaxMonoidal.η F := by
            simp only [Category.assoc]
      _ = Functor.LaxMonoidal.μ F E E' ≫ F.map (β_ E E').hom ≫
            F.map P ≫ Functor.OplaxMonoidal.η F := by
            rw [Functor.map_comp]
            simp only [Category.assoc]
      _ = (Functor.LaxMonoidal.μ F E E' ≫ F.map (β_ E E').hom) ≫
            F.map P ≫ Functor.OplaxMonoidal.η F := by
            simp only [Category.assoc]
      _ = (β_ (F.obj E) (F.obj E')).hom ≫
            Functor.LaxMonoidal.μ F E' E ≫ F.map P ≫
            Functor.OplaxMonoidal.η F := by
            rw [Functor.Braided.braided (F := F) E E']
            simp only [Category.assoc]
      _ = (β_ (F.obj E) (F.obj E')).hom ≫
            overPairing (R := R) P (X i) := by
            rw [hpair]
  have hIsoIhom : IsIso (F.ihomComparison E) := by
    rw [← SheafOfModules.overIhomComparison_def (R := R) (X := X i) E]
    infer_instance
  have hIsoEta : IsIso (Functor.OplaxMonoidal.η F) := by
    dsimp only [F]
    rw [← SheafOfModules.overUnitIso_hom (R := R) (X := X i)]
    infer_instance
  have hIsoComp :
      IsIso ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
        (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F)) := by
    have h1 : IsIso
        ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))) :=
      (NatTrans.isIso_iff_isIso_app (F.ihomComparison E)).mp hIsoIhom
        (𝟙_ (SheafOfModules.{u} (ringCatSheaf R)))
    have h2 : IsIso ((ihom (F.obj E)).map (Functor.OplaxMonoidal.η F)) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso' h1 h2
  have hIsoMap : IsIso (F.map D) := by
    have hcomp : IsIso (F.map D ≫
        ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
          (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F))) := by
      rw [hcanon]
      exact hloc
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (F.map D)
      ((F.ihomComparison E).app (𝟙_ (SheafOfModules.{u} (ringCatSheaf R))) ≫
        (ihom (F.obj E)).map (Functor.OplaxMonoidal.η F))
      hIsoComp hcomp
  exact hIsoMap

end HodgeAtoms.Stack
