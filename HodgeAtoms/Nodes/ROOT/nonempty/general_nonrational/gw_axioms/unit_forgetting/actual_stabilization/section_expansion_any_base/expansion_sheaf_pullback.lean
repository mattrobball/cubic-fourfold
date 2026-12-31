module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Monoidal.Closed.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.line_space.pullback_curry_comparison
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor
public import TauCeti.AlgebraicGeometry.IdealSheaf.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.compare_dual

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u₁ v₁

/-- A map out of a binary biproduct, postcomposed with a map of binary biproducts, is the
biproduct of the postcomposed maps. -/
theorem biprod_lift_map {C : Type u₁} [Category.{v₁} C] [HasZeroMorphisms C]
    {V W X' Y' Z' : C} [HasBinaryBiproduct W X'] [HasBinaryBiproduct Y' Z']
    (f : V ⟶ W) (g : V ⟶ X') (h : W ⟶ Y') (k : X' ⟶ Z') :
    biprod.lift f g ≫ biprod.map h k = biprod.lift (f ≫ h) (g ≫ k) := by
  apply biprod.hom_ext <;>
    simp [biprod.lift_fst, biprod.lift_snd, biprod.map_fst, biprod.map_snd,
      Category.assoc]

universe u

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- Flat pullback identifies the internal Hom of an ideal sheaf `I` on `X` with the internal
Hom of its inverse-image ideal sheaf `I.comap f` on `Y`: the internal Hom comparison of the
pullback functor is invertible by flatness and finite presentation, `f^* I` and `I.comap f`
agree along flat maps, and `f^* O_X` and `O_Y` agree. -/
noncomputable def idealDualPullbackIso (f : Y ⟶ X) [Flat f] (I : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation] :
    (Scheme.Modules.pullback f).obj
        ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X)) ≅
      (ihom (C := Y.Modules) (I.comap f).sheaf).obj (Scheme.Modules.unit Y) := by
  haveI : IsIso (((Scheme.Modules.pullback f).ihomComparison I.sheaf).app
      (Scheme.Modules.unit X)) :=
    f.isIso_pullback_ihomComparison_app I.sheaf (Scheme.Modules.unit X)
  haveI : IsIso ((MonoidalClosed.pre (inv (I.pullbackSheafHom f))).app
      ((Scheme.Modules.pullback f).obj (Scheme.Modules.unit X))) := by
    refine ⟨(MonoidalClosed.pre (I.pullbackSheafHom f)).app _, ?_, ?_⟩
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        CategoryTheory.IsIso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
    · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
        CategoryTheory.IsIso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app]
  haveI : IsIso ((ihom (I.comap f).sheaf).map (Scheme.Modules.pullbackObjUnitIso f).hom) :=
    inferInstance
  exact ((asIso (((Scheme.Modules.pullback f).ihomComparison I.sheaf).app
      (Scheme.Modules.unit X))).trans
    (asIso ((MonoidalClosed.pre (inv (I.pullbackSheafHom f))).app
      ((Scheme.Modules.pullback f).obj (Scheme.Modules.unit X))))).trans
    (asIso ((ihom (I.comap f).sheaf).map (Scheme.Modules.pullbackObjUnitIso f).hom))

/-- The pullback of the canonical section of `Hom(I, O_X)` along a flat morphism `f : Y ⟶ X`
corresponds to the canonical section of `Hom(I.comap f, O_Y)`, under the identifications
`f^* O_X ≅ O_Y`, `f^* I ≅ I.comap f` and flat base change for internal Homs. -/
theorem idealDualSection_pullback (f : Y ⟶ X) [Flat f] (I : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation] :
    (Scheme.Modules.pullback f).map (idealDualSection I) ≫ (idealDualPullbackIso f I).hom =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (I.comap f) := by
  rw [idealDualSection_def, idealDualSection_def]
  have h := mapDualSection_of_iso (Scheme.Modules.pullback f) I.sheafι (I.comap f).sheafι
    (I.pullbackSheafHom f) (by rw [Scheme.Modules.pullback_η]; exact I.pullbackSheafHom_sheafι f)
  rw [Scheme.Modules.pullback_η] at h
  exact h

/-- Pullback of the expansion sheaf along a flat morphism `f : Y ⟶ X` is the expansion sheaf
of the comap ideal sheaves. -/
noncomputable def expansionSheafPullbackIso (f : Y ⟶ X) [Flat f] (I J : X.IdealSheafData)
    [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    (Scheme.Modules.pullback f).obj (expansionSheaf X I J) ≅
      expansionSheaf Y (I.comap f) (J.comap f) := by
  rw [expansionSheaf_def X I J, expansionSheaf_def Y (I.comap f) (J.comap f)]
  let F := Scheme.Modules.pullback f
  haveI : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩⟩
  haveI : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  haveI : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  let φ : F.obj
        ((ihom (C := X.Modules) I.sheaf).obj (Scheme.Modules.unit X) ⊞
          (ihom (C := X.Modules) J.sheaf).obj (Scheme.Modules.unit X)) ≅
      ((ihom (C := Y.Modules) (I.comap f).sheaf).obj (Scheme.Modules.unit Y) ⊞
        (ihom (C := Y.Modules) (J.comap f).sheaf).obj (Scheme.Modules.unit Y)) :=
    (F.mapBiprod _ _).trans
      (biprod.mapIso (idealDualPullbackIso f I) (idealDualPullbackIso f J))
  have hφ : φ.hom = (F.mapBiprod _ _).hom ≫
        biprod.map (idealDualPullbackIso f I).hom (idealDualPullbackIso f J).hom := rfl
  have hlift : biprod.lift (F.map (idealDualSection I)) (F.map (idealDualSection J)) ≫
        biprod.map (idealDualPullbackIso f I).hom (idealDualPullbackIso f J).hom =
        biprod.lift ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (I.comap f))
          ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (J.comap f)) := by
    rw [biprod_lift_map, idealDualSection_pullback f I, idealDualSection_pullback f J]
  have hpre : (Scheme.Modules.pullbackObjUnitIso f).hom ≫
        biprod.lift (idealDualSection (I.comap f)) (idealDualSection (J.comap f)) =
        biprod.lift ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (I.comap f))
          ((Scheme.Modules.pullbackObjUnitIso f).hom ≫ idealDualSection (J.comap f)) := by
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst]
    · simp only [Category.assoc, biprod.lift_snd]
  have w : F.map (expansionSheafMap X I J) ≫ φ.hom =
      (Scheme.Modules.pullbackObjUnitIso f).hom ≫ expansionSheafMap Y (I.comap f) (J.comap f) := by
    rw [hφ, expansionSheafMap_def X I J, expansionSheafMap_def Y (I.comap f) (J.comap f),
      ← Category.assoc, biprod.map_lift_mapBiprod, hlift, ← hpre]
  exact (PreservesCokernel.iso F (expansionSheafMap X I J)).trans
    (cokernel.mapIso (F.map (expansionSheafMap X I J))
      (expansionSheafMap Y (I.comap f) (J.comap f))
      (Scheme.Modules.pullbackObjUnitIso f) φ w)

end HodgeAtoms.Stack
