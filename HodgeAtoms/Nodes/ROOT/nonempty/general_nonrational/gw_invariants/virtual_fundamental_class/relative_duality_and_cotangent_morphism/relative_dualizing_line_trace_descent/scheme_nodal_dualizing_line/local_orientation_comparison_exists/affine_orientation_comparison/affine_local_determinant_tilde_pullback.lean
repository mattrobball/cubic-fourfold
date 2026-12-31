module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_identification.api
public import StacksFrontier.Homology.TwoTermComplex.LineBaseChange
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Coherence
import Mathlib.LinearAlgebra.ExteriorPower.BaseChange
import Mathlib.Algebra.Category.ModuleCat.ExteriorPower
import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Coherence
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import StacksFrontier.Algebra.Category.ModuleCat.NatTransGeneratedByUnit
import TauCeti.CategoryTheory.Monoidal.Closed.Naturality
import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Counit
import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal
import TauCeti.Algebra.Category.ModuleCat.Monoidal.ChangeOfRings
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.ExteriorPower.Pullback.Affine
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic

public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped MonoidalCategory TensorProduct ChangeOfRings

local instance {R : CommRingCat.{u}} : (tilde.functor R).Monoidal :=
  TauCeti.AlgebraicGeometry.tildeMonoidal

universe u

namespace HodgeAtoms

/-- Pullback of a tilde identification of affine modules along `Spec` of an
algebra map: the associated sheaf of the extended-scalars map is the pullback
of the original associated sheaf, conjugated by the canonical comparison. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.hpulldet1gen"]
theorem hpulldet1gen {M L : Type u} [CommRing M] [CommRing L] [Algebra M L]
    (X Y : ModuleCat.{u} M) (e : X ≅ Y) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap M L)))).mapIso
        ((tilde.functor (CommRingCat.of M)).mapIso e) =
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app X ≪≫
      (tilde.functor (CommRingCat.of L)).mapIso
        ((ModuleCat.extendScalars (algebraMap M L)).mapIso e) ≪≫
      ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap M L))).app Y).symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, ← Functor.comp_map]
  have hnat := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
    (CommRingCat.ofHom (algebraMap M L))).hom.naturality (X := X) (Y := Y) e.hom
  calc (tilde.functor (CommRingCat.of M) ⋙ Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap M L)))).map e.hom
      = ((tilde.functor (CommRingCat.of M) ⋙ Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (algebraMap M L)))).map e.hom ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap M L))).hom.app Y) ≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app Y).inv := by
        simp [Category.assoc]
    _ = ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap M L))).hom.app X ≫
          (ModuleCat.extendScalars (algebraMap M L) ⋙ tilde.functor (CommRingCat.of L)).map e.hom) ≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app Y).inv :=
        congrArg (· ≫ ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso (CommRingCat.ofHom (algebraMap M L))).app Y).inv) hnat
    _ = (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap M L))).hom.app X ≫
          (ModuleCat.extendScalars (algebraMap M L) ⋙ tilde.functor (CommRingCat.of L)).map e.hom ≫
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap M L))).app Y).inv :=
        Category.assoc _ _ _

/-- Extended scalars of a linear equivalence is, after the canonical
identifications of extended scalars with tensor products, its base change. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.extendScalars_mapIso_baseChange"]
theorem extendScalars_mapIso_baseChange {M L : Type u} [CommRing M] [CommRing L]
    [Algebra M L] (X Y : ModuleCat.{u} M) (e : X ≃ₗ[M] Y) :
    (ModuleCat.extendScalars (algebraMap M L)).mapIso e.toModuleIso =
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) X) ≪≫
      ((e.baseChange M L _ _).toModuleIso) ≪≫
      (ModuleCat.extendScalarsAlgebraMapIso (S := L) Y).symm := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]
  calc (ModuleCat.extendScalars (algebraMap M L)).map e.toModuleIso.hom
      = ((ModuleCat.extendScalars (algebraMap M L)).map e.toModuleIso.hom ≫
          (ModuleCat.extendScalarsAlgebraMapIso (S := L) Y).hom) ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L) Y).inv := by
        simp [Category.assoc]
    _ = ((ModuleCat.extendScalarsAlgebraMapIso (S := L) X).hom ≫
          ModuleCat.ofHom (e.toModuleIso.hom.hom.baseChange L)) ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L) Y).inv := by
        rw [ModuleCat.extendScalarsAlgebraMapIso_hom_naturality]
    _ = (ModuleCat.extendScalarsAlgebraMapIso (S := L) X).hom ≫
          ((e.baseChange M L _ _).toModuleIso).hom ≫
        (ModuleCat.extendScalarsAlgebraMapIso (S := L) Y).inv := by
        simp [Category.assoc, LinearEquiv.coe_baseChange, LinearEquiv.toModuleIso_hom]

/-- The canonical `B`-linear identification `B ⊗[A] A ≅ B`. -/
def lidEquivBC : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra A B],
      (ModuleCat.of B (B ⊗[A] A)) ≅ (ModuleCat.of B B) :=
  fun {A B} _ _ _ => (TensorProduct.AlgebraTensorModule.rid A B B).toModuleIso



/-- Pullback compatibility of `affineLocalDeterminantIdentification` along a
composite `ρ ≫ f`: the identification at the composite, for the pulled-back
target sheaves and term identifications transported by the canonical
composition isomorphism, equals the inverse composition isomorphism at the
local determinant line followed by the pullback of the identification at `f`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.ident_pullback"]
theorem ident_pullback {S W P X Y : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
    (hsmooth : SmoothOfRelativeDimension d p) (hd : 1 ≤ d)
    (hi : HodgeAtoms.IsRegularClosedImmersion i)
    (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty
      (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅
        ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
    {f : X ⟶ W} [Flat f] {ρ : Y ⟶ X} [Flat ρ] (D' C' : X.Modules)
    [C'.IsFinitePresentation] :
    letI : IsClosedImmersion i := hi.1
    let α : (TopCat.Sheaf.pullback CommRingCat p.base).obj S.sheaf ⟶ P.sheaf :=
      ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv S.sheaf P.sheaf).symm ⟨p.c⟩
    let Ω : P.Modules := (PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials' α.hom)
    let D := (SheafOfModules.exteriorPower W.sheaf d).obj ((Scheme.Modules.pullback i).obj Ω)
    let C := (SheafOfModules.exteriorPower W.sheaf (d - 1)).obj i.conormal.obj
    ∀ [D.IsQuasicoherent] [C.IsQuasicoherent] [C.IsFinitePresentation] (eD : (Scheme.Modules.pullback f).obj D ≅ D')
      (eC : (Scheme.Modules.pullback f).obj C ≅ C'),
    HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hE (ρ ≫ f)
        ((Scheme.Modules.pullback ρ).obj D') ((Scheme.Modules.pullback ρ).obj C')
        (((Scheme.Modules.pullbackComp ρ f).symm.app D) ≪≫
          (Scheme.Modules.pullback ρ).mapIso eD)
        (((Scheme.Modules.pullbackComp ρ f).symm.app C) ≪≫
          (Scheme.Modules.pullback ρ).mapIso eC) =
      ((Scheme.Modules.pullbackComp ρ f).app
        (HodgeAtoms.localDeterminantLine p i d hsmooth hd hi hE)).symm ≪≫
      (Scheme.Modules.pullback ρ).mapIso
        (HodgeAtoms.affineLocalDeterminantIdentification p i d hsmooth hd hi hE f D' C' eD eC) ≪≫
      asIso (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ) D'
        ((ihom C').obj (𝟙_ X.Modules))) ≪≫
      MonoidalCategory.tensorIso (Iso.refl _)
        (@asIso _ _ _ _ _ (ρ.isIso_pullback_ihomComparison_app C' (𝟙_ X.Modules)) ≪≫
          (ihom ((Scheme.Modules.pullback ρ).obj C')).mapIso
            (Scheme.Modules.pullbackObjUnitIso ρ)) := by
  intro α Ω D C _ _ _ eD eC
  letI : Closed (show W.Modules from C) := inferInstance
  have hprecomp : ∀ {Z : Scheme.{u}} {P Q R : Z.Modules} (a : P ⟶ Q) (b : Q ⟶ R)
      (B : Z.Modules),
      (MonoidalClosed.pre (a ≫ b)).app B =
        (MonoidalClosed.pre b).app B ≫ (MonoidalClosed.pre a).app B := by
    intro Z P Q R a b B
    simp only [MonoidalClosed.pre_map, NatTrans.comp_app]
  have hδ : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ρ ≫ f)) D
        ((ihom C).obj (𝟙_ W.Modules)) =
      (Scheme.Modules.pullbackComp ρ f).inv.app
          (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
        (Scheme.Modules.pullback ρ).map
          (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
            ((ihom C).obj (𝟙_ W.Modules))) ≫
        Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ)
          ((Scheme.Modules.pullback f).obj D)
          (((Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules)))) ≫
        ((Scheme.Modules.pullbackComp ρ f).hom.app D ⊗ₘ
          (Scheme.Modules.pullbackComp ρ f).hom.app
            ((ihom C).obj (𝟙_ W.Modules))) := by
    have h := TauCeti.AlgebraicGeometry.pullbackComp_hom_app_comp_δ (f := ρ) (g := f)
      D ((ihom C).obj (𝟙_ W.Modules))
    calc Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ρ ≫ f)) D
          ((ihom C).obj (𝟙_ W.Modules))
        = (Scheme.Modules.pullbackComp ρ f).inv.app
            (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
          ((Scheme.Modules.pullbackComp ρ f).hom.app
              (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback (ρ ≫ f)) D
              ((ihom C).obj (𝟙_ W.Modules))) := by
          rw [← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]
      _ = (Scheme.Modules.pullbackComp ρ f).inv.app
            (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
          ((Scheme.Modules.pullback ρ).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
              ((ihom C).obj (𝟙_ W.Modules))) ≫
            Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ)
              ((Scheme.Modules.pullback f).obj D)
              (((Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules)))) ≫
            ((Scheme.Modules.pullbackComp ρ f).hom.app D ⊗ₘ
              (Scheme.Modules.pullbackComp ρ f).hom.app
                ((ihom C).obj (𝟙_ W.Modules)))) :=
          congrArg _ h
      _ = (Scheme.Modules.pullbackComp ρ f).inv.app
            (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
          (Scheme.Modules.pullback ρ).map
            (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
              ((ihom C).obj (𝟙_ W.Modules))) ≫
          Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ)
            ((Scheme.Modules.pullback f).obj D)
            (((Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules)))) ≫
          ((Scheme.Modules.pullbackComp ρ f).hom.app D ⊗ₘ
            (Scheme.Modules.pullbackComp ρ f).hom.app
              ((ihom C).obj (𝟙_ W.Modules))) := rfl
  -- The unit-compat transports of the two internal-Hom factors.
  have hunit : (((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
          (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom) ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullbackComp ρ f).hom.app C)).app (𝟙_ Y.Modules) =
      (Scheme.Modules.pullbackComp ρ f).inv.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom :=
    (AlgebraicGeometry.Scheme.Hom.pullback_ihomComparison_app_unit_comp ρ f C).symm
  have hfact2 : (Scheme.Modules.pullback ρ).map
        (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app (𝟙_ Y.Modules) =
      (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (Scheme.Modules.pullback ρ).map ((MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj C')).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom := by
    have h1 := CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app
      (F := Scheme.Modules.pullback ρ) eC.inv (𝟙_ X.Modules)
    have h2 := (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).naturality
      (Scheme.Modules.pullbackObjUnitIso ρ).hom
    have step : (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app (𝟙_ Y.Modules) =
      (Scheme.Modules.pullback ρ).map ((MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj C')).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom := by
      rw [h2, ← Category.assoc, ← h1, Category.assoc]
    exact congrArg _ step
  have hpreC : ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom =
      (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules) := rfl
  have h2 : (Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        ((((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullbackComp ρ f).hom.app C)).app
            (𝟙_ Y.Modules)) =
      (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom := by
    have h := congrArg ((Scheme.Modules.pullbackComp ρ f).hom.app
      ((ihom C).obj (𝟙_ W.Modules)) ≫ ·) hunit
    rw [← Category.assoc
      ((Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)))
      ((Scheme.Modules.pullbackComp ρ f).inv.app ((ihom C).obj (𝟙_ W.Modules)))] at h
    erw [Iso.hom_inv_id_app, Category.id_comp] at h
    exact h
  have hC : (Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        ((((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom) ≫
          ((MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv ≫
            (Scheme.Modules.pullbackComp ρ f).hom.app C)).app (𝟙_ Y.Modules))) =
      (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app (𝟙_ Y.Modules) := by
    have step1 : (Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
          ((((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom) ≫
            ((MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv ≫
              (Scheme.Modules.pullbackComp ρ f).hom.app C)).app (𝟙_ Y.Modules))) =
        ((Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
            ((((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
              (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
                (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom) ≫
              (MonoidalClosed.pre ((Scheme.Modules.pullbackComp ρ f).hom.app C)).app
                (𝟙_ Y.Modules))) ≫
            (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app
              (𝟙_ Y.Modules) := by
      rw [hprecomp]
      simp only [Category.assoc]
    have step2 := congrArg (· ≫ (MonoidalClosed.pre
      ((Scheme.Modules.pullback ρ).map eC.inv)).app (𝟙_ Y.Modules)) h2
    have step3 : ((Scheme.Modules.pullback ρ).map
            (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
              (ihom ((Scheme.Modules.pullback f).obj C)).map
                (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
            (𝟙_ X.Modules)) ≫
          (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
            (Scheme.Modules.pullbackObjUnitIso ρ).hom) ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app
            (𝟙_ Y.Modules) =
        (Scheme.Modules.pullback ρ).map
            (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
              (ihom ((Scheme.Modules.pullback f).obj C)).map
                (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
          (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
            (𝟙_ X.Modules)) ≫
          (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
            (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
          (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app
            (𝟙_ Y.Modules) := by
      simp only [Category.assoc]
    exact step1.trans (step2.trans step3)
  rw [HodgeAtoms.affineLocalDeterminantIdentification_eq,
    HodgeAtoms.affineLocalDeterminantIdentification_eq]
  dsimp only
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, MonoidalCategory.tensorIso_hom, asIso_hom,
    Iso.symm_hom, Functor.map_comp, Category.assoc]
  erw [hδ]
  simp only [Category.assoc]
  have heqnat2 : ((Scheme.Modules.pullback (ρ ≫ f)).mapIso
        (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE))).hom ≫
      (Scheme.Modules.pullbackComp ρ f).inv.app (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
      (Scheme.Modules.pullback ρ).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
        ((ihom C).obj (𝟙_ W.Modules))) =
    (Scheme.Modules.pullbackComp ρ f).inv.app
        (HodgeAtoms.localDeterminantLine p i d hsmooth hd hi hE) ≫
      (Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullback f).map
        (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE)).hom) ≫
      (Scheme.Modules.pullback ρ).map (Functor.OplaxMonoidal.δ (Scheme.Modules.pullback f) D
        ((ihom C).obj (𝟙_ W.Modules))) := by
    have hnat := (Scheme.Modules.pullbackComp ρ f).inv.naturality
      (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE)).hom
    calc ((Scheme.Modules.pullback (ρ ≫ f)).mapIso
            (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE))).hom ≫
          (Scheme.Modules.pullbackComp ρ f).inv.app (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
          (Scheme.Modules.pullback ρ).map (Functor.OplaxMonoidal.δ
            (Scheme.Modules.pullback f) D ((ihom C).obj (𝟙_ W.Modules)))
        = (Scheme.Modules.pullback (ρ ≫ f)).map
            (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE)).hom ≫
          (Scheme.Modules.pullbackComp ρ f).inv.app (D ⊗ ((ihom C).obj (𝟙_ W.Modules))) ≫
          (Scheme.Modules.pullback ρ).map (Functor.OplaxMonoidal.δ
            (Scheme.Modules.pullback f) D ((ihom C).obj (𝟙_ W.Modules))) := rfl
      _ = (Scheme.Modules.pullbackComp ρ f).inv.app
            (HodgeAtoms.localDeterminantLine p i d hsmooth hd hi hE) ≫
          (Scheme.Modules.pullback ρ).map ((Scheme.Modules.pullback f).map
            (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE)).hom) ≫
          (Scheme.Modules.pullback ρ).map (Functor.OplaxMonoidal.δ
            (Scheme.Modules.pullback f) D ((ihom C).obj (𝟙_ W.Modules))) := by
          rw [← Category.assoc]
          erw [hnat, Category.assoc]
  have hnat := (Scheme.Modules.pullbackComp ρ f).inv.naturality
    (eqToIso (HodgeAtoms.localDeterminantLine_eq p i d hsmooth hd hi hE)).hom
  simp only [← Category.assoc]
  erw [hnat]
  simp only [Category.assoc, Functor.comp_map]
  simp only [MonoidalCategory.tensorHom_comp_tensorHom]
  have hD : (Scheme.Modules.pullbackComp ρ f).hom.app D ≫
      ((Scheme.Modules.pullbackComp ρ f).symm.app D).hom ≫
      (Scheme.Modules.pullback ρ).map eD.hom =
    (Scheme.Modules.pullback ρ).map eD.hom := by
    rw [← Category.assoc]
    erw [Iso.hom_inv_id_app, Category.id_comp]
  erw [hD]
  have hC2 : (Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫
        (((Scheme.Modules.pullback (ρ ≫ f)).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback (ρ ≫ f)).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso (ρ ≫ f)).hom ≫
          ((MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv ≫
            (Scheme.Modules.pullbackComp ρ f).hom.app C)).app (𝟙_ Y.Modules))) =
      (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison ((Scheme.Modules.pullback f).obj C)).app
          (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj ((Scheme.Modules.pullback f).obj C))).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom ≫
        (MonoidalClosed.pre ((Scheme.Modules.pullback ρ).map eC.inv)).app (𝟙_ Y.Modules) :=
    (congrArg ((Scheme.Modules.pullbackComp ρ f).hom.app ((ihom C).obj (𝟙_ W.Modules)) ≫ ·)
      (Category.assoc _ _ _).symm).trans hC
  erw [hC2]
  erw [hfact2]
  have hmapcomp : (Scheme.Modules.pullback ρ).map
        (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
      (Scheme.Modules.pullback ρ).map ((MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
      (((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
      (ihom ((Scheme.Modules.pullback ρ).obj C')).map
        (Scheme.Modules.pullbackObjUnitIso ρ).hom =
    (Scheme.Modules.pullback ρ).map
      ((((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
        (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules)) ≫
      (((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
      (ihom ((Scheme.Modules.pullback ρ).obj C')).map
        (Scheme.Modules.pullbackObjUnitIso ρ).hom := by
    rw [← Category.assoc, ← Functor.map_comp]
  erw [hmapcomp]
  have hfact3 : (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
        (ihom ((Scheme.Modules.pullback f).obj C)).map
          (Scheme.Modules.pullbackObjUnitIso f).hom) ≫
      (MonoidalClosed.pre eC.inv).app (𝟙_ X.Modules) =
    ((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
      (ihom ((Scheme.Modules.pullback f).obj C)).map
        (Scheme.Modules.pullbackObjUnitIso f).hom ≫
      ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom := by
    rw [hpreC]
    exact Category.assoc _ _ _
  erw [hfact3]
  have htens : (Scheme.Modules.pullback ρ).map eD.hom ⊗ₘ
      ((Scheme.Modules.pullback ρ).map
        (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom ≫
          ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom) ≫
        (((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
        (ihom ((Scheme.Modules.pullback ρ).obj C')).map
          (Scheme.Modules.pullbackObjUnitIso ρ).hom) =
    ((Scheme.Modules.pullback ρ).map eD.hom ⊗ₘ
      (Scheme.Modules.pullback ρ).map
        (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
          (ihom ((Scheme.Modules.pullback f).obj C)).map
            (Scheme.Modules.pullbackObjUnitIso f).hom ≫
          ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom)) ≫
      (𝟙 ((Scheme.Modules.pullback ρ).obj D') ⊗ₘ
        ((((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
          (ihom ((Scheme.Modules.pullback ρ).obj C')).map
            (Scheme.Modules.pullbackObjUnitIso ρ).hom)) := by
    rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  erw [htens]
  have hδnat : (Scheme.Modules.pullback ρ).map
        (eD.hom ⊗ₘ
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom)) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ) D' ((ihom C').obj (𝟙_ X.Modules)) =
    Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ)
        ((Scheme.Modules.pullback f).obj D)
        ((Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules))) ≫
      ((Scheme.Modules.pullback ρ).map eD.hom ⊗ₘ
        (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom)) :=
    (Functor.OplaxMonoidal.δ_natural _ _ _).symm
  have hδnat2 : Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ)
        ((Scheme.Modules.pullback f).obj D)
        ((Scheme.Modules.pullback f).obj ((ihom C).obj (𝟙_ W.Modules))) ≫
      ((Scheme.Modules.pullback ρ).map eD.hom ⊗ₘ
        (Scheme.Modules.pullback ρ).map
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom)) ≫
      (𝟙 ((Scheme.Modules.pullback ρ).obj D') ⊗ₘ
        ((((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
          (ihom ((Scheme.Modules.pullback ρ).obj C')).map
            (Scheme.Modules.pullbackObjUnitIso ρ).hom)) =
    (Scheme.Modules.pullback ρ).map
        (eD.hom ⊗ₘ
          (((Scheme.Modules.pullback f).ihomComparison C).app (𝟙_ W.Modules) ≫
            (ihom ((Scheme.Modules.pullback f).obj C)).map
              (Scheme.Modules.pullbackObjUnitIso f).hom ≫
            ((MonoidalClosed.internalHom.mapIso eC.symm.op).app (𝟙_ X.Modules)).hom)) ≫
      Functor.OplaxMonoidal.δ (Scheme.Modules.pullback ρ) D' ((ihom C').obj (𝟙_ X.Modules)) ≫
      (𝟙 ((Scheme.Modules.pullback ρ).obj D') ⊗ₘ
        ((((Scheme.Modules.pullback ρ).ihomComparison C').app (𝟙_ X.Modules)) ≫
          (ihom ((Scheme.Modules.pullback ρ).obj C')).map
            (Scheme.Modules.pullbackObjUnitIso ρ).hom)) :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) hδnat.symm)).trans (Category.assoc _ _ _)
  erw [hδnat2]
  simp only [Category.assoc, Iso.refl_hom, Functor.mapIso_hom]
  rfl

/-- First half of `detFactor_pullback`: pulling the exterior-power comparison
along the composite `Spec (A → B) ≫ f` agrees with the composition isomorphism,
the pullback of the comparison along `f`, the comparison along `Spec (A → B)`
at the associated sheaf, and the exterior power of the transported term
identification. -/
private theorem detFactor_pullback_part1 {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison
        (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) n).app E) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).mapIso
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app E) ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso v) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).symm
    =
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
        ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).mapIso e)) ≪≫
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
        ((tilde.functor (CommRingCat.of A)).obj M)) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).mapIso
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso v) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).symm) := by
  apply Iso.ext
  simp only [Iso.trans_hom, asIso_hom]
  calc (Scheme.Modules.pullbackExteriorPowerComparison
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) n).app E ≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
          ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app E ≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
            (tilde.functor (CommRingCat.of B)).map v.hom) ≫
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv
      = (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison
            (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
            ((Scheme.Modules.pullback f).obj E) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv := by
        erw [show (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app E ≫
              (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) =
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app E) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) from
          CategoryTheory.Functor.map_comp _ _ _]
        erw [Category.assoc ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app E))
          ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom))
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv]
        erw [← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison
            (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) n).app E)
          ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app E)) _,
          TauCeti.AlgebraicGeometry.pullbackExteriorPowerComparison_comp
            (Spec.map (CommRingCat.ofHom (algebraMap A B))) f n E]
        erw [Category.assoc, Category.assoc]
    _ = (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison
            (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
            ((tilde.functor (CommRingCat.of A)).obj M) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv := by
        have hnat := ((Scheme.Modules.pullbackExteriorPowerComparison
          (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).naturality e.hom).symm
        erw [show (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) =
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) from
          CategoryTheory.Functor.map_comp _ _ _]
        erw [Category.assoc ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom))
          ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom))
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv]
        erw [← Category.assoc ((Scheme.Modules.pullbackExteriorPowerComparison
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
              ((Scheme.Modules.pullback f).obj E))
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
              ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map e.hom))
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
              ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                  (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
                (tilde.functor (CommRingCat.of B)).map v.hom) ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv), hnat]
        erw [CategoryTheory.Functor.comp_map,
          Category.assoc ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
              ((SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom))
            ((Scheme.Modules.pullbackExteriorPowerComparison
              (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
              ((tilde.functor (CommRingCat.of A)).obj M))
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
              ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                  (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
                (tilde.functor (CommRingCat.of B)).map v.hom) ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv),
          ← CategoryTheory.Functor.map_comp_assoc]

/-- The tilde exterior-power comparison at extended scalars, named once so the
statements below do not re-elaborate it at each occurrence. -/
private abbrev tildeExtIsoBC {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (n : ℕ) (M : ModuleCat.{u} (CommRingCat.of A)) :=
  TauCeti.AlgebraicGeometry.tildeExteriorPowerIso (R := CommRingCat.of B) n
    ((ModuleCat.extendScalars (algebraMap A B)).obj M)

/-- First third of `detFactor_pullback_part2`: compose the pulled-back tilde exterior-power comparison with the exterior-power comparison along `Spec (A → B)` at the associated sheaf, using `pullback_tildeExteriorPowerIso_hom`. -/
private theorem detFactor_pullback_part2a {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
      (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
          (Scheme.Modules.pullbackExteriorPowerComparison
            (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
            ((tilde.functor (CommRingCat.of A)).obj M) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
                (CommRingCat.ofHom (algebraMap A B))).hom.app M ≫
              (tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv
    =
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
          (tildeExtIsoBC n M).hom ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv := by
  have hmid : (Scheme.Modules.pullbackExteriorPowerComparison
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
        ((tilde.functor (CommRingCat.of A)).obj M) ≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).hom.app M) =
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
      (tilde.functor (CommRingCat.of B)).map
        (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
      (tildeExtIsoBC n M).hom := by
    -- Precompose `pullback_tildeExteriorPowerIso_hom` with `map(inv)`, then cancel
    -- via `Iso.map_inv_hom_id_assoc`.
    have hnat := TauCeti.AlgebraicGeometry.pullback_tildeExteriorPowerIso_hom
      (CommRingCat.ofHom (algebraMap A B)) n M
    have hpre :=
      congrArg
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫ ·)
        hnat
    refine (Eq.trans ?cancel hpre).trans ?rhs
    · -- cancel: LHS = map(inv) ≫ map(hom) ≫ comparison ≫ EP.map
      exact (CategoryTheory.Iso.inv_hom_id_map_assoc
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M)
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))))
        ((Scheme.Modules.pullbackExteriorPowerComparison
            (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app (tilde M) ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app M))).symm
    · simp only [tildeExtIsoBC]
      rfl
  -- Outer reassociation: split maps of composites, insert `hmid`, regroup.
  have hEP := CategoryTheory.Functor.map_comp
    (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n)
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).hom.app M)
    ((tilde.functor (CommRingCat.of B)).map v.hom)
  -- map(a ≫ b) ≫ map c = map (a ≫ b ≫ c)
  have hpull :
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
            (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv =
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
          ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
            (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) :=
    ((CategoryTheory.Functor.map_comp
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))))
        ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom)
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv).symm.trans
      (congrArg
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map)
        (Category.assoc _ _ _)))
  -- Split EP.map of the composite, insert hmid, then hpull.
  rw [hEP]
  have hmid' :=
    congrArg
      (fun mid =>
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
          mid ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv)
      hmid
  have hpull' :=
    congrArg
      (fun t =>
        (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          t ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
          (tildeExtIsoBC n M).hom ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv)
      hpull
  -- goal LHS = hmid'.LHS [assoc] = hmid'.RHS = hpull'.LHS = hpull'.RHS = goal RHS
  refine (Eq.trans ?lhsEq hmid').trans hpull'
  -- `congr` closes the residual association difference.
  congr 1

/-- Second third of `detFactor_pullback_part2`: naturality of the tilde exterior-power comparison along the term identification `v` cancels the comparison at the extended scalars against its inverse at `N`. -/
private theorem detFactor_pullback_part2b {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
          (tildeExtIsoBC n M).hom ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).map
            ((tilde.functor (CommRingCat.of B)).map v.hom) ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).inv
    =
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
          (tildeExtIsoBC n M).hom ≫
          (tildeExtIsoBC n M).inv ≫
          (tilde.functor (CommRingCat.of B)).map
            (v.toLinearEquiv.exteriorPower n).toModuleIso.hom := by
  have hmap : ModuleCat.exteriorPower.map v.hom n =
      (v.toLinearEquiv.exteriorPower n).toModuleIso.hom := by
    rw [LinearEquiv.toModuleIso_hom, LinearEquiv.exteriorPower_toLinearMap]
    rfl
  have h := congrArg (fun t =>
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
        ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) ≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
      (tilde.functor (CommRingCat.of B)).map
        (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
      (tildeExtIsoBC n M).hom ≫ t)
    (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso_inv_naturality n v.hom)
  simp only [hmap] at h
  have hsplit : (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
      ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
        (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) =
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        ((SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
        (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv := by
    erw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp]
  conv at h =>
    rhs
    rw [hsplit]
  exact h

/-- Final third of `detFactor_pullback_part2`: merge the three pullback maps into one map of the composite, matching the grouped factor identification along `f`. -/
private theorem detFactor_pullback_part2c {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
          (tildeExtIsoBC n M).hom ≫
          (tildeExtIsoBC n M).inv ≫
          (tilde.functor (CommRingCat.of B)).map
            (v.toLinearEquiv.exteriorPower n).toModuleIso.hom
    =
    (Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).inv.app
            ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).map
            ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E ≫
              (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).map e.hom ≫
              (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).inv) ≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).hom.app (M.exteriorPower n) ≫
          (tilde.functor (CommRingCat.of B)).map
            ((TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
              (v.toLinearEquiv.exteriorPower n).toModuleIso.hom) := by
  erw [Iso.hom_inv_id_assoc, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]

/-- Second half of `detFactor_pullback`: the composition isomorphism followed
by the pullback of the exterior-power comparison along `f` and the term
identification, the exterior-power comparison along `Spec (A → B)` at the
associated sheaf, and the exterior power of the transported identification
equals the composition isomorphism followed by the pullback of the full
exterior-power factor identification along `f`, the canonical comparison at
the exterior power, and `tilde` of the scalar-extension exterior power
isomorphism composed with the exterior power of the identification. -/
private theorem detFactor_pullback_part2 {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
        ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).mapIso e)) ≪≫
    (asIso ((Scheme.Modules.pullbackExteriorPowerComparison
        (Spec.map (CommRingCat.ofHom (algebraMap A B))) n).app
        ((tilde.functor (CommRingCat.of A)).obj M)) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).mapIso
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso v) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).symm)
    =
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
        ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).symm)) ≪≫
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app (M.exteriorPower n) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M ≪≫
          (v.toLinearEquiv.exteriorPower n).toModuleIso))
:= by
  apply Iso.ext
  simp only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom]
  simp only [Category.assoc]
  exact (detFactor_pullback_part2a n M N v e).trans
    ((detFactor_pullback_part2b n M N v e).trans (detFactor_pullback_part2c n M N v e))

/-- Pullback compatibility of one determinant factor: the exterior-power
factor identification along the composite `Spec (A → B) ≫ f`, for a term
identification transported to an arbitrary `B`-module `N` along an isomorphism
`v` from the extended scalars of `M`, equals the composition isomorphism
followed by the pullback of the factor identification along `f`, the canonical
comparison at the exterior power, and `tilde` of the scalar-extension exterior
power isomorphism composed with the exterior power of `v`. -/
private theorem detFactor_pullback {W : Scheme.{u}} {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    {f : Spec (CommRingCat.of A) ⟶ W} [Flat f] (n : ℕ)
    {E : W.Modules} [E.IsQuasicoherent] (M : ModuleCat.{u} (CommRingCat.of A))
    (N : ModuleCat.{u} (CommRingCat.of B))
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj M ≅ N)
    (e : (Scheme.Modules.pullback f).obj E ≅
      (tilde.functor (CommRingCat.of A)).obj M) :
    asIso ((Scheme.Modules.pullbackExteriorPowerComparison
        (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f) n).app E) ≪≫
      (SheafOfModules.exteriorPower (Spec (CommRingCat.of B)).sheaf n).mapIso
        (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app E) ≪≫
          (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
            (CommRingCat.ofHom (algebraMap A B))).app M ≪≫
          (tilde.functor (CommRingCat.of B)).mapIso v) ≪≫
      (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n N).symm
    =
    ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app
        ((SheafOfModules.exteriorPower W.sheaf n).obj E) ≪≫
      (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (asIso ((Scheme.Modules.pullbackExteriorPowerComparison f n).app E) ≪≫
          (SheafOfModules.exteriorPower (Spec (CommRingCat.of A)).sheaf n).mapIso e ≪≫
          (TauCeti.AlgebraicGeometry.tildeExteriorPowerIso n M).symm)) ≪≫
    ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app (M.exteriorPower n) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M ≪≫
          (v.toLinearEquiv.exteriorPower n).toModuleIso)) := by
  exact (detFactor_pullback_part1 n M N v e).trans (detFactor_pullback_part2 n M N v e)

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

/-- Tensor compatibility follows by testing the second variable at the free module of rank one. -/
private theorem moduleTensor_of_unit {R : Type u} [CommRing R] {D : Type*} [Category* D]
    [MonoidalCategory D] [MonoidalClosed D]
    (F G : ModuleCat.{u} R ⥤ D) [F.Monoidal] [G.Monoidal]
    [Limits.PreservesColimitsOfSize.{u,u} F] (t : F ⟶ G)
    (h : ε F ≫ t.app (𝟙_ _) = ε G) (X Y : ModuleCat.{u} R) :
    μ F X Y ≫ t.app (X ⊗ Y) = (t.app X ⊗ₘ t.app Y) ≫ μ G X Y := by
  let α : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
    { app Z := μ F X Z ≫ t.app (X ⊗ Z)
      naturality Z W g := by
        change F.obj X ◁ F.map g ≫ _ = _ ≫ G.map (X ◁ g)
        rw [μ_natural_right_assoc, t.naturality, Category.assoc] }
  let β : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
    { app Z := (t.app X ⊗ₘ t.app Z) ≫ μ G X Z
      naturality Z W g := by
        change F.obj X ◁ F.map g ≫ _ = _ ≫ G.map (X ◁ g)
        rw [Category.assoc, ← μ_natural_right, ← Category.assoc, ← Category.assoc,
          ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
          Category.id_comp, Category.comp_id, t.naturality] }
  suffices α = β from congrArg (fun z => z.app Y) this
  apply Stacks.ModuleCat.natTrans_ext_of_eq_app_self_of_preservesColimits
  change μ F X (𝟙_ _) ≫ t.app (X ⊗ 𝟙_ _) = (t.app X ⊗ₘ t.app (𝟙_ _)) ≫ μ G X (𝟙_ _)
  rw [← cancel_epi (F.obj X ◁ ε F), ← id_tensorHom,
    ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, h,
    Category.id_comp, tensorHom_ε_comp_μ, tensorHom_ε_comp_μ,
    Category.assoc, Category.assoc, t.naturality, ← Category.assoc,
    rightUnitor_naturality, whiskerRight_id]
  simp only [Category.assoc, Category.id_comp, Iso.inv_hom_id_assoc]

open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry in
private theorem tildePullback_unit_app {R S : CommRingCat.{u}} (φ : R ⟶ S) :
    (tildeFunctorCompPullbackIso φ).hom.app (𝟙_ (ModuleCat R)) =
    (Scheme.Modules.pullback (Spec.map φ)).map (tildeSelf (R := R)).hom ≫
      (Scheme.Modules.pullbackObjUnitIso (Spec.map φ)).hom ≫ (tildeSelf (R := S)).inv ≫
      (tilde.functor S).map (ε (ModuleCat.extendScalars φ.hom)) := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).homEquiv _ _).injective
  erw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Scheme.Modules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitIso_hom]
  apply (tilde.adjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit]
  ext
  refine (tildeFunctorCompPullbackIso_hom_app_unit_toOpen φ (ModuleCat.of R R) (1 : R)).trans ?_
  refine (moduleSpecΓFunctor_map_tilde_map (ε (ModuleCat.extendScalars φ.hom)) (1 : S) |>.trans
    (congrArg (tilde.toTildeΓNatIso.hom.app _) (ModuleCat.extendScalars_ε_apply φ.hom 1))).symm.trans ?_
  have h : (Scheme.ΓSpecIso S).inv 1 =
      (Spec.map φ).app ⊤ ((Scheme.ΓSpecIso R).inv 1) := by
    rw [map_one, map_one, map_one]
    rfl
  exact congrArg (fun x : Γ(Spec S, ⊤) =>
    (tilde.map (ε (ModuleCat.extendScalars φ.hom))).val.app (.op ⊤) x) h

/-- The canonical comparison between pullback along `Spec (A → B)` of the
associated sheaf and the associated sheaf of extended scalars is monoidal for
the unit comparison: pulling back the unit comparison of the associated-sheaf
functor and then applying the comparison at the unit module equals the inverse
unit comparison of pullback along `Spec (A → B)`, followed by the unit
comparison of the associated-sheaf functor at `Spec B` and the associated sheaf
of the unit comparison of extended scalars. -/
private theorem tildeCompPullbackIso_ε_pullback {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (@CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of A)) TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app (𝟙_ (ModuleCat (CommRingCat.of A))) =
    (CategoryTheory.Functor.Monoidal.εIso
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))))).symm ≪≫
      @CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of B)) TauCeti.AlgebraicGeometry.tildeMonoidal ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (CategoryTheory.Functor.Monoidal.εIso
          (ModuleCat.extendScalars (algebraMap A B))) := by
  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv,
    Scheme.Modules.pullback_η]
  let φ := CommRingCat.ofHom (algebraMap A B)
  have h (R S : CommRingCat.{u}) (ψ : R ⟶ S) :
      (Scheme.Modules.pullback (Spec.map ψ)).map (ε (tilde.functor R)) ≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso ψ).hom.app (𝟙_ (ModuleCat R)) =
      (Scheme.Modules.pullbackObjUnitIso (Spec.map ψ)).hom ≫
        ε (tilde.functor S) ≫ (tilde.functor S).map (ε (ModuleCat.extendScalars ψ.hom)) := by
    rw [tildePullback_unit_app ψ, TauCeti.AlgebraicGeometry.tilde_ε,
      TauCeti.AlgebraicGeometry.tilde_ε]
    erw [← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact h _ _ φ

/-- The canonical comparison between pullback along `Spec (A → B)` of the
associated sheaf and the associated sheaf of extended scalars is monoidal for
the tensor comparison, in the form needed for determinant identifications:
pulling back the tensor comparison of the associated-sheaf functor and then
applying the comparison at a tensor product equals the pullback tensor
comparison, the tensor product of the comparisons, the tensor comparison of
the associated-sheaf functor at extended scalars, and the associated sheaf of
the tensor comparison of extended scalars. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.tildeCompPullbackIso_μ_pullback"]
theorem tildeCompPullbackIso_μ_pullback {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (X Y : ModuleCat.{u} (CommRingCat.of A)) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
        (@CategoryTheory.Functor.Monoidal.μIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of A)) TauCeti.AlgebraicGeometry.tildeMonoidal X Y) ≪≫
      (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
        (CommRingCat.ofHom (algebraMap A B))).app (X ⊗ Y) =
    asIso (CategoryTheory.Functor.OplaxMonoidal.δ
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B))))
        (tilde X) (tilde Y)) ≪≫
      MonoidalCategory.tensorIso
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app X)
        ((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app Y) ≪≫
      @CategoryTheory.Functor.Monoidal.μIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of B)) TauCeti.AlgebraicGeometry.tildeMonoidal
        ((ModuleCat.extendScalars (algebraMap A B)).obj X)
        ((ModuleCat.extendScalars (algebraMap A B)).obj Y) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (CategoryTheory.Functor.Monoidal.μIso
          (ModuleCat.extendScalars (algebraMap A B)) X Y) := by
  let φ := CommRingCat.ofHom (algebraMap A B)
  let : (Scheme.Modules.pullback (Spec.map φ)).Monoidal :=
    (AlgebraicGeometry.Scheme.Modules.pullbackBraided (Spec.map φ)).toMonoidal
  let : (tilde.functor (CommRingCat.of A)).Monoidal :=
    TauCeti.AlgebraicGeometry.tildeMonoidal
  let : (tilde.functor (CommRingCat.of B)).Monoidal :=
    TauCeti.AlgebraicGeometry.tildeMonoidal
  -- Use the regular module to reduce tensor compatibility to the unit calculation.

  apply Iso.ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    CategoryTheory.Functor.Monoidal.μIso_hom]
  let F := tilde.functor (CommRingCat.of A) ⋙ Scheme.Modules.pullback (Spec.map φ)
  let G := ModuleCat.extendScalars φ.hom ⋙ tilde.functor (CommRingCat.of B)
  let t : F ⟶ G := (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ).hom
  have hu : ε F ≫ t.app (𝟙_ _) = ε G := by
    dsimp only [F, G, comp_ε]
    have he := congrArg Iso.hom (tildeCompPullbackIso_ε_pullback (A := A) (B := B))
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at he
    erw [Category.assoc, he, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
  let : Limits.PreservesColimitsOfSize.{u,u} F :=
    ((tilde.adjunction (R := CommRingCat.of A)).comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).leftAdjoint_preservesColimits
  have ht := moduleTensor_of_unit F G t hu X Y
  dsimp only [F, G, comp_μ] at ht
  erw [← cancel_epi (μ (Scheme.Modules.pullback (Spec.map φ)) (tilde X) (tilde Y)),
    ← Category.assoc, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
  exact ht

/-- Extended scalars of a tensor product of modules, identified through the
canonical `B ⊗[A] A ≅ B` comparison, is the tensor product of the extended
scalars: the canonical base-change distributivity isomorphism, conjugated by
the canonical identifications of extended scalars with tensor products, is the
tensor comparison of extended scalars followed by the tensor product of those
identifications. -/
private theorem distribBaseChange_extendScalars {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (X Y : ModuleCat.{u} (CommRingCat.of A)) :
    ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y) ≪≫
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B X Y).toModuleIso =
    (CategoryTheory.Functor.Monoidal.μIso
        (ModuleCat.extendScalars (algebraMap A B)) X Y).symm ≪≫
      MonoidalCategory.tensorIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) X)
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y) := by
  apply Iso.ext
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  have hx : ∀ w : B ⊗[A] (↥X ⊗[A] ↥Y),
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y) ≪≫
        (TensorProduct.AlgebraTensorModule.distribBaseChange A B X Y).toModuleIso).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y)).inv w) =
      ((CategoryTheory.Functor.Monoidal.μIso
          (ModuleCat.extendScalars (algebraMap A B)) X Y).symm ≪≫
        MonoidalCategory.tensorIso (ModuleCat.extendScalarsAlgebraMapIso (S := B) X)
          (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y)).hom
          ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y)).inv w) := by
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul s y =>
        induction y using TensorProduct.inductionOn with
        | tmul a b =>
            set w : ↥(((ModuleCat.extendScalars (algebraMap A B)).obj X ⊗
                (ModuleCat.extendScalars (algebraMap A B)).obj Y : ModuleCat B)) :=
              (s ⊗ₜ[A] a) ⊗ₜ[B] ((1 : B) ⊗ₜ[A] b) with hw
            have hμhom : (CategoryTheory.Functor.Monoidal.μIso
                  (ModuleCat.extendScalars (algebraMap A B)) X Y).hom w =
              s ⊗ₜ[A, algebraMap A B] (a ⊗ₜ[A] b) := by
              rw [hw]
              erw [CategoryTheory.Functor.Monoidal.μIso_hom,
                ModuleCat.extendScalars_μ_tmul (algebraMap A B) X Y s 1 a b, mul_one]
            have hμinv := congrArg (CategoryTheory.Functor.Monoidal.μIso
              (ModuleCat.extendScalars (algebraMap A B)) X Y).inv hμhom
            have hcc : (CategoryTheory.Functor.Monoidal.μIso
                  (ModuleCat.extendScalars (algebraMap A B)) X Y).inv
                ((CategoryTheory.Functor.Monoidal.μIso
                  (ModuleCat.extendScalars (algebraMap A B)) X Y).hom w) = w := by
              have h := ConcreteCategory.congr_hom
                (Iso.hom_inv_id (CategoryTheory.Functor.Monoidal.μIso
                  (ModuleCat.extendScalars (algebraMap A B)) X Y)) w
              rw [ModuleCat.comp_apply] at h
              exact h
            have hinv : (ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y)).inv
                (s ⊗ₜ[A] (a ⊗ₜ[A] b)) = s ⊗ₜ[A, algebraMap A B] (a ⊗ₜ[A] b) :=
              ModuleCat.extendScalarsAlgebraMapIso_inv_tmul _ _ _
            erw [hinv, Iso.trans_hom, Iso.trans_hom, ModuleCat.comp_apply, ModuleCat.comp_apply,
              ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearEquiv.toModuleIso_hom,
              ModuleCat.ofHom_apply,
              TensorProduct.AlgebraTensorModule.distribBaseChange_tmul A B a b s,
              Iso.symm_hom, MonoidalCategory.tensorIso_hom, ← hμinv, hcc, hw,
              ModuleCat.MonoidalCategory.tensorHom_tmul,
              ModuleCat.extendScalarsAlgebraMapIso_hom_tmul,
              ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
        | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
    | add w₁ w₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  have hxx : (ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y)).inv
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y)).hom x) = x := by
    simp
  rw [← hxx]
  exact hx _

/-- The canonical identification of extended scalars of an exterior power with
a tensor product, followed by the exterior-power base-change equivalence,
equals the scalar-extension exterior power comparison followed by the exterior
power of the canonical identification of extended scalars. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.extendScalarsAlgebraMapIso_exteriorPower"]
theorem extendScalarsAlgebraMapIso_exteriorPower {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (n : ℕ) (M : ModuleCat.{u} (CommRingCat.of A)) :
    ModuleCat.extendScalarsAlgebraMapIso (S := B) (M.exteriorPower n) ≪≫
      (exteriorPower.baseChangeEquiv A M B n).toModuleIso =
    TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M ≪≫
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) M).toLinearEquiv.exteriorPower n).toModuleIso := by
  apply Iso.ext
  apply CategoryTheory.ConcreteCategory.hom_ext
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul s y =>
      have hy : y ∈ Submodule.span A (Set.range (exteriorPower.ιMulti A n)) := by
        rw [exteriorPower.ιMulti_span]
        trivial
      induction hy using Submodule.span_induction generalizing s with
      | mem y hy =>
          obtain ⟨m, rfl⟩ := hy
          have hmk : exteriorPower.ιMulti A n m = ModuleCat.exteriorPower.mk m := rfl
          have hR : (ConcreteCategory.hom
                ((TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom ≫
                  ((ModuleCat.extendScalarsAlgebraMapIso (S := B) M).toLinearEquiv.exteriorPower n).toModuleIso.hom))
              (s ⊗ₜ[A, algebraMap A B] ModuleCat.exteriorPower.mk m) =
            (ConcreteCategory.hom
              ((ModuleCat.extendScalarsAlgebraMapIso (S := B) M).toLinearEquiv.exteriorPower n).toModuleIso.hom)
              ((ConcreteCategory.hom
                (TauCeti.extendScalarsExteriorPowerIso (algebraMap A B) n M).hom)
                (s ⊗ₜ[A, algebraMap A B] ModuleCat.exteriorPower.mk m)) :=
            ModuleCat.comp_apply _ _ _
          erw [hmk, Iso.trans_hom, Iso.trans_hom, ModuleCat.comp_apply,
            ModuleCat.extendScalarsAlgebraMapIso_hom_tmul, LinearEquiv.toModuleIso_hom,
            ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap, hR,
            TauCeti.extendScalarsExteriorPowerIso_hom_tmul_mk, LinearEquiv.toModuleIso_hom,
            ModuleCat.ofHom_apply, LinearEquiv.coe_toLinearMap,
            ← hmk, exteriorPower.baseChangeEquiv_tmul_ιMulti, map_smul]
          have hmkB : ∀ x : Fin n → ↥((ModuleCat.extendScalars (algebraMap A B)).obj M),
              ModuleCat.exteriorPower.mk x = exteriorPower.ιMulti B n x := fun _ => rfl
          erw [hmkB, LinearEquiv.exteriorPower_apply_ιMulti]
          congr 1
          congr 1
          funext i
          exact (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul M (1 : B) (m i)).symm
      | zero => erw [TensorProduct.tmul_zero, map_zero, map_zero]
      | add y₁ y₂ _ _ h₁ h₂ => erw [TensorProduct.tmul_add, map_add, map_add, h₁ _, h₂ _]
      | smul a y _ ih =>
          erw [← TensorProduct.smul_tmul (R := A) (R' := A) a s y]
          exact ih _
  | add x₁ x₂ h₁ h₂ => erw [map_add, map_add, h₁, h₂]

open MonoidalClosed in
private theorem extendScalars_dual_eval {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : ModuleCat.{u} A) (s t : B) (x : X) (φ : Module.Dual A X) :
    let H := ModuleCat.extendScalars (algebraMap A B)
    let f := (ModuleCat.homLinearEquiv (R := A) (S := A) (M := X)
          (N := 𝟙_ (ModuleCat.{u} A))).toModuleIso.inv
    (((H.map f ≫ (H.ihomComparison X).app (𝟙_ (ModuleCat.{u} A)) ≫
        (ihom (H.obj X)).map (η H)) (t ⊗ₜ[A, algebraMap A B] φ)).hom
      (s ⊗ₜ[A, algebraMap A B] x) : B) = algebraMap A B (φ x) * (s * t) := by
  intro H f
  let Y := (ihom X).obj (𝟙_ (ModuleCat.{u} A))
  have h := ConcreteCategory.congr_hom
    (Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev H X)
    (TensorProduct.tmul B (M := H.obj X) (N := H.obj Y)
      (s ⊗ₜ[A, algebraMap A B] x) (t ⊗ₜ[A, algebraMap A B] f φ))
  refine h.trans ?_
  erw [ModuleCat.comp_apply, ModuleCat.extendScalars_μ_tmul]
  exact ModuleCat.extendScalars_η_tmul (algebraMap A B) (s * t) (φ x)

open MonoidalClosed in
private theorem dualComparison_square
    {C D E K : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    [MonoidalClosed C] [MonoidalClosed D] [MonoidalClosed E] [MonoidalClosed K]
    (F : C ⥤ D) (P : D ⥤ E) (H : C ⥤ K) (T : K ⥤ E)
    [F.Monoidal] [P.Monoidal] [H.Monoidal] [T.Monoidal]
    (e : F ⋙ P ≅ H ⋙ T) (X U : C) (N V : K)
    (f : U ⟶ (ihom X).obj (𝟙_ C)) (g : V ⟶ (ihom N).obj (𝟙_ K))
    (a : (ihom (F.obj X)).obj (𝟙_ D) ≅ F.obj U)
    (b : (ihom (T.obj N)).obj (𝟙_ E) ≅ T.obj V)
    (v : H.obj X ≅ N) (c : H.obj U ⟶ V)
    (ha : a.inv = F.map f ≫ (F.ihomComparison X).app (𝟙_ C) ≫ (ihom (F.obj X)).map (η F))
    (hb : b.inv = T.map g ≫ (T.ihomComparison N).app (𝟙_ K) ≫ (ihom (T.obj N)).map (η T))
    (hc : c ≫ g = H.map f ≫ (H.ihomComparison X).app (𝟙_ C) ≫
      (ihom (H.obj X)).map (η H) ≫ (pre v.inv).app (𝟙_ K))
    (hu : e.hom.app (𝟙_ C) ≫ η (H ⋙ T) = η (F ⋙ P))
    (ht : ∀ Y, μ (F ⋙ P) X Y ≫ e.hom.app (X ⊗ Y) =
      (e.hom.app X ⊗ₘ e.hom.app Y) ≫ μ (H ⋙ T) X Y) :
    (P.ihomComparison (F.obj X)).app (𝟙_ D) ≫ (ihom (P.obj (F.obj X))).map (η P) ≫
      (pre (T.map v.inv ≫ e.inv.app X)).app (𝟙_ E) ≫ b.hom =
    P.map a.hom ≫ e.hom.app U ≫ T.map c := by
  have h := Functor.ihomComparison_app_comp_map (F ⋙ P) (H ⋙ T) e.hom X (𝟙_ C) (ht _)
  have h' := congrArg (fun z => z ≫ (ihom ((F ⋙ P).obj X)).map (η (H ⋙ T)) ≫
    (pre (e.inv.app X)).app (𝟙_ E)) h
  have hinv : (pre (e.hom.app X)).app (𝟙_ E) ≫ (pre (e.inv.app X)).app (𝟙_ E) = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← pre_map, e.inv_hom_id_app, pre_id, NatTrans.id_app]
  simp only [Category.assoc] at h'
  erw [← Functor.map_comp_assoc, hu, reassoc_of% (pre_comm_ihom_map (e.hom.app X) (η (H ⋙ T))),
    hinv, Category.comp_id] at h'
  have hn := (P.ihomComparison (F.obj X)).naturality (η F)
  have hm := (T.ihomComparison (H.obj X)).naturality (η H)
  have he := e.hom.naturality f
  simp only [Functor.comp_obj, Functor.comp_map] at hn hm he
  simp only [Functor.ihomComparison_comp, comp_η, Functor.comp_obj, Functor.map_comp,
    Category.assoc] at h'
  rw [← cancel_epi (P.map a.inv), ← cancel_mono b.inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, ← P.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [ha, hb, ← T.map_comp_assoc, hc]
  simp only [Functor.map_comp, Category.assoc, pre_map, NatTrans.comp_app]
  rw [reassoc_of% hn, ← reassoc_of% he, reassoc_of% h',
    CategoryTheory.Functor.map_pre_app_comp_ihomComparison_app_assoc, reassoc_of% hm,
    pre_comm_ihom_map]

/-- Evaluation of the ordinary dual base change followed by the unit identification. -/
private theorem homBaseChange_lid_eval {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : ModuleCat.{u} A) [Module.Finite A X] [Module.Projective A X]
    (s t : B) (x : X) (φ : Module.Dual A X) :
    (lidEquivBC (A := A) (B := B)).hom
      ((Stacks.TwoTermComplex.homBaseChangeEquiv B X A (t ⊗ₜ[A] φ))
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) X).hom
          (s ⊗ₜ[A, algebraMap A B] x))) = algebraMap A B (φ x) * (s * t) := by
  have hbase : (Stacks.TwoTermComplex.homBaseChangeEquiv B X A (t ⊗ₜ[A] φ)) (s ⊗ₜ[A] x) =
      t • (s ⊗ₜ[A] φ x) := by
    rw [Stacks.TwoTermComplex.homBaseChangeEquiv_tmul B X A t φ]
    rfl
  have h := congrArg (fun y : B ⊗[A] X =>
      (Stacks.TwoTermComplex.homBaseChangeEquiv B X A (t ⊗ₜ[A] φ)) y)
    (ModuleCat.extendScalarsAlgebraMapIso_hom_tmul X s x)
  refine (congrArg (TensorProduct.AlgebraTensorModule.rid A B B) (h.trans hbase)).trans ?_
  simp only [map_smul, TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def,
    Algebra.algebraMap_self, RingHom.id_apply]
  ring

open MonoidalClosed in
private theorem extendScalars_dual {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (X : ModuleCat.{u} A) [Module.Finite A X] [Module.Projective A X]
    (N : ModuleCat.{u} B) (v : (ModuleCat.extendScalars (algebraMap A B)).obj X ≅ N) :
    let H := ModuleCat.extendScalars (algebraMap A B)
    let f := (ModuleCat.homLinearEquiv (R := A) (S := A) (M := X)
          (N := 𝟙_ (ModuleCat.{u} A))).toModuleIso.inv
    let g := (ModuleCat.homLinearEquiv (R := B) (S := B) (M := N)
          (N := 𝟙_ (ModuleCat.{u} B))).toModuleIso.inv
    let c := ModuleCat.extendScalarsAlgebraMapIso (S := B) (ModuleCat.of A (Module.Dual A X)) ≪≫
        (Stacks.TwoTermComplex.homBaseChangeEquiv B X A ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] X))
            ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) X).symm ≪≫ v).toLinearEquiv
            (LinearEquiv.refl B B)).toModuleIso
    c.hom ≫ g = H.map f ≫ (H.ihomComparison X).app (𝟙_ _) ≫
      (ihom (H.obj X)).map (η H) ≫ (pre v.inv).app (𝟙_ _) := by
  intro H f g c
  apply ConcreteCategory.hom_ext
  intro y
  induction y using TensorProduct.inductionOn with
  | add y z hy hz => erw [map_add, map_add, hy, hz]
  | tmul t φ =>
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let e := (ModuleCat.extendScalarsAlgebraMapIso (S := B) X).symm ≪≫ v
    have hx : c.hom (t ⊗ₜ[A, algebraMap A B] φ) =
        (Stacks.TwoTermComplex.homBaseChangeEquiv B X A ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] X))
            ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr e.toLinearEquiv (LinearEquiv.refl B B)) ((t : B) ⊗ₜ[A] φ) := by
      dsimp only [c, Iso.trans_hom]
      erw [ModuleCat.comp_apply, ModuleCat.extendScalarsAlgebraMapIso_hom_tmul]
      rfl
    erw [ModuleCat.comp_apply c.hom g, hx]
    change (lidEquivBC (A := A) (B := B)).hom
      ((Stacks.TwoTermComplex.homBaseChangeEquiv B X A ((t : B) ⊗ₜ[A] φ)) (e.inv z)) =
      ((H.map f ≫ (H.ihomComparison X).app (𝟙_ _) ≫ (ihom (H.obj X)).map (η H))
        (t ⊗ₜ[A, algebraMap A B] φ)).hom (v.inv z)
    change (lidEquivBC (A := A) (B := B)).hom
      ((Stacks.TwoTermComplex.homBaseChangeEquiv B X A ((t : B) ⊗ₜ[A] φ))
        ((ModuleCat.extendScalarsAlgebraMapIso (S := B) X).hom (v.inv z))) = _
    generalize v.inv z = w
    induction w using TensorProduct.inductionOn with
    | add w u hw hu => erw [map_add, map_add, map_add, map_add, hw, hu]
    | tmul s x =>
      exact (homBaseChange_lid_eval (B := B) X s t x φ).trans
        (extendScalars_dual_eval (B := B) X s t x φ).symm

private theorem tensorComparison_paste
    {C D E K : Type*} [Category* C] [Category* D] [Category* E] [Category* K]
    [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory E] [MonoidalCategory K]
    (F : C ⥤ D) (P : D ⥤ E) (H : C ⥤ K) (T : K ⥤ E)
    [F.Monoidal] [P.Monoidal] [H.Monoidal] [T.Monoidal]
    (e : F ⋙ P ≅ H ⋙ T) (X Y : C) (N V : K)
    {L A : D} {Z W U : E}
    (k : Z ≅ P.obj L) (l : L ≅ F.obj X ⊗ A)
    (a : A ≅ F.obj Y) (b : U ≅ T.obj V)
    (d : P.obj A ≅ W) (q : W ≅ U) (v : H.obj X ≅ N) (w : H.obj Y ≅ V)
    (hd : (d ≪≫ q ≪≫ b) = P.mapIso a ≪≫ e.app Y ≪≫ T.mapIso w)
    (ht : P.mapIso (Functor.Monoidal.μIso F X Y) ≪≫ e.app (X ⊗ Y) =
      asIso (δ P (F.obj X) (F.obj Y)) ≪≫ (e.app X ⊗ᵢ e.app Y) ≪≫
        Functor.Monoidal.μIso T (H.obj X) (H.obj Y) ≪≫ T.mapIso (Functor.Monoidal.μIso H X Y)) :
    (((k ≪≫ P.mapIso l ≪≫ asIso (δ P (F.obj X) A) ≪≫ (Iso.refl _ ⊗ᵢ d)) ≪≫
        ((e.app X ≪≫ T.mapIso v) ⊗ᵢ q)) ≪≫
      (Iso.refl _ ⊗ᵢ b) ≪≫ Functor.Monoidal.μIso T N V) =
    k ≪≫ P.mapIso (l ≪≫ (Iso.refl _ ⊗ᵢ a) ≪≫ Functor.Monoidal.μIso F X Y) ≪≫
      e.app (X ⊗ Y) ≪≫ T.mapIso ((Functor.Monoidal.μIso H X Y).symm ≪≫ (v ⊗ᵢ w)) := by
  apply Iso.ext
  have hd' := congrArg Iso.hom hd
  have ht' := congrArg Iso.hom ht
  simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom, tensorIso_hom, Iso.refl_hom,
    Category.assoc, tensorHom_comp_tensorHom, Category.id_comp] at hd' ht' ⊢
  rw [← Category.assoc (_ ⊗ₘ _) (_ ⊗ₘ _), tensorHom_comp_tensorHom, Category.comp_id, Category.assoc d.hom, hd', P.map_comp, P.map_comp, T.map_comp, Category.assoc, Category.assoc,
    reassoc_of% ht']
  have hn := δ_natural P (𝟙 (F.obj X)) a.hom
  rw [P.map_id] at hn
  simp only [← T.map_comp, Iso.symm_hom, Iso.hom_inv_id_assoc, ← reassoc_of% hn]
  erw [← μ_natural T v.hom w.hom]
  simp only [tensorHom_comp_tensorHom_assoc, Category.id_comp,
    Functor.Monoidal.μIso_hom]

@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_local_determinant_tilde_pullback.0.HodgeAtoms.tensorBaseChange_factors"]
theorem tensorBaseChange_factors {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] (X Y : ModuleCat.{u} A) {N V : ModuleCat.{u} B}
    (f : (B ⊗[A] X) ≃ₗ[B] N) (g : (B ⊗[A] Y) ≃ₗ[B] V) :
    ModuleCat.extendScalarsAlgebraMapIso (S := B) (X ⊗ Y) ≪≫
      (TensorProduct.AlgebraTensorModule.distribBaseChange A B X Y ≪≫ₗ
        TensorProduct.congr f g).toModuleIso =
    (Functor.Monoidal.μIso (ModuleCat.extendScalars (algebraMap A B)) X Y).symm ≪≫
      ((ModuleCat.extendScalarsAlgebraMapIso (S := B) X ≪≫ f.toModuleIso) ⊗ᵢ
        (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y ≪≫ g.toModuleIso)) := by
  have h := congrArg (fun e => e ≪≫ (f.toModuleIso ⊗ᵢ g.toModuleIso))
    (distribBaseChange_extendScalars (B := B) X Y)
  apply Iso.ext
  have h' := congrArg Iso.hom h
  simp only [Iso.trans_hom, Category.assoc, tensorIso_hom, tensorHom_comp_tensorHom] at h' ⊢
  exact h'
/-- Compatibility on duals as morphisms, valid even for nonflat scalar extension. -/
theorem dualFactor_pullback_hom {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (L1 : ModuleCat.{u} (CommRingCat.of A)) [Module.Finite A L1] [Module.Projective A L1]
    [Module.FinitePresentation A L1]
    (N1 : ModuleCat.{u} (CommRingCat.of B))
    [Module.FinitePresentation B N1]
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj L1 ≅ N1) :
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).ihomComparison
      (tilde L1)).app (𝟙_ (Spec (CommRingCat.of A)).Modules) ≫
    ((ihom ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (tilde L1))).mapIso
        (Scheme.Modules.pullbackObjUnitIso
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))) ≪≫
    (MonoidalClosed.internalHom.mapIso
      (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app L1 ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso v).symm.op)).app
        (𝟙_ (Spec (CommRingCat.of B)).Modules) ≪≫
    ((ihom (tilde N1)).mapIso
        (@CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of B)) TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
      (TauCeti.AlgebraicGeometry.tildeIhomIso N1).symm.app
        (𝟙_ (ModuleCat (CommRingCat.of B))) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ModuleCat.homLinearEquiv (R := B) (S := B) (M := N1)
          (N := 𝟙_ (ModuleCat (CommRingCat.of B)))).toModuleIso)
    ).hom =
    ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
      ((ihom (tilde L1)).mapIso
          (@CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of A)) TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
        (TauCeti.AlgebraicGeometry.tildeIhomIso L1).symm.app
          (𝟙_ (ModuleCat (CommRingCat.of A))) ≪≫
        (tilde.functor (CommRingCat.of A)).mapIso
          (ModuleCat.homLinearEquiv (R := A) (S := A) (M := L1)
            (N := 𝟙_ (ModuleCat (CommRingCat.of A)))).toModuleIso) ≪≫
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).app
        (ModuleCat.of (CommRingCat.of A) (Module.Dual A L1)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := B)
          (ModuleCat.of (CommRingCat.of A) (Module.Dual A L1)) ≪≫
        (Stacks.TwoTermComplex.homBaseChangeEquiv B L1 A ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] L1))
            ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) L1).symm ≪≫ v).toLinearEquiv
            (LinearEquiv.refl B B)).toModuleIso)).hom := by
  let φ := CommRingCat.ofHom (algebraMap A B)
  let F := tilde.functor (CommRingCat.of A)
  let T := tilde.functor (CommRingCat.of B)
  let P := Scheme.Modules.pullback (Spec.map φ)
  let H := ModuleCat.extendScalars (algebraMap A B)
  let : F.Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let : T.Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let : P.Monoidal := (Scheme.Modules.pullbackBraided (Spec.map φ)).toMonoidal
  let : H.Monoidal := inferInstanceAs (ModuleCat.extendScalars (algebraMap A B)).Monoidal
  let e : F ⋙ P ≅ H ⋙ T := TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ
  let f := (ModuleCat.homLinearEquiv (R := A) (S := A) (M := L1)
    (N := 𝟙_ (ModuleCat.{u} A))).toModuleIso
  let g := (ModuleCat.homLinearEquiv (R := B) (S := B) (M := N1)
    (N := 𝟙_ (ModuleCat.{u} B))).toModuleIso
  let a := (ihom (F.obj L1)).mapIso (Functor.Monoidal.εIso F) ≪≫
    (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of A) L1).symm.app
      (𝟙_ (ModuleCat.{u} A)) ≪≫ F.mapIso f
  let b := (ihom (T.obj N1)).mapIso (Functor.Monoidal.εIso T) ≪≫
    (TauCeti.AlgebraicGeometry.tildeIhomIso (R := CommRingCat.of B) N1).symm.app
      (𝟙_ (ModuleCat.{u} B)) ≪≫ T.mapIso g
  have hu : e.hom.app (𝟙_ _) ≫ η (H ⋙ T) = η (F ⋙ P) := by
    have he := congrArg Iso.hom (tildeCompPullbackIso_ε_pullback (A := A) (B := B))
    simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
      Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv] at he
    have hh : ε (F ⋙ P) ≫ e.hom.app (𝟙_ _) = ε (H ⋙ T) := by
      rw [comp_ε, comp_ε, Category.assoc]
      erw [he, ← Category.assoc, Functor.Monoidal.ε_η, Category.id_comp]
    rw [← cancel_epi (ε (F ⋙ P)), ← Category.assoc, hh,
      Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  have ht (Y : ModuleCat.{u} A) : μ (F ⋙ P) L1 Y ≫ e.hom.app (L1 ⊗ Y) =
      (e.hom.app L1 ⊗ₘ e.hom.app Y) ≫ μ (H ⋙ T) L1 Y := by
    have he := congrArg Iso.hom (tildeCompPullbackIso_μ_pullback (A := A) (B := B) L1 Y)
    simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
      Functor.Monoidal.μIso_hom] at he
    rw [comp_μ, comp_μ, Category.assoc]
    erw [he, ← Category.assoc, Functor.Monoidal.μ_δ, Category.id_comp]
  have hc := extendScalars_dual L1 N1 v
  have h := dualComparison_square F P H T e L1 (ModuleCat.of A (Module.Dual A L1))
    N1 (ModuleCat.of B (Module.Dual B N1)) f.inv g.inv a b v _ (by
      simp only [a, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Iso.app_inv, Iso.symm_inv,
        TauCeti.AlgebraicGeometry.tildeIhomIso_hom, Functor.Monoidal.εIso_inv]
      rfl) (by
      simp only [b, Iso.trans_inv, Functor.mapIso_inv, Category.assoc, Iso.app_inv, Iso.symm_inv,
        TauCeti.AlgebraicGeometry.tildeIhomIso_hom, Functor.Monoidal.εIso_inv]
      rfl) hc hu ht
  simp only [Iso.trans_hom, Functor.mapIso_hom]
  erw [← Scheme.Modules.pullback_η]
  exact h

/-- Pullback compatibility of the dual determinant factor: the internal-Hom
comparison at the unit along `Spec (A → B)`, followed by precomposition with
the inverse transported identification `v` of a finite projective module and
the dual identification at `Spec B`, equals the pullback of the dual
identification at `Spec A`, followed by the canonical associated-sheaf
comparison at the dual module and the associated sheaf of the dual base-change
identification (base change of linear maps out of the finite projective module,
the canonical identification `B ⊗[A] A ≅ B`, and precomposition with the
identification of the tensor product with the target module). -/
private theorem dualFactor_pullback {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
    (L1 : ModuleCat.{u} (CommRingCat.of A)) [Module.Finite A L1] [Module.Projective A L1]
    [Module.FinitePresentation A L1]
    [(tilde.functor (CommRingCat.of A)).obj L1 |>.IsFinitePresentation]
    (N1 : ModuleCat.{u} (CommRingCat.of B))
    [Module.FinitePresentation B N1]
    (v : (ModuleCat.extendScalars (algebraMap A B)).obj L1 ≅ N1) :
    (@asIso _ _ _ _ _ ((Spec.map (CommRingCat.ofHom (algebraMap A B))).isIso_pullback_ihomComparison_app
        (tilde L1) (𝟙_ (Spec (CommRingCat.of A)).Modules)) ≪≫
      (ihom ((Scheme.Modules.pullback
          (Spec.map (CommRingCat.ofHom (algebraMap A B)))).obj
        (tilde L1))).mapIso
        (Scheme.Modules.pullbackObjUnitIso
          (Spec.map (CommRingCat.ofHom (algebraMap A B))))) ≪≫
    (MonoidalClosed.internalHom.mapIso
      (((TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app L1 ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso v).symm.op)).app
        (𝟙_ (Spec (CommRingCat.of B)).Modules) ≪≫
    ((ihom (tilde N1)).mapIso
        (@CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of B)) TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
      (TauCeti.AlgebraicGeometry.tildeIhomIso N1).symm.app
        (𝟙_ (ModuleCat (CommRingCat.of B))) ≪≫
      (tilde.functor (CommRingCat.of B)).mapIso
        (ModuleCat.homLinearEquiv (R := B) (S := B) (M := N1)
          (N := 𝟙_ (ModuleCat (CommRingCat.of B)))).toModuleIso)
    =
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
      ((ihom (tilde L1)).mapIso
          (@CategoryTheory.Functor.Monoidal.εIso _ _ _ _ _ _ (tilde.functor (CommRingCat.of A)) TauCeti.AlgebraicGeometry.tildeMonoidal) ≪≫
        (TauCeti.AlgebraicGeometry.tildeIhomIso L1).symm.app
          (𝟙_ (ModuleCat (CommRingCat.of A))) ≪≫
        (tilde.functor (CommRingCat.of A)).mapIso
          (ModuleCat.homLinearEquiv (R := A) (S := A) (M := L1)
            (N := 𝟙_ (ModuleCat (CommRingCat.of A)))).toModuleIso) ≪≫
    (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
      (CommRingCat.ofHom (algebraMap A B))).app
        (ModuleCat.of (CommRingCat.of A) (Module.Dual A L1)) ≪≫
    (tilde.functor (CommRingCat.of B)).mapIso
      (ModuleCat.extendScalarsAlgebraMapIso (S := B)
          (ModuleCat.of (CommRingCat.of A) (Module.Dual A L1)) ≪≫
        (Stacks.TwoTermComplex.homBaseChangeEquiv B L1 A ≪≫ₗ
          LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] L1))
            ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
          LinearEquiv.arrowCongr
            ((ModuleCat.extendScalarsAlgebraMapIso (S := B) L1).symm ≪≫ v).toLinearEquiv
            (LinearEquiv.refl B B)).toModuleIso) := by
  apply Iso.ext
  rw [Iso.trans_hom, Iso.trans_hom, asIso_hom, Category.assoc]
  exact dualFactor_pullback_hom L1 N1 v

/-- Pullback of the affine determinant tilde identification along `Spec` of a
flat algebra map `A → B`. The identification at `Spec B` for the scalar-extended
chart modules `B ⊗[A] M₀` and `B ⊗[A] M₁`, with term identifications transported
by pullback along `Spec (A → B)`, equals the pullback along `Spec (A → B)` of the
identification at `Spec A`, followed by the associated sheaf of the canonical
base-change identification of determinant modules: tensor-product distributivity
over base change, the exterior-power base-change equivalence in degree `d`, and
dual base change for the finite projective exterior power in degree `d - 1`. -/
@[blueprint "affine_local_determinant_tilde_pullback"]
theorem affineLocalDeterminantTilde_pullback : ∀ {S W P : Scheme.{u}} (p : P ⟶ S) (i : W ⟶ P) (d : ℕ)
      (hi : HodgeAtoms.IsRegularClosedImmersion i)
      [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.SmoothOfRelativeDimension d p]
      [IsClosedImmersion i] (hd : 1 ≤ d)
      (hE : ∀ w : W, ∃ U : W.Opens, w ∈ U ∧ Nonempty (SheafOfModules.free (R := W.ringCatSheaf.over U) (ULift.{u} (Fin (d - 1))) ≅ ((@Scheme.Hom.conormal _ _ i (@IsImmersion.instOfIsClosedImmersion _ _ _ hi.1)).obj).over U))
      {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
      [Flat (Spec.map (CommRingCat.ofHom (algebraMap A B)))]
      {f : Spec (CommRingCat.of A) ⟶ W} [Flat f]
      (M₀ M₁ : ModuleCat.{u} (CommRingCat.of A))
      [Module.Finite A M₀] [Module.Projective A M₀] [Module.Finite A M₁] [Module.Projective A M₁]
      [Module.FinitePresentation A (M₁.exteriorPower (d - 1))]
      [Module.FinitePresentation B ((ModuleCat.of B (B ⊗[A] M₁)).exteriorPower (d - 1))],
      let EP₀ := (Scheme.Modules.pullback i).obj
        ((PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
            (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
              S.sheaf P.sheaf).symm ⟨p.c⟩).hom))
      let EP₁ : Scheme.Modules _ := i.conormal.obj
      ∀ [EP₀.IsQuasicoherent] [EP₁.IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf d).obj EP₀)).IsQuasicoherent]
        [(((SheafOfModules.exteriorPower W.sheaf (d - 1)).obj EP₁)).IsFinitePresentation]
        (e₀ : (Scheme.Modules.pullback f).obj EP₀ ≅ (tilde.functor (CommRingCat.of A)).obj M₀)
        (e₁ : (Scheme.Modules.pullback f).obj EP₁ ≅ (tilde.functor (CommRingCat.of A)).obj M₁),
      affineLocalDeterminantTildeIso p i d hi hd hE
          (Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ f)
          (ModuleCat.of B (B ⊗[A] M₀)) (ModuleCat.of B (B ⊗[A] M₁))
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app EP₀) ≪≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e₀ ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).app M₀ ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₀))
          (((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).symm.app EP₁) ≪≫
            (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso e₁ ≪≫
            (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
              (CommRingCat.ofHom (algebraMap A B))).app M₁ ≪≫
            (tilde.functor (CommRingCat.of B)).mapIso
              (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₁)) =
        ((Scheme.Modules.pullbackComp (Spec.map (CommRingCat.ofHom (algebraMap A B))) f).app
          (localDeterminantLine p i d inferInstance hd hi hE)).symm ≪≫
        (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom (algebraMap A B)))).mapIso
          (affineLocalDeterminantTildeIso p i d hi hd hE f M₀ M₁ e₀ e₁) ≪≫
        (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso
          (CommRingCat.ofHom (algebraMap A B))).app
            (ModuleCat.of A ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))) ≪≫
        (tilde.functor (CommRingCat.of B)).mapIso
          (ModuleCat.extendScalarsAlgebraMapIso (S := B)
            (ModuleCat.of A ((⋀[A]^d M₀) ⊗[A] Module.Dual A (⋀[A]^(d - 1) M₁))) ≪≫
          ((TensorProduct.AlgebraTensorModule.distribBaseChange A B (⋀[A]^d M₀)
              (Module.Dual A (⋀[A]^(d - 1) M₁)) ≪≫ₗ
            TensorProduct.congr (exteriorPower.baseChangeEquiv A M₀ B d)
              (Stacks.TwoTermComplex.homBaseChangeEquiv B (⋀[A]^(d - 1) M₁) A ≪≫ₗ
                LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] (⋀[A]^(d - 1) M₁)))
                  ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
                LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B (d - 1))
                  (LinearEquiv.refl B B)))).toModuleIso) := by
  intro S W P p i d hi _ _ _ hd hE A B _ _ _ _ f _ M₀ M₁ _ _ _ _ _ _ EP₀ EP₁ _ _ _ _ e₀ e₁
  -- First transport steps that are already proved (detFactor + ident).
  erw [HodgeAtoms.affineLocalDeterminantTildeIso_eq,
    HodgeAtoms.affineLocalDeterminantTildeIso_eq,
    detFactor_pullback d M₀ (ModuleCat.of B (B ⊗[A] M₀))
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₀) e₀,
    detFactor_pullback (d - 1) M₁ (ModuleCat.of B (B ⊗[A] M₁))
      (ModuleCat.extendScalarsAlgebraMapIso (S := B) M₁) e₁,
    HodgeAtoms.affineLocalDeterminantIdentification_congr,
    ident_pullback p i d inferInstance hd hi hE
      (tilde (M₀.exteriorPower d)) (tilde (M₁.exteriorPower (d - 1)))]
  let X := M₀.exteriorPower d
  let Y := M₁.exteriorPower (d - 1)
  let N := (ModuleCat.of B (B ⊗[A] M₀)).exteriorPower d
  let V := (ModuleCat.of B (B ⊗[A] M₁)).exteriorPower (d - 1)
  let Z := ModuleCat.of A (Module.Dual A Y)
  let Q := ModuleCat.of B (Module.Dual B V)
  let v : (ModuleCat.extendScalars (algebraMap A B)).obj Y ≅ V :=
    ModuleCat.extendScalarsAlgebraMapIso (S := B) Y ≪≫
      (exteriorPower.baseChangeEquiv A M₁ B (d - 1)).toModuleIso
  have : Module.Projective A Y := inferInstanceAs (Module.Projective A (⋀[A]^(d - 1) M₁))
  have : ((tilde.functor (CommRingCat.of A)).obj Y).IsFinitePresentation :=
    TauCeti.AlgebraicGeometry.isFinitePresentation_tilde (R := CommRingCat.of A) (M := Y)
  have hd' := dualFactor_pullback (A := A) (B := B) Y V v
  have he : ((ModuleCat.extendScalarsAlgebraMapIso (S := B) Y).symm ≪≫ v).toLinearEquiv =
      exteriorPower.baseChangeEquiv A M₁ B (d - 1) := by
    have hv : (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y).symm ≪≫ v =
        (exteriorPower.baseChangeEquiv A M₁ B (d - 1)).toModuleIso := by
      apply Iso.ext
      exact Iso.inv_hom_id_assoc (ModuleCat.extendScalarsAlgebraMapIso (S := B) Y)
        (exteriorPower.baseChangeEquiv A M₁ B (d - 1)).toModuleIso.hom
    rw [hv]
    rfl
  erw [he] at hd'
  let g : (B ⊗[A] Z) ≃ₗ[B] Q :=
    Stacks.TwoTermComplex.homBaseChangeEquiv B Y A ≪≫ₗ
      LinearEquiv.arrowCongr (LinearEquiv.refl B (B ⊗[A] Y))
        ((lidEquivBC (A := A) (B := B)).toLinearEquiv) ≪≫ₗ
      LinearEquiv.arrowCongr (exteriorPower.baseChangeEquiv A M₁ B (d - 1))
        (LinearEquiv.refl B B)
  have hmod := tensorBaseChange_factors (B := B) X Z (N := N) (V := Q)
    (exteriorPower.baseChangeEquiv A M₀ B d) g
  erw [← extendScalarsAlgebraMapIso_exteriorPower d M₀,
    ← extendScalarsAlgebraMapIso_exteriorPower (d - 1) M₁, hmod]
  let φ := CommRingCat.ofHom (algebraMap A B)
  let : (tilde.functor (CommRingCat.of A)).Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let : (tilde.functor (CommRingCat.of B)).Monoidal := TauCeti.AlgebraicGeometry.tildeMonoidal
  let : (Scheme.Modules.pullback (Spec.map φ)).Monoidal :=
    (Scheme.Modules.pullbackBraided (Spec.map φ)).toMonoidal
  exact tensorComparison_paste (tilde.functor (CommRingCat.of A))
    (Scheme.Modules.pullback (Spec.map φ)) (ModuleCat.extendScalars (algebraMap A B))
    (tilde.functor (CommRingCat.of B)) (TauCeti.AlgebraicGeometry.tildeFunctorCompPullbackIso φ)
    X Z N Q _ _ _ _ _ _ _ _ hd' (tildeCompPullbackIso_μ_pullback (A := A) (B := B) X Z)

end HodgeAtoms
end
