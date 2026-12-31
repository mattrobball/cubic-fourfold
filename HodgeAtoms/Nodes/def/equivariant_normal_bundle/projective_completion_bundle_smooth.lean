module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import HodgeAtoms.Nodes.«def».projective_bundle_hyperplane_line_bundle.projective_bundle_free_smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory

universe u

namespace HodgeAtoms

/-- The projective completion `P(C ⊕ 𝒪)` of a finite locally free sheaf `C` is smooth over the
base. -/
@[blueprint "projective_completion_bundle_smooth"]
theorem projectiveCompletionBundle_smooth {Z : Scheme.{u}} (C : Z.Modules)
    (hC : Scheme.Modules.isFiniteLocallyFree Z C)
    [(biprod C (𝟙_ Z.Modules)).IsQuasicoherent] :
    Smooth (biprod C (𝟙_ Z.Modules)).projectiveBundleπ := by
  have : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth
  obtain ⟨𝒰, h𝒰⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover C).mp hC
  refine IsZariskiLocalAtTarget.of_openCover (P := @Smooth) 𝒰 fun i => ?_
  obtain ⟨I, _, ⟨e⟩⟩ := h𝒰 i
  have := Fintype.ofFinite I
  let f := 𝒰.f i
  let r := Fintype.card (I ⊕ PUnit.{u + 1})
  have hr : 1 ≤ r := Fintype.card_pos
  let reindex : ULift.{u} (Fin r) ≃ (I ⊕ PUnit.{u + 1}) :=
    Equiv.ulift.trans (Fintype.equivFin _).symm
  let unitIso : (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) PUnit.{u + 1} :
      (𝒰.X i).Modules) ≅ 𝟙_ (𝒰.X i).Modules :=
    coproductUniqueIso (fun _ : PUnit.{u + 1} => SheafOfModules.unit (𝒰.X i).ringCatSheaf)
  let freeC : (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) I : (𝒰.X i).Modules) ≅
      (Scheme.Modules.pullback f).obj C := e.symm
  let split : (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) (I ⊕ PUnit.{u + 1}) :
      (𝒰.X i).Modules) ≅
      coprod (C := (𝒰.X i).Modules) (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) I)
        (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) PUnit.{u + 1}) :=
    (SheafOfModules.freeSumIso (R := (𝒰.X i).ringCatSheaf) I PUnit.{u + 1}).symm
  let φ : (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) (ULift.{u} (Fin r)) :
      (𝒰.X i).Modules) ≅ (Scheme.Modules.pullback f).obj (biprod C (𝟙_ Z.Modules)) :=
    (SheafOfModules.freeFunctor (R := (𝒰.X i).ringCatSheaf)).mapIso reindex.toIso ≪≫ split ≪≫
      coprod.mapIso freeC (unitIso ≪≫ (Scheme.Modules.pullbackObjUnitIso f).symm) ≪≫
      PreservesColimitPair.iso (Scheme.Modules.pullback f) C (𝟙_ Z.Modules) ≪≫
      (Scheme.Modules.pullback f).mapIso (biprod.isoCoprod C (𝟙_ Z.Modules)).symm
  obtain ⟨hG, E, hE⟩ := projective_bundle_base_change f (biprod C (𝟙_ Z.Modules)) _ φ
  have := hG
  have hsm := (projectiveBundle_free_smooth
    (SheafOfModules.free (R := (𝒰.X i).ringCatSheaf) (ULift.{u} (Fin r))) r hr
    ⟨Iso.refl _⟩).smooth
  have : Smooth (E.hom ≫ pullback.snd (biprod C (𝟙_ Z.Modules)).projectiveBundleπ f) := by
    rw [hE]
    exact hsm
  have : MorphismProperty.RespectsIso @Smooth.{u} :=
    (show IsZariskiLocalAtTarget @Smooth.{u} from inferInstance).toRespects
  exact (MorphismProperty.cancel_left_of_respectsIso @Smooth E.hom _).mp ‹Smooth (E.hom ≫ _)›

end HodgeAtoms
