module

public import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.scheme_retraction
public import TauCeti.AlgebraicGeometry.VectorBundle.InternalHom.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Pullback.InternalHom.Evaluation
public import TauCeti.CategoryTheory.Monoidal.Rigid.Functor

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- `sectionOfFLFHom` is compatible with pullback of finite locally free sheaves along any
morphism of schemes `f : T' ⟶ T`. -/
theorem sectionOfFLFHom_pullback {T' T : Scheme.{u}} (f : T' ⟶ T)
    {L M : FiniteLocallyFreeSheaf T} (b : L.obj ⟶ M.obj) :
    let PF := Scheme.Modules.pullback f
    let FL := (FiniteLocallyFreeSheaf.pullback f).obj L
    let FM := (FiniteLocallyFreeSheaf.pullback f).obj M
    let eL : PF.obj L.obj ≅ FL.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f L).symm
    let eM : PF.obj M.obj ≅ FM.obj := eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f M).symm
    let eD : PF.obj L.dual.obj ≅ FL.dual.obj :=
      (PF.ihomComparison L.obj).app (𝟙_ T.Modules) |> fun _ =>
        eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f L.dual).symm ≪≫
          (Scheme.Modules.isFiniteLocallyFree T').ι.mapIso (FiniteLocallyFreeSheaf.pullbackDualIso f L)
    let cmp : PF.obj (M ⊗ L.dual).obj ≅ (FM ⊗ FL.dual).obj :=
      PF.mapIso (Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T).ι M L.dual).symm ≪≫
        asIso (Functor.OplaxMonoidal.δ PF M.obj L.dual.obj) ≪≫
        MonoidalCategory.tensorIso eM eD ≪≫
        Functor.Monoidal.μIso (Scheme.Modules.isFiniteLocallyFree T').ι FM FL.dual
    (Scheme.Modules.pullbackObjUnitIso f).inv ≫ PF.map (sectionOfFLFHom b) ≫ cmp.hom =
      sectionOfFLFHom (eL.inv ≫ PF.map b ≫ eM.hom) := by
  intro PF FL FM eL eM eD cmp
  haveI : L.obj.IsLocallyFree := L.property.1
  haveI : L.obj.IsFinitePresentation := L.property.2
  haveI : FL.obj.IsLocallyFree := FL.property.1
  haveI : FL.obj.IsFinitePresentation := FL.property.2
  haveI : IsIso (TauCeti.dualTensorIhom L.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L.obj
  haveI : IsIso ((TauCeti.dualTensorIhom L.obj).app M.obj) := inferInstance
  haveI : IsIso (TauCeti.dualTensorIhom (PF.obj L.obj)) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree (PF.obj L.obj)
  haveI : IsIso ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj)) := inferInstance
  haveI : IsIso (TauCeti.dualTensorIhom FL.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree FL.obj
  haveI : IsIso ((TauCeti.dualTensorIhom FL.obj).app FM.obj) := inferInstance
  haveI : IsIso ((PF.ihomComparison L.obj).app M.obj) :=
    letI := FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison L f
    inferInstance
  haveI : IsIso ((PF.ihomComparison L.obj).app (𝟙_ T.Modules)) :=
    letI := FiniteLocallyFreeSheaf.isIso_pullback_ihomComparison L f
    inferInstance
  haveI : IsIso (PF.map ((TauCeti.dualTensorIhom L.obj).app M.obj)) :=
    Functor.isIso_map_dualTensorIhom_app PF L.obj M.obj
  -- First prove the pullback identity at `(PF.obj L.obj, PF.obj M.obj)`.
  have hcurry : (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      PF.map (MonoidalClosed.curry' b) ≫ (PF.ihomComparison L.obj).app M.obj =
      MonoidalClosed.curry' (PF.map b) := by
    apply MonoidalClosed.uncurry'_injective
    rw [MonoidalClosed.uncurry'_curry']
    rw [← Scheme.Hom.pullback_map_uncurry' f (MonoidalClosed.curry' b)]
    rw [MonoidalClosed.uncurry'_curry']
  let dualCmp : PF.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules) ⟶
      (PF.obj L.obj ⟶[T'.Modules] 𝟙_ T'.Modules) :=
    (PF.ihomComparison L.obj).app (𝟙_ T.Modules) ≫
      (ihom (PF.obj L.obj)).map (Scheme.Modules.pullbackObjUnitIso f).hom
  have hDTI_inv : PF.map (inv ((TauCeti.dualTensorIhom L.obj).app M.obj)) ≫
      Functor.OplaxMonoidal.δ PF (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj ≫
      (dualCmp ▷ PF.obj M.obj) =
      (PF.ihomComparison L.obj).app M.obj ≫
        inv ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj)) := by
    have hmap := Functor.map_dualTensorIhom_app_comp_ihomComparison PF L.obj M.obj
    have hlhs : PF.map ((TauCeti.dualTensorIhom L.obj).app M.obj) ≫
        ((PF.ihomComparison L.obj).app M.obj ≫
          inv ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj))) =
        Functor.OplaxMonoidal.δ PF (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj ≫
          (dualCmp ▷ PF.obj M.obj) := by
      rw [← Category.assoc, hmap, Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [Scheme.Modules.pullback_η f]
    have hinv_eq := congrArg (PF.map (inv ((TauCeti.dualTensorIhom L.obj).app M.obj)) ≫ ·) hlhs
    rw [← Category.assoc, ← PF.map_comp, IsIso.inv_hom_id, PF.map_id, Category.id_comp] at hinv_eq
    exact hinv_eq.symm
  -- Compatibility with the braiding.
  have hcore : (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      PF.map (MonoidalClosed.curry' b ≫
        inv ((TauCeti.dualTensorIhom L.obj).app M.obj) ≫
        (β_ (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj).hom) ≫
      Functor.OplaxMonoidal.δ PF M.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules) ≫
      (PF.obj M.obj ◁ dualCmp) =
      MonoidalClosed.curry' (PF.map b) ≫
        inv ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj)) ≫
        (β_ (PF.obj L.obj ⟶[T'.Modules] 𝟙_ T'.Modules) (PF.obj M.obj)).hom := by
    have hbr : PF.map (β_ (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj).hom ≫
        Functor.OplaxMonoidal.δ PF M.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules) =
        Functor.OplaxMonoidal.δ PF (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj ≫
          (β_ (PF.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules)) (PF.obj M.obj)).hom := by
      have h1 := Functor.LaxBraided.braided (F := PF) (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj
      rw [← Category.id_comp (PF.map (β_ _ _).hom ≫ _),
        ← Functor.Monoidal.δ_μ PF (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj,
        Category.assoc, ← Category.assoc (Functor.LaxMonoidal.μ PF _ _), h1,
        Category.assoc, Functor.Monoidal.μ_δ PF M.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules),
        Category.comp_id]
    simp only [PF.map_comp, Category.assoc]
    rw [← Category.assoc (PF.map (β_ _ _).hom), hbr, Category.assoc]
    have hbr_nat : (β_ (PF.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules)) (PF.obj M.obj)).hom ≫
          (PF.obj M.obj ◁ dualCmp) =
        (dualCmp ▷ PF.obj M.obj) ≫
          (β_ (PF.obj L.obj ⟶[T'.Modules] 𝟙_ T'.Modules) (PF.obj M.obj)).hom :=
      (BraidedCategory.braiding_naturality_left dualCmp (PF.obj M.obj)).symm
    rw [hbr_nat]
    rw [← Category.assoc (Functor.OplaxMonoidal.δ PF _ _)]
    rw [← Category.assoc (PF.map (inv _)), hDTI_inv, Category.assoc]
    rw [← Category.assoc (PF.map (MonoidalClosed.curry' b))]
    rw [← Category.assoc (Scheme.Modules.pullbackObjUnitIso f).inv]
    rw [show (Scheme.Modules.pullbackObjUnitIso f).inv ≫
          PF.map (MonoidalClosed.curry' b) ≫ (PF.ihomComparison L.obj).app M.obj =
        MonoidalClosed.curry' (PF.map b) from hcurry]
  -- Transport along `eL` and `eM` (which are `eqToIso`s!).
  have htransport :
      (MonoidalClosed.curry' (PF.map b) ≫
        inv ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj)) ≫
        (β_ (PF.obj L.obj ⟶[T'.Modules] 𝟙_ T'.Modules) (PF.obj M.obj)).hom) ≫
      (eM.hom ⊗ₘ (MonoidalClosed.pre eL.inv).app (𝟙_ T'.Modules)) =
      sectionOfFLFHom (eL.inv ≫ PF.map b ≫ eM.hom) := by
    have haux : ∀ {L1 L2 M1 M2 : T'.Modules}
        [L1.IsLocallyFree] [L1.IsFinitePresentation]
        [L2.IsLocallyFree] [L2.IsFinitePresentation]
        (hL : L1 = L2) (hM : M1 = M2) (g : L1 ⟶ M1),
        (MonoidalClosed.curry' g ≫
          inv ((TauCeti.dualTensorIhom L1).app M1) ≫
          (β_ (L1 ⟶[T'.Modules] 𝟙_ T'.Modules) M1).hom) ≫
        ((eqToIso hM).hom ⊗ₘ (MonoidalClosed.pre (eqToIso hL).inv).app (𝟙_ T'.Modules)) =
        MonoidalClosed.curry' ((eqToIso hL).inv ≫ g ≫ (eqToIso hM).hom) ≫
          inv ((TauCeti.dualTensorIhom L2).app M2) ≫
          (β_ (L2 ⟶[T'.Modules] 𝟙_ T'.Modules) M2).hom := by
      rintro _ _ _ _ _ _ _ _ rfl rfl g
      simp [MonoidalClosed.pre_id]
    rw [sectionOfFLFHom_def]
    exact haux (FiniteLocallyFreeSheaf.pullback_obj_obj f L).symm
      (FiniteLocallyFreeSheaf.pullback_obj_obj f M).symm (PF.map b)
  -- Finish by identifying `eD.hom` with `dualCmp ≫ (MonoidalClosed.pre eL.inv).app (𝟙_ _)`.
  have hpre_eq : ∀ {A B : T'.Modules} (h : A = B),
      eqToHom (congrArg (fun X : T'.Modules ↦ (ihom X).obj (𝟙_ T'.Modules)) h) =
        (MonoidalClosed.pre (eqToIso h).inv).app (𝟙_ T'.Modules) := by
    rintro _ _ rfl
    simp [MonoidalClosed.pre_id]
  have heD : eD.hom = dualCmp ≫ (MonoidalClosed.pre eL.inv).app (𝟙_ T'.Modules) := by
    dsimp [eD, dualCmp, eL]
    rw [FiniteLocallyFreeSheaf.pullbackDualIso_hom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    congr 2
    exact hpre_eq (FiniteLocallyFreeSheaf.pullback_obj_obj f L).symm
  rw [sectionOfFLFHom_def]
  dsimp [cmp]
  have htensor_split : (MonoidalCategory.tensorHom eM.hom eD.hom) =
      (PF.obj M.obj ◁ dualCmp) ≫ (eM.hom ⊗ₘ (MonoidalClosed.pre eL.inv).app (𝟙_ T'.Modules)) := by
    rw [heD, MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← MonoidalCategory.tensorHom_def']
  rw [htensor_split, PF.map_id, Category.id_comp, Category.comp_id]
  have hcore' : (Scheme.Modules.pullbackObjUnitIso f).inv ≫
      PF.map (MonoidalClosed.curry' b ≫
        inv ((TauCeti.dualTensorIhom L.obj).app M.obj) ≫
        (β_ (L.obj ⟶[T.Modules] 𝟙_ T.Modules) M.obj).hom) ≫
      Functor.OplaxMonoidal.δ PF M.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules) ≫
      (PF.obj M.obj ◁ dualCmp) =
      MonoidalClosed.curry' (PF.map b) ≫
        inv ((TauCeti.dualTensorIhom (PF.obj L.obj)).app (PF.obj M.obj)) ≫
        (β_ (PF.obj L.obj ⟶[T'.Modules] 𝟙_ T'.Modules) (PF.obj M.obj)).hom := hcore
  simpa only [Category.assoc] using
    (congrArg (· ≫ (eM.hom ⊗ₘ (MonoidalClosed.pre eL.inv).app (𝟙_ T'.Modules))) hcore').trans htransport

end HodgeAtoms.Stack
