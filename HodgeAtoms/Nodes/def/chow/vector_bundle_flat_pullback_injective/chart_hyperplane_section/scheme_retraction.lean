module

public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Basic
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Bidual
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.Modules.Dual
public import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
public import TauCeti.AlgebraicGeometry.Modules.Stalk
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Basic
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Convert a morphism `b : L ⟶ M` of finite locally free sheaves on a scheme `T` into the
corresponding global section `𝒪_T ⟶ M ⊗ L^∨`. -/
def sectionOfFLFHom {T : Scheme.{u}} {L M : FiniteLocallyFreeSheaf T}
    (b : L.obj ⟶ M.obj) : 𝟙_ T.Modules ⟶ (M ⊗ L.dual).obj :=
  letI : L.obj.IsLocallyFree := L.property.1
  letI : L.obj.IsFinitePresentation := L.property.2
  MonoidalClosed.curry' b ≫
    inv ((TauCeti.dualTensorIhom L.obj).app M.obj) ≫
    (β_ L.dual.obj M.obj).hom

/-- Unfolding equation for `sectionOfFLFHom`. -/
theorem sectionOfFLFHom_def {T : Scheme.{u}} {L M : FiniteLocallyFreeSheaf T}
    (b : L.obj ⟶ M.obj) :
    letI : L.obj.IsLocallyFree := L.property.1
    letI : L.obj.IsFinitePresentation := L.property.2
    sectionOfFLFHom b =
      MonoidalClosed.curry' b ≫
        inv ((TauCeti.dualTensorIhom L.obj).app M.obj) ≫
        (β_ L.dual.obj M.obj).hom := by
  unfold sectionOfFLFHom
  rfl

/-- In any symmetric monoidal closed category where `X ≅ 𝟙_ C` and `dualTensorIhom X` is an
isomorphism at `X`, the composite of coevaluation with evaluation is `𝟙 (𝟙_ C)`. -/
private theorem coev_comp_ev_of_iso_unit {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] {X : C}
    [IsIso ((TauCeti.dualTensorIhom X).app X)]
    [IsIso ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C))]
    (e : X ≅ 𝟙_ C) :
    MonoidalClosed.id X ≫ inv ((TauCeti.dualTensorIhom X).app X) ≫
      (β_ (X ⟶[C] 𝟙_ C) X).hom ≫ (ihom.ev X).app (𝟙_ C) = 𝟙 (𝟙_ C) := by
  let d : (𝟙_ C ⟶[C] 𝟙_ C) ⟶ (X ⟶[C] 𝟙_ C) := (MonoidalClosed.pre e.hom).app (𝟙_ C)
  let dInv : (X ⟶[C] 𝟙_ C) ⟶ (𝟙_ C ⟶[C] 𝟙_ C) := (MonoidalClosed.pre e.inv).app (𝟙_ C)
  have hd : d ≫ dInv = 𝟙 (𝟙_ C ⟶[C] 𝟙_ C) := by
    dsimp [d, dInv]
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  have hdInv : dInv ≫ d = 𝟙 (X ⟶[C] 𝟙_ C) := by
    dsimp [d, dInv]
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app]
  let φ : (X ⟶[C] X) ⟶ (𝟙_ C ⟶[C] 𝟙_ C) :=
    (MonoidalClosed.pre e.inv).app X ≫ (ihom (𝟙_ C)).map e.hom
  let φInv : (𝟙_ C ⟶[C] 𝟙_ C) ⟶ (X ⟶[C] X) :=
    (ihom (𝟙_ C)).map e.inv ≫ (MonoidalClosed.pre e.hom).app X
  have hφ : φ ≫ φInv = 𝟙 (X ⟶[C] X) := by
    dsimp [φ, φInv]
    rw [Category.assoc, ← Category.assoc ((ihom (𝟙_ C)).map e.hom), ← Functor.map_comp,
      Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id, NatTrans.id_app]
  have hφInv : φInv ≫ φ = 𝟙 (𝟙_ C ⟶[C] 𝟙_ C) := by
    dsimp [φ, φInv]
    rw [Category.assoc, ← Category.assoc ((MonoidalClosed.pre e.hom).app X), ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id, NatTrans.id_app,
      Category.id_comp, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  have hDTI : (dInv ⊗ₘ e.hom) ≫ (TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C) =
      (TauCeti.dualTensorIhom X).app X ≫ φ := by
    apply MonoidalClosed.uncurry_injective
    dsimp [φ]
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev]
    rw [show (𝟙_ C ◁ (ihom (𝟙_ C)).map e.hom) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) =
        (ihom.ev (𝟙_ C)).app X ≫ e.hom from by
      simpa [MonoidalClosed.uncurry_eq] using MonoidalClosed.uncurry_ihom_map (A := 𝟙_ C) e.hom]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev_assoc]
    rw [MonoidalCategory.whisker_exchange_assoc]
    rw [TauCeti.whiskerLeft_dualTensorIhom_app_comp_ev_assoc]
    rw [MonoidalCategory.tensorHom_def', MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [MonoidalCategory.associator_inv_naturality_middle_assoc,
      ← MonoidalCategory.comp_whiskerRight_assoc]
    dsimp [dInv]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev]
    rw [MonoidalCategory.comp_whiskerRight_assoc,
      MonoidalCategory.associator_inv_naturality_left_assoc]
    rw [MonoidalCategory.associator_inv_naturality_right_assoc]
    rw [MonoidalCategory.whisker_exchange_assoc]
    rw [← MonoidalCategory.leftUnitor_naturality e.hom]
    rw [MonoidalCategory.whisker_exchange_assoc]
  have hID : MonoidalClosed.id X ≫ φ = MonoidalClosed.id (𝟙_ C) := by
    apply MonoidalClosed.uncurry_injective
    dsimp [φ]
    rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [show (𝟙_ C ◁ (ihom (𝟙_ C)).map e.hom) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) =
        (ihom.ev (𝟙_ C)).app X ≫ e.hom from by
      simpa [MonoidalClosed.uncurry_eq] using MonoidalClosed.uncurry_ihom_map (A := 𝟙_ C) e.hom]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev_assoc]
    rw [MonoidalCategory.whisker_exchange_assoc]
    have hx : (X ◁ MonoidalClosed.id X) ≫ (ihom.ev X).app X = (ρ_ X).hom := by
      simp [MonoidalClosed.id]
    have h1 : (𝟙_ C ◁ MonoidalClosed.id (𝟙_ C)) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) = (ρ_ (𝟙_ C)).hom := by
      rw [← MonoidalClosed.uncurry_eq, MonoidalClosed.id, MonoidalClosed.uncurry_curry]
    rw [← Category.assoc (X ◁ MonoidalClosed.id X), hx, h1]
    rw [MonoidalCategory.rightUnitor_naturality_assoc, Iso.inv_hom_id, Category.comp_id]
  have hcoev : MonoidalClosed.id X ≫ inv ((TauCeti.dualTensorIhom X).app X) =
      MonoidalClosed.id (𝟙_ C) ≫ inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) ≫
        (d ⊗ₘ e.inv) := by
    have hcompInv : (d ⊗ₘ e.inv) ≫ (dInv ⊗ₘ e.hom) = 𝟙 _ := by
      rw [MonoidalCategory.tensorHom_comp_tensorHom, hd, Iso.inv_hom_id,
        MonoidalCategory.id_tensorHom_id]
    have hDTI' : (TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C) =
        (d ⊗ₘ e.inv) ≫ (TauCeti.dualTensorIhom X).app X ≫ φ := by
      rw [← hDTI, ← Category.assoc, hcompInv, Category.id_comp]
    apply (cancel_mono ((TauCeti.dualTensorIhom X).app X)).mp
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have hstep1 : MonoidalClosed.id X = MonoidalClosed.id (𝟙_ C) ≫ φInv := by
      rw [← hID, Category.assoc, hφ, Category.comp_id]
    have hstep2 : MonoidalClosed.id (𝟙_ C) ≫ inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) ≫
          ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C) ≫ φInv) =
        MonoidalClosed.id (𝟙_ C) ≫ φInv := by
      simp only [IsIso.inv_hom_id_assoc]
    have hstep3 : MonoidalClosed.id (𝟙_ C) ≫ inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) ≫
          ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C) ≫ φInv) =
        MonoidalClosed.id (𝟙_ C) ≫ inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) ≫
          (d ⊗ₘ e.inv) ≫ (TauCeti.dualTensorIhom X).app X := by
      have h' : (TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C) ≫ φInv =
          (d ⊗ₘ e.inv) ≫ (TauCeti.dualTensorIhom X).app X := by
        rw [hDTI', Category.assoc, Category.assoc, hφ, Category.comp_id]
      rw [h']
    rw [hstep1, ← hstep2, hstep3]
    simp only [Category.assoc]
  have hev : (d ⊗ₘ e.inv) ≫ (β_ (X ⟶[C] 𝟙_ C) X).hom ≫ (ihom.ev X).app (𝟙_ C) =
      (β_ (𝟙_ C ⟶[C] 𝟙_ C) (𝟙_ C)).hom ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) := by
    rw [MonoidalCategory.tensorHom_def', Category.assoc,
      BraidedCategory.braiding_naturality_left_assoc]
    dsimp [d]
    rw [MonoidalClosed.id_tensor_pre_app_comp_ev]
    rw [← BraidedCategory.braiding_naturality_right_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have hunit : MonoidalClosed.id (𝟙_ C) ≫ inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) ≫
      (β_ (𝟙_ C ⟶[C] 𝟙_ C) (𝟙_ C)).hom ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) = 𝟙 (𝟙_ C) := by
    have hinv : inv ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C)) =
        (ρ_ (𝟙_ C ⟶[C] 𝟙_ C)).inv := by
      apply IsIso.inv_eq_of_hom_inv_id
      rw [TauCeti.dualTensorIhom_app_unit]
      exact (ρ_ _).hom_inv_id
    rw [hinv]
    rw [← Category.assoc (ρ_ _).inv, ← Category.assoc (MonoidalClosed.id (𝟙_ C))]
    have hbr : (ρ_ (𝟙_ C ⟶[C] 𝟙_ C)).inv ≫ (β_ (𝟙_ C ⟶[C] 𝟙_ C) (𝟙_ C)).hom =
        (λ_ (𝟙_ C ⟶[C] 𝟙_ C)).inv := by
      rw [Iso.inv_comp_eq, Iso.eq_comp_inv]
      exact CategoryTheory.braiding_leftUnitor _
    rw [hbr]
    have hnat : MonoidalClosed.id (𝟙_ C) ≫ (λ_ (𝟙_ C ⟶[C] 𝟙_ C)).inv =
        (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ MonoidalClosed.id (𝟙_ C)) :=
      MonoidalCategory.leftUnitor_inv_naturality (MonoidalClosed.id (𝟙_ C))
    rw [hnat, Category.assoc]
    have hunc : (𝟙_ C ◁ MonoidalClosed.id (𝟙_ C)) ≫ (ihom.ev (𝟙_ C)).app (𝟙_ C) =
        (λ_ (𝟙_ C)).hom := by
      rw [MonoidalCategory.unitors_equal, ← MonoidalClosed.uncurry_eq, MonoidalClosed.id,
        MonoidalClosed.uncurry_curry]
    rw [hunc, Iso.inv_hom_id]
  rw [← Category.assoc (MonoidalClosed.id X), hcoev, Category.assoc, Category.assoc, hev]
  exact hunit

/-- Abstract core of `sectionOfFLFHom_exists_retraction` in any symmetric monoidal closed
category. -/
private theorem sectionOfHom_comp_retraction_core {C : Type*} [Category C] [MonoidalCategory C]
    [SymmetricCategory C] [MonoidalClosed C] {L M : C}
    [IsIso ((TauCeti.dualTensorIhom L).app M)]
    [IsIso ((TauCeti.dualTensorIhom L).app L)]
    [IsIso ((TauCeti.dualTensorIhom (𝟙_ C)).app (𝟙_ C))]
    (e : L ≅ 𝟙_ C) {b : L ⟶ M} {r : M ⟶ L} (hbr : b ≫ r = 𝟙 L) :
    (MonoidalClosed.curry' b ≫ inv ((TauCeti.dualTensorIhom L).app M) ≫
      (β_ (L ⟶[C] 𝟙_ C) M).hom) ≫
    ((r ⊗ₘ 𝟙 (L ⟶[C] 𝟙_ C)) ≫
      (β_ L (L ⟶[C] 𝟙_ C)).hom ≫
      (β_ (L ⟶[C] 𝟙_ C) L).hom ≫
      (ihom.ev L).app (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  have hcurry : MonoidalClosed.curry' b ≫ (ihom L).map r = MonoidalClosed.id L := by
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_eq, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [show (L ◁ (ihom L).map r) ≫ (ihom.ev L).app L = (ihom.ev L).app M ≫ r from by
      simp [MonoidalClosed.uncurry_eq]]
    rw [← Category.assoc, ← MonoidalClosed.uncurry_eq]
    rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry, Category.assoc, hbr,
      Category.comp_id]
    rw [MonoidalClosed.id, MonoidalClosed.uncurry_curry]
  have hnat : inv ((TauCeti.dualTensorIhom L).app M) ≫ (𝟙 (L ⟶[C] 𝟙_ C) ⊗ₘ r) =
      (ihom L).map r ≫ inv ((TauCeti.dualTensorIhom L).app L) := by
    rw [IsIso.inv_comp_eq, ← Category.assoc, IsIso.eq_comp_inv]
    simpa [MonoidalCategory.tensorHom_def] using (TauCeti.dualTensorIhom L).naturality r
  have hbr' : (β_ (L ⟶[C] 𝟙_ C) M).hom ≫ (r ⊗ₘ 𝟙 (L ⟶[C] 𝟙_ C)) =
      (𝟙 (L ⟶[C] 𝟙_ C) ⊗ₘ r) ≫ (β_ (L ⟶[C] 𝟙_ C) L).hom := by
    exact (BraidedCategory.braiding_naturality (𝟙 (L ⟶[C] 𝟙_ C)) r).symm
  simp only [Category.assoc]
  rw [← Category.assoc (β_ (L ⟶[C] 𝟙_ C) M).hom, hbr', Category.assoc]
  rw [← Category.assoc (β_ (L ⟶[C] 𝟙_ C) L).hom, SymmetricCategory.symmetry, Category.id_comp]
  rw [← Category.assoc (inv ((TauCeti.dualTensorIhom L).app M)), hnat, Category.assoc]
  rw [← Category.assoc (MonoidalClosed.curry' b), hcurry]
  exact coev_comp_ev_of_iso_unit e

/-- If `L` is trivial (`L ≅ 𝟙_`) and `b : L ⟶ M` has a left inverse `r : M ⟶ L`,
then the corresponding global section `sectionOfFLFHom b : 𝒪_T ⟶ M ⊗ L^∨` has a left inverse. -/
theorem sectionOfFLFHom_exists_retraction {T : Scheme.{u}}
    {L M : FiniteLocallyFreeSheaf T} (e : L.obj ≅ 𝟙_ T.Modules)
    {b : L.obj ⟶ M.obj} {r : M.obj ⟶ L.obj} (hbr : b ≫ r = 𝟙 L.obj) :
    ∃ ρ : (M ⊗ L.dual).obj ⟶ 𝟙_ T.Modules, sectionOfFLFHom b ≫ ρ = 𝟙 (𝟙_ T.Modules) := by
  haveI : L.obj.IsLocallyFree := L.property.1
  haveI : L.obj.IsFinitePresentation := L.property.2
  haveI : IsIso (TauCeti.dualTensorIhom L.obj) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree L.obj
  haveI : IsIso ((TauCeti.dualTensorIhom L.obj).app M.obj) := inferInstance
  haveI : IsIso ((TauCeti.dualTensorIhom L.obj).app L.obj) := inferInstance
  haveI : IsIso (TauCeti.dualTensorIhom (𝟙_ T.Modules)) :=
    Scheme.Modules.isIso_dualTensorIhom_of_isLocallyFree (𝟙_ T.Modules)
  haveI : IsIso ((TauCeti.dualTensorIhom (𝟙_ T.Modules)).app (𝟙_ T.Modules)) := inferInstance
  exact ⟨(r ⊗ₘ 𝟙 (L.obj ⟶[T.Modules] 𝟙_ T.Modules)) ≫
      (β_ L.obj (L.obj ⟶[T.Modules] 𝟙_ T.Modules)).hom ≫
      (β_ (L.obj ⟶[T.Modules] 𝟙_ T.Modules) L.obj).hom ≫
      (ihom.ev L.obj).app (𝟙_ T.Modules),
    sectionOfHom_comp_retraction_core e hbr⟩

/-- On a scheme `T`, an epimorphism `q : M ⟶ L` onto an invertible sheaf `L` admits a local
trivialization of `L` and a local right inverse of `q` around every point `p ∈ T`. -/
theorem scheme_epi_local_retraction {T : Scheme.{u}} {M L : T.Modules}
    (hinv : TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible T L)
    (q : M ⟶ L) [Epi q] (p : T) :
    ∃ (W : TopologicalSpace.OpenNhds p)
      (_ : Nonempty ((Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj L ≅
        𝟙_ (Scheme.Opens.toScheme W.val).Modules))
      (sec : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj L ⟶
        (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj M),
      sec ≫ (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map q = 𝟙 _ := by
  obtain ⟨ι, Ucov, hUcov, eU⟩ :=
    (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible_iff_exists_isOpenCover).mp hinv
  obtain ⟨idx, hpV⟩ := hUcov.exists_mem p
  let V : T.Opens := Ucov idx
  let eV : (Scheme.Modules.pullback V.ι).obj L ≅ SheafOfModules.unit V.toScheme.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback V.ι).app L).symm ≪≫ (eU idx).some.symm
  let pV : V.toScheme := ⟨p, hpV⟩
  let MV := (Scheme.Modules.pullback V.ι).obj M
  let LV := (Scheme.Modules.pullback V.ι).obj L
  let qV : MV ⟶ LV := (Scheme.Modules.pullback V.ι).map q
  haveI : Epi qV := by
    haveI := Functor.preservesEpimorphisms_of_adjunction
      (Scheme.Modules.pullbackPushforwardAdjunction V.ι)
    infer_instance
  let gTop : Γ(LV, ⊤) := (Scheme.Modules.unitHomEquivTop LV) eV.inv
  obtain ⟨ζ, hζ⟩ := Scheme.Modules.Hom.stalkₗ_surjective_of_epi qV pV
    (LV.presheaf.germ ⊤ pV trivial gTop)
  obtain ⟨W₀, hpW₀, s₀, hs₀⟩ := MV.presheaf.exists_germ_eq ζ
  have heq : LV.presheaf.germ W₀ pV hpW₀ (qV.app W₀ s₀) =
      LV.presheaf.germ W₀ pV hpW₀ (LV.presheaf.map (homOfLE le_top).op gTop) := by
    have h1 : LV.presheaf.germ W₀ pV hpW₀ (qV.app W₀ s₀) =
        qV.stalkₗ pV (MV.presheaf.germ W₀ pV hpW₀ s₀) := by
      exact (Scheme.Modules.Hom.stalkₗ_germ qV W₀ pV hpW₀ s₀).symm
    rw [h1, hs₀, hζ]
    exact (LV.presheaf.germ_res_apply (homOfLE le_top) pV hpW₀ gTop).symm
  obtain ⟨W₁, hpW₁, i₁, i₂, hsec⟩ := LV.presheaf.germ_eq pV hpW₀ hpW₀ _ _ heq
  let ι₀ : Scheme.Opens.toScheme W₁ ⟶ T := Scheme.Opens.ι W₁ ≫ V.ι
  haveI : IsOpenImmersion ι₀ := inferInstance
  let W_open : T.Opens := ι₀.opensRange
  have hpW : p ∈ W_open := ⟨⟨pV, hpW₁⟩, rfl⟩
  let W : TopologicalSpace.OpenNhds p := ⟨W_open, hpW⟩
  let eW₀ : Scheme.Opens.toScheme W₁ ≅ Scheme.Opens.toScheme W_open := ι₀.isoOpensRange
  let j : Scheme.Opens.toScheme W_open ⟶ V.toScheme := eW₀.inv ≫ Scheme.Opens.ι W₁
  have hj_comp : j ≫ V.ι = Scheme.Opens.ι W_open := by
    simp only [j, Category.assoc]
    change eW₀.inv ≫ ι₀ = Scheme.Opens.ι W_open
    exact ι₀.isoOpensRange_inv_comp
  let eW : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj L ≅
      𝟙_ (Scheme.Opens.toScheme W.val).Modules :=
    (Scheme.Modules.pullbackCongr hj_comp.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp j V.ι).app L).symm ≪≫
      (Scheme.Modules.pullback j).mapIso eV ≪≫
      Scheme.Modules.pullbackObjUnitIso j
  let isoM : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj M ≅
      (Scheme.Modules.pullback j).obj MV :=
    (Scheme.Modules.pullbackCongr hj_comp.symm).app M ≪≫
      ((Scheme.Modules.pullbackComp j V.ι).app M).symm
  let isoL : (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).obj L ≅
      (Scheme.Modules.pullback j).obj LV :=
    (Scheme.Modules.pullbackCongr hj_comp.symm).app L ≪≫
      ((Scheme.Modules.pullbackComp j V.ι).app L).symm
  have hq_nat : isoM.inv ≫ (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map q =
      (Scheme.Modules.pullback j).map qV ≫ isoL.inv := by
    dsimp [isoM, isoL, qV]
    rw [Category.assoc, ← (Scheme.Modules.pullbackCongr hj_comp.symm).inv.naturality q]
    rw [← Category.assoc, ← (Scheme.Modules.pullbackComp j V.ι).hom.naturality q, Category.assoc]
    rfl
  have hpre : (⊤ : (Scheme.Opens.toScheme W_open).Opens) ≤ j ⁻¹ᵁ W₁ := by
    intro x _
    change (Scheme.Opens.ι W₁ (eW₀.inv x)) ∈ W₁
    exact (eW₀.inv x).2
  let s₁ : Γ(MV, W₁) := MV.presheaf.map i₁.op s₀
  let sW : Γ((Scheme.Modules.pullback j).obj MV, ⊤) :=
    j.pullbackSectionsLE MV W₁ ⊤ hpre s₁
  let sec₀ : SheafOfModules.unit (Scheme.Opens.toScheme W_open).ringCatSheaf ⟶
      (Scheme.Modules.pullback j).obj MV :=
    (Scheme.Modules.unitHomEquivTop _).symm sW
  have hsec₀ : sec₀ ≫ (Scheme.Modules.pullback j).map qV =
      (Scheme.Modules.pullbackObjUnitIso j).inv ≫ (Scheme.Modules.pullback j).map eV.inv := by
    apply (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback j).obj LV)).injective
    have hcomp : ((Scheme.Modules.pullback j).obj LV).unitHomEquivTop
        (sec₀ ≫ (Scheme.Modules.pullback j).map qV) =
        ((Scheme.Modules.pullback j).map qV).app ⊤ sW :=
      (Scheme.Modules.unitHomEquivTop_comp ((Scheme.Modules.pullback j).obj MV)
        sec₀ ((Scheme.Modules.pullback j).map qV)).trans
        (congrArg (((Scheme.Modules.pullback j).map qV).app ⊤)
          (Equiv.apply_symm_apply _ sW))
    rw [hcomp]
    rw [Scheme.Hom.pullbackSectionsLE_naturality]
    have hq_s₁ : qV.app W₁ s₁ = LV.presheaf.map (homOfLE le_top : W₁ ⟶ ⊤).op gTop := by
      have hnat := congrArg (fun f => f s₀) (qV.val.naturality i₁.op)
      change qV.app W₁ (MV.presheaf.map i₁.op s₀) = LV.presheaf.map i₁.op (qV.app W₀ s₀) at hnat
      rw [hnat, hsec]
      rw [← LV.presheaf.map_comp_apply]
      rfl
    rw [hq_s₁, Scheme.Hom.pullbackSectionsLE_map j LV ⊤ ⊤ j.preimage_top.ge
      (homOfLE le_top : W₁ ⟶ ⊤) hpre gTop, Scheme.Hom.pullbackSectionsLE_top]
    have hev_top : Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback j).obj LV)
        ((Scheme.Modules.pullbackObjUnitIso j).inv ≫ (Scheme.Modules.pullback j).map eV.inv) =
        j.pullbackSections LV ⊤ gTop := by
      let oneV : Γ(𝟙_ V.toScheme.Modules, ⊤) :=
        (1 : V.toScheme.ringCatSheaf.obj.obj (op ⊤))
      have h1' : ((Scheme.Modules.pullback j).map eV.inv).app ⊤
            (j.pullbackSections (𝟙_ V.toScheme.Modules) ⊤ oneV) =
          j.pullbackSections LV ⊤ (eV.inv.app ⊤ oneV) := by
        have hnat := Scheme.Hom.pullbackSectionsLE_naturality j (𝟙_ V.toScheme.Modules) ⊤ ⊤
          j.preimage_top.ge (eV.inv : 𝟙_ V.toScheme.Modules ⟶ LV) oneV
        simpa only [Scheme.Hom.pullbackSectionsLE_top] using hnat
      have h2' := pullbackObjUnitIso_pullbackSectionsLE j ⊤ ⊤ j.preimage_top.ge oneV
      rw [Scheme.Hom.pullbackSectionsLE_top] at h2'
      have h2'' := congrArg ((Scheme.Modules.pullbackObjUnitIso j).inv.app ⊤) h2'
      have hlhs : ((Scheme.Modules.pullbackObjUnitIso j).inv.app ⊤)
          (((Scheme.Modules.pullbackObjUnitIso j).hom.app ⊤)
            (j.pullbackSections (𝟙_ V.toScheme.Modules) ⊤ oneV)) =
          j.pullbackSections (𝟙_ V.toScheme.Modules) ⊤ oneV :=
        congrArg (fun f => f.app ⊤ (j.pullbackSections (𝟙_ V.toScheme.Modules) ⊤ oneV))
          (Scheme.Modules.pullbackObjUnitIso j).hom_inv_id
      rw [hlhs] at h2''
      have hone : j.appLE ⊤ ⊤ j.preimage_top.ge oneV =
          (1 : (Scheme.Opens.toScheme W_open).ringCatSheaf.obj.obj (op ⊤)) :=
        map_one (j.appLE ⊤ ⊤ j.preimage_top.ge).hom
      have hunit_eq : ((Scheme.Modules.pullback j).obj LV).unitHomEquivTop
          ((Scheme.Modules.pullbackObjUnitIso j).inv ≫ (Scheme.Modules.pullback j).map eV.inv) =
          ((Scheme.Modules.pullback j).map eV.inv).app ⊤
            (((Scheme.Modules.pullbackObjUnitIso j).inv.app ⊤)
              (1 : (Scheme.Opens.toScheme W_open).ringCatSheaf.obj.obj (op ⊤))) := by
        rw [Scheme.Modules.unitHomEquivTop_apply]
        rfl
      have hgTop_eq : eV.inv.app ⊤ oneV = gTop :=
        (Scheme.Modules.unitHomEquivTop_apply LV eV.inv).symm
      rw [hunit_eq, ← hone, ← h2'', h1', hgTop_eq]
    exact hev_top.symm
  refine ⟨W, ⟨eW⟩, eW.hom ≫ sec₀ ≫ isoM.inv, ?_⟩
  have hmid : (sec₀ ≫ isoM.inv) ≫ (Scheme.Modules.pullback (Scheme.Opens.ι W.val)).map q =
      (Scheme.Modules.pullbackObjUnitIso j).inv ≫ (Scheme.Modules.pullback j).map eV.inv ≫
        isoL.inv := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (sec₀ ≫ ·) hq_nat).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ isoL.inv) hsec₀).trans ?_
    exact Category.assoc _ _ _
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (eW.hom ≫ ·) hmid).trans ?_
  change ((Scheme.Modules.pullbackCongr hj_comp.symm).hom.app L ≫
        (Scheme.Modules.pullbackComp j V.ι).inv.app L ≫
        (Scheme.Modules.pullback j).map eV.hom ≫
        (Scheme.Modules.pullbackObjUnitIso j).hom) ≫
      ((Scheme.Modules.pullbackObjUnitIso j).inv ≫
        (Scheme.Modules.pullback j).map eV.inv ≫
        (Scheme.Modules.pullbackComp j V.ι).hom.app L ≫
        (Scheme.Modules.pullbackCongr hj_comp.symm).inv.app L) =
    𝟙 _
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc ((Scheme.Modules.pullback j).map eV.hom),
    show (Scheme.Modules.pullback j).map eV.hom ≫ (Scheme.Modules.pullback j).map eV.inv =
      𝟙 ((Scheme.Modules.pullback j).obj ((Scheme.Modules.pullback V.ι).obj L)) from
      ((Scheme.Modules.pullback j).mapIso eV).hom_inv_id,
    Category.id_comp, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_app]

end HodgeAtoms.Stack
