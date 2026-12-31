module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.StandardSmooth
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.PullbackHom
public import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.PullHom
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Limits Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Descent

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

lemma totalSpace_linearForms_map_eq {X : Scheme.{u}} (M : X.Modules)
    {T T' : Over X} (u : T' ⟶ T)
    (s : (PB T).obj M ⟶ (PB T).obj (UnitModule X)) :
    ((LinearForms M (UnitModule X)).map u.op s :
        (PB T').obj M ⟶ (PB T').obj (UnitModule X)) =
      (Scheme.Modules.pullbackCongr (Over.w u)).inv.app M ≫
        (Scheme.Modules.pullbackComp u.left T.hom).inv.app M ≫
          (Scheme.Modules.pullback u.left).map s ≫
            (Scheme.Modules.pullbackComp u.left T.hom).hom.app (UnitModule X) ≫
              (Scheme.Modules.pullbackCongr (Over.w u)).hom.app (UnitModule X) := by
  change Pseudofunctor.LocallyDiscreteOpToCat.pullHom
      (F := TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor)
      s u.left T'.hom T'.hom (Over.w u) (Over.w u) = _
  exact TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom
    s u.left T'.hom T'.hom (Over.w u) (Over.w u)

/-- The total space projection of any finite locally free sheaf on a scheme is smooth. -/
theorem smooth_totalSpaceScheme {T : Scheme.{u}} (E : FiniteLocallyFreeSheaf T) :
    Smooth ((totalSpaceScheme T).obj E).hom := by
  have hLoc : IsZariskiLocalAtTarget @Smooth.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtTarget @Smooth.{u}
  have : MorphismProperty.RespectsIso @Smooth.{u} := hLoc.toRespects
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
  rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth.{u}) 𝒰]
  intro i
  obtain ⟨I, hI, ⟨e⟩⟩ := h i
  let f := 𝒰.f i
  let e' : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
    ObjectProperty.isoMk _
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫ e ≪≫
        eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
  let iso : (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E) ≅
      affineSpaceOver (𝒰.X i) I :=
    ((totalSpaceSchemeBaseChangeIso f).app E).symm ≪≫
      (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫
      totalSpaceFreeIso (𝒰.X i) I
  have : SmoothOfRelativeDimension (Nat.card I) (affineSpaceOver (𝒰.X i) I).hom :=
    AffineSpace.smoothOfRelativeDimension_of_card_eq (𝒰.X i) rfl
  have hAff : Smooth (affineSpaceOver (𝒰.X i) I).hom :=
    SmoothOfRelativeDimension.smooth (Nat.card I) (affineSpaceOver (𝒰.X i) I).hom
  have hw : iso.hom.left ≫ (affineSpaceOver (𝒰.X i) I).hom =
      ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E)).hom :=
    Over.w ((MorphismProperty.Over.forget _ _ (𝒰.X i)).map iso.hom)
  have : IsIso iso.hom.left :=
    ((MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso iso).isIso_hom
  change Smooth ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme T).obj E)).hom
  rw [← hw]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @Smooth)
    iso.hom.left (affineSpaceOver (𝒰.X i) I).hom).mpr hAff

private lemma dualTotalTangentIso_nat {X : Scheme.{0}} (W : FiniteLocallyFreeSheaf X)
    {T₁ T₂ : Over X} (u : T₂ ⟶ T₁) (v : T₁ ⟶ DualTotal W) :
    totalSpaceDualHomEquiv W T₂ (u ≫ v) ≫ (Scheme.Modules.pullbackObjUnitIso T₂.hom).inv =
      ((LinearForms W.obj (UnitModule X)).map u.op
        (totalSpaceDualHomEquiv W T₁ v ≫ (Scheme.Modules.pullbackObjUnitIso T₁.hom).inv) :
        (PB T₂).obj W.obj ⟶ (PB T₂).obj (UnitModule X)) := by
  have hEval (T : Over X) (t : T ⟶ DualTotal W) :
      totalSpaceDualHomEquiv W T t ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv =
        totalSpaceIhomHomEquiv W (𝟙_ _) T t := by
    rw [totalSpaceDualHomEquiv_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h1 := hEval T₂ (u ≫ v)
  have h2 : totalSpaceIhomHomEquiv W (𝟙_ _) T₂ (u ≫ v) =
      (Scheme.Modules.pullbackCongr (Over.w u)).inv.app W.obj ≫
        (Scheme.Modules.pullbackComp u.left T₁.hom).inv.app W.obj ≫
        (Scheme.Modules.pullback u.left).map (totalSpaceIhomHomEquiv W (𝟙_ _) T₁ v) ≫
        (Scheme.Modules.pullbackComp u.left T₁.hom).hom.app (UnitModule X) ≫
        (Scheme.Modules.pullbackCongr (Over.w u)).hom.app (UnitModule X) := by
    obtain ⟨X₁, q₁, rfl⟩ := Over.mk_surjective T₁
    obtain ⟨X₂, q₂, rfl⟩ := Over.mk_surjective T₂
    simpa [Category.assoc] using totalSpaceIhomHomEquiv_comp W (𝟙_ _) q₁ u.left (Over.w u) v
  have h3 := totalSpace_linearForms_map_eq W.obj u
    (totalSpaceDualHomEquiv W T₁ v ≫ (Scheme.Modules.pullbackObjUnitIso T₁.hom).inv)
  have h4 : ((LinearForms W.obj (UnitModule X)).map u.op
        (totalSpaceDualHomEquiv W T₁ v ≫ (Scheme.Modules.pullbackObjUnitIso T₁.hom).inv) :
        (PB T₂).obj W.obj ⟶ (PB T₂).obj (UnitModule X)) =
      totalSpaceIhomHomEquiv W (𝟙_ _) T₂ (u ≫ v) :=
    h3.trans ((congrArg (fun k =>
      (Scheme.Modules.pullbackCongr (Over.w u)).inv.app W.obj ≫
        (Scheme.Modules.pullbackComp u.left T₁.hom).inv.app W.obj ≫
        (Scheme.Modules.pullback u.left).map k ≫
        (Scheme.Modules.pullbackComp u.left T₁.hom).hom.app (UnitModule X) ≫
        (Scheme.Modules.pullbackCongr (Over.w u)).hom.app (UnitModule X))
      (hEval T₁ v)).trans h2.symm)
  exact h1.trans h4.symm

/-- The functor of points of the dual bundle `DualTotal W` is naturally isomorphic to the
presheaf of linear forms `LinearForms W.obj (UnitModule X)`, sending a point `v : T ⟶ DualTotal W`
to `totalSpaceDualHomEquiv W T v ≫ (pullbackObjUnitIso T.hom).inv`. -/
def dualTotalTangentIso {X : Scheme.{0}} (W : FiniteLocallyFreeSheaf X) :
    yoneda.obj (DualTotal W) ≅ LinearForms W.obj (UnitModule X) :=
  NatIso.ofComponents
    (fun T =>
      { hom := ↾fun v =>
          totalSpaceDualHomEquiv W T.unop v ≫ (Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv
        inv := ↾fun φ =>
          (totalSpaceDualHomEquiv W T.unop).symm
            (φ ≫ (Scheme.Modules.pullbackObjUnitIso T.unop.hom).hom)
        hom_inv_id := by
          ext v
          let v' : T.unop ⟶ DualTotal W := v
          exact (congrArg (totalSpaceDualHomEquiv W T.unop).symm
            ((Category.assoc _ _ _).trans
              ((congrArg (_ ≫ ·) (Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv_hom_id).trans
                (Category.comp_id _)))).trans ((totalSpaceDualHomEquiv W T.unop).symm_apply_apply v')
        inv_hom_id := by
          ext φ
          let φ' : (PB T.unop).obj W.obj ⟶ (PB T.unop).obj (UnitModule X) := φ
          exact ((congrArg (· ≫ (Scheme.Modules.pullbackObjUnitIso T.unop.hom).inv)
            ((totalSpaceDualHomEquiv W T.unop).apply_symm_apply _)).trans
            (Category.assoc _ _ _)).trans
            ((congrArg (φ' ≫ ·) (Scheme.Modules.pullbackObjUnitIso T.unop.hom).hom_inv_id).trans
              (Category.comp_id _)) })
    (fun {T₁ T₂} u => by
      ext v
      exact dualTotalTangentIso_nat W u.unop v)

private def pullbackLinearFormsHom {X' X : Scheme.{0}} (h : X' ⟶ X) (M : X.Modules)
    (T : (Over X')ᵒᵖ) :
    ((Over.map h).op ⋙ LinearForms M (UnitModule X)).obj T ⟶
      (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule X')).obj T :=
  ↾fun x =>
    (Scheme.Modules.pullbackComp T.unop.hom h).hom.app M ≫ x ≫
      (Scheme.Modules.pullbackComp T.unop.hom h).inv.app (UnitModule X) ≫
      (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).hom

private lemma pullbackLinearFormsTransportIso_nat {X' X : Scheme.{0}} (h : X' ⟶ X) (M : X.Modules)
    {T₁ T₂ : Over X'} (u : T₂ ⟶ T₁)
    (x : ((Over.map h).op ⋙ LinearForms M (UnitModule X)).obj (op T₁)) :
    pullbackLinearFormsHom h M (op T₂)
        ((LinearForms M (UnitModule X)).map ((Over.map h).map u).op x) =
      (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule X')).map u.op
        (pullbackLinearFormsHom h M (op T₁) x) := by
  let x' : (Scheme.Modules.pullback (T₁.hom ≫ h)).obj M ⟶
      (Scheme.Modules.pullback (T₁.hom ≫ h)).obj (UnitModule X) := x
  let y' : (PB T₁).obj ((Scheme.Modules.pullback h).obj M) ⟶ (PB T₁).obj (UnitModule X') :=
    (Scheme.Modules.pullbackComp T₁.hom h).hom.app M ≫ x' ≫
      (Scheme.Modules.pullbackComp T₁.hom h).inv.app (UnitModule X) ≫
      (PB T₁).map (Scheme.Modules.pullbackObjUnitIso h).hom
  have hmapL := totalSpace_linearForms_map_eq M ((Over.map h).map u) x'
  have hmapR := totalSpace_linearForms_map_eq ((Scheme.Modules.pullback h).obj M) u y'
  have hgen : ∀ {X₁ X₂ : Scheme.{0}} (f : X₁ ⟶ X') (f' : X₂ ⟶ X') (g : X₂ ⟶ X₁)
      (hg : g ≫ f = f') (hgH' : g ≫ (f ≫ h) = f' ≫ h)
      (x₀ : (Scheme.Modules.pullback (f ≫ h)).obj M ⟶ (Scheme.Modules.pullback (f ≫ h)).obj (UnitModule X)),
      (Scheme.Modules.pullbackComp f' h).hom.app M ≫
          ((Scheme.Modules.pullbackCongr hgH').inv.app M ≫
            (Scheme.Modules.pullbackComp g (f ≫ h)).inv.app M ≫
            (Scheme.Modules.pullback g).map x₀ ≫
            (Scheme.Modules.pullbackComp g (f ≫ h)).hom.app (UnitModule X) ≫
            (Scheme.Modules.pullbackCongr hgH').hom.app (UnitModule X)) ≫
          (Scheme.Modules.pullbackComp f' h).inv.app (UnitModule X) ≫
          (Scheme.Modules.pullback f').map (Scheme.Modules.pullbackObjUnitIso h).hom =
        (Scheme.Modules.pullbackCongr hg).inv.app ((Scheme.Modules.pullback h).obj M) ≫
          (Scheme.Modules.pullbackComp g f).inv.app ((Scheme.Modules.pullback h).obj M) ≫
          (Scheme.Modules.pullback g).map
            ((Scheme.Modules.pullbackComp f h).hom.app M ≫ x₀ ≫
              (Scheme.Modules.pullbackComp f h).inv.app (UnitModule X) ≫
              (Scheme.Modules.pullback f).map (Scheme.Modules.pullbackObjUnitIso h).hom) ≫
          (Scheme.Modules.pullbackComp g f).hom.app (UnitModule X') ≫
          (Scheme.Modules.pullbackCongr hg).hom.app (UnitModule X') := by
    intro X₁ X₂ f f' g hg hgH' x₀
    subst hg
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, Iso.refl_inv,
      NatTrans.id_app, Category.id_comp, Category.comp_id, Functor.map_comp, Category.assoc]
    have hLeft :
        (Scheme.Modules.pullbackComp g f).inv.app ((Scheme.Modules.pullback h).obj M) ≫
            (Scheme.Modules.pullback g).map ((Scheme.Modules.pullbackComp f h).hom.app M) =
          (Scheme.Modules.pullbackComp (g ≫ f) h).hom.app M ≫
            (eqToIso (congrArg Scheme.Modules.pullback hgH')).inv.app M ≫
            (Scheme.Modules.pullbackComp g (f ≫ h)).inv.app M := by
      simpa [Category.assoc] using
        Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app g f h M
    have hRight :
        (Scheme.Modules.pullbackComp g (f ≫ h)).hom.app (UnitModule X) ≫
            (eqToIso (congrArg Scheme.Modules.pullback hgH')).hom.app (UnitModule X) ≫
            (Scheme.Modules.pullbackComp (g ≫ f) h).inv.app (UnitModule X) =
          (Scheme.Modules.pullback g).map
              ((Scheme.Modules.pullbackComp f h).inv.app (UnitModule X)) ≫
            (Scheme.Modules.pullbackComp g f).hom.app
              ((Scheme.Modules.pullback h).obj (UnitModule X)) := by
      simpa [Scheme.Modules.pullbackCongr, Category.assoc] using
        Scheme.Modules.pullbackComp_hom_app_comp_pullbackCongr_hom_app_comp_pullbackComp_inv_app
          g f h rfl (UnitModule X)
    rw [reassoc_of% hLeft]
    congr 3
    rw [reassoc_of% hRight]
    congr 2
    exact ((Scheme.Modules.pullbackComp g f).hom.naturality
      (Scheme.Modules.pullbackObjUnitIso h).hom).symm
  exact (congrArg (fun k => (Scheme.Modules.pullbackComp T₂.hom h).hom.app M ≫ k ≫
    (Scheme.Modules.pullbackComp T₂.hom h).inv.app (UnitModule X) ≫
    (PB T₂).map (Scheme.Modules.pullbackObjUnitIso h).hom) hmapL).trans
    ((hgen T₁.hom T₂.hom u.left (Over.w u) (Over.w ((Over.map h).map u)) x').trans hmapR.symm)

private lemma op_comp_map_eq {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) (F : Dᵒᵖ ⥤ Type 0) {X Y : C} (u : Y ⟶ X) {Z : Type 0}
    (g : F.obj (op (L.obj Y)) ⟶ Z) (x : F.obj (op (L.obj X))) :
    ((L.op ⋙ F).map u.op ≫ g) x = g (F.map (L.map u).op x) := rfl

private lemma hom_comp_map_eq {C : Type*} [Category* C]
    (F : Cᵒᵖ ⥤ Type 0) {X Y : C} (u : Y ⟶ X) {Z : Type 0}
    (g : Z ⟶ F.obj (op X)) (x : Z) :
    (g ≫ F.map u.op) x = F.map u.op (g x) := rfl

private lemma pullbackLinearFormsHom_naturality {X' X : Scheme.{0}} (h : X' ⟶ X) (M : X.Modules)
    {T₁ T₂ : (Over X')ᵒᵖ} (u : T₁ ⟶ T₂) :
    ((Over.map h).op ⋙ LinearForms M (UnitModule X)).map u ≫
        pullbackLinearFormsHom h M T₂ =
      pullbackLinearFormsHom h M T₁ ≫
        (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule X')).map u := by
  rcases T₁ with ⟨T₁⟩
  rcases T₂ with ⟨T₂⟩
  rcases u with ⟨u⟩
  let u' : T₂ ⟶ T₁ := u
  ext x
  refine (op_comp_map_eq (Over.map h) (LinearForms M (UnitModule X)) u'
    (pullbackLinearFormsHom h M (op T₂)) x).trans ?_
  exact (pullbackLinearFormsTransportIso_nat h M u' x).trans
    (hom_comp_map_eq (LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule X')) u'
      (pullbackLinearFormsHom h M (op T₁)) x).symm

/-- Base-change transport isomorphism from `(Over.map h).op ⋙ LinearForms M (UnitModule X)` to
`LinearForms ((pullback h).obj M) (UnitModule X')`. -/
def pullbackLinearFormsTransportIso {X' X : Scheme.{0}} (h : X' ⟶ X) (M : X.Modules) :
    (Over.map h).op ⋙ LinearForms M (UnitModule X) ≅
      LinearForms ((Scheme.Modules.pullback h).obj M) (UnitModule X') :=
  NatIso.ofComponents
    (fun T =>
      { hom := pullbackLinearFormsHom h M T
        inv := ↾fun y =>
          (Scheme.Modules.pullbackComp T.unop.hom h).inv.app M ≫ y ≫
            (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
            (Scheme.Modules.pullbackComp T.unop.hom h).hom.app (UnitModule X)
        hom_inv_id := by
          ext x
          let x' : (Scheme.Modules.pullback (T.unop.hom ≫ h)).obj M ⟶
              (Scheme.Modules.pullback (T.unop.hom ≫ h)).obj (UnitModule X) := x
          change (Scheme.Modules.pullbackComp T.unop.hom h).inv.app M ≫
              ((Scheme.Modules.pullbackComp T.unop.hom h).hom.app M ≫ x' ≫
                (Scheme.Modules.pullbackComp T.unop.hom h).inv.app (UnitModule X) ≫
                (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).hom) ≫
              (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
              (Scheme.Modules.pullbackComp T.unop.hom h).hom.app (UnitModule X) = x'
          have hmap : (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).hom ≫
              (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).inv = 𝟙 _ := by
            rw [← Functor.map_comp, Iso.hom_inv_id]; exact (PB T.unop).map_id _
          simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
          rw [← Category.assoc ((PB T.unop).map _), hmap, Category.id_comp,
            Iso.inv_hom_id_app, Category.comp_id]
        inv_hom_id := by
          ext y
          let y' : (PB T.unop).obj ((Scheme.Modules.pullback h).obj M) ⟶
              (PB T.unop).obj (UnitModule X') := y
          change (Scheme.Modules.pullbackComp T.unop.hom h).hom.app M ≫
              ((Scheme.Modules.pullbackComp T.unop.hom h).inv.app M ≫ y' ≫
                (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
                (Scheme.Modules.pullbackComp T.unop.hom h).hom.app (UnitModule X)) ≫
              (Scheme.Modules.pullbackComp T.unop.hom h).inv.app (UnitModule X) ≫
              (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).hom = y'
          have hmap : (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).inv ≫
              (PB T.unop).map (Scheme.Modules.pullbackObjUnitIso h).hom = 𝟙 _ := by
            rw [← Functor.map_comp, Iso.inv_hom_id]; exact (PB T.unop).map_id _
          simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
          rw [hmap, Category.comp_id] })
    (fun {_ _} u => pullbackLinearFormsHom_naturality h M u)

/-- Natural isomorphism identifying the functor of points of an `Over.pullback` with the
whiskered functor of points via `Over.mapPullbackAdj`. -/
def overPullbackYonedaIso {X' X : Scheme.{0}} (h : X' ⟶ X) (Y : Over X) :
    yoneda.obj ((Over.pullback h).obj Y) ≅ (Over.map h).op ⋙ yoneda.obj Y :=
  NatIso.ofComponents
    (fun T => (((Over.mapPullbackAdj h).homEquiv T.unop Y).symm).toIso)
    (fun {T₁ T₂} u => by
      ext b
      exact ((Over.mapPullbackAdj h).homEquiv_naturality_left_symm u.unop b).symm)

/-- Let `C` and `D` be categories, let `L : C ⥤ D` be a functor, and let `F` and `G` be
functors from `D` to types. If `η : F ⟶ G` is a monomorphism, then its left whiskering by
`L` is a monomorphism. -/
lemma mono_whiskerLeft_of_mono {C D : Type*} [Category* C] [Category* D]
    (L : C ⥤ D) {F G : D ⥤ Type w} (η : F ⟶ G) [Mono η] :
    Mono (Functor.whiskerLeft L η) := by
  have : ∀ X, Mono ((Functor.whiskerLeft L η).app X) := fun X =>
    (inferInstance : Mono (η.app (L.obj X)))
  exact NatTrans.mono_of_mono_app (Functor.whiskerLeft L η)

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
