module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_geometry.normal_cone_action_and_scaling
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Modules.LocallySplitShortExact
import StacksFrontier.AlgebraicGeometry.Groupoids.QuasicoherentFromBase
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.LocallyFreeSmooth
import StacksFrontier.CategoryTheory.Preadditive.BiproductsUniqueness
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Biproduct
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.PullbackHom

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack.SmoothAmbientConeGeometry

universe u

local notation "Total" F:arg =>
  Functor.obj (MorphismProperty.Over.forget _ _ _) (Functor.obj (totalSpaceScheme _) F)
local notation "DualTotal" W:arg => Total (FiniteLocallyFreeSheaf.dual W)
local notation "UnitModule" X:arg => 𝟙_ (Scheme.Modules X)
local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)

/-- Convert TauCeti's `Scheme.Modules.isFiniteLocallyFree` to StacksFrontier's
`Scheme.Modules.IsFiniteLocallyFree`. -/
theorem isFiniteLocallyFree_stacks_of_tauCeti {X : Scheme.{u}} {F : X.Modules}
    (hF : Scheme.Modules.isFiniteLocallyFree X F) :
    Stacks.AlgebraicGeometry.Scheme.Modules.IsFiniteLocallyFree F := by
  intro x
  obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover F).mp hF
  let i := 𝒰.idx x
  obtain ⟨I, hI, ⟨e⟩⟩ := h i
  let f := 𝒰.f i
  have hx : x ∈ f.opensRange := 𝒰.covers x
  let iso : (f.opensRange).toScheme ≅ 𝒰.X i := IsOpenImmersion.isoOfRangeEq f.opensRange.ι f (by simp)
  have hiso : iso.hom ≫ f = f.opensRange.ι := by
    dsimp [iso]
    simp
  let e1 : F.restrict f.opensRange.ι ≅ (Scheme.Modules.pullback f.opensRange.ι).obj F :=
    (Scheme.Modules.restrictFunctorIsoPullback f.opensRange.ι).app F
  let e2 : (Scheme.Modules.pullback f.opensRange.ι).obj F ≅
      (Scheme.Modules.pullback iso.hom).obj ((Scheme.Modules.pullback f).obj F) :=
    (Scheme.Modules.pullbackCongr hiso.symm).app F ≪≫ (Scheme.Modules.pullbackComp iso.hom f).symm.app F
  let e3 : (Scheme.Modules.pullback iso.hom).obj ((Scheme.Modules.pullback f).obj F) ≅
      (Scheme.Modules.pullback iso.hom).obj (SheafOfModules.free I) :=
    (Scheme.Modules.pullback iso.hom).mapIso e
  let e4 : (Scheme.Modules.pullback iso.hom).obj (SheafOfModules.free I) ≅
      SheafOfModules.free.{u} I := by
    haveI : Finite I := hI
    exact (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj iso.hom
        (FiniteLocallyFreeSheaf.free (𝒰.X i) I))).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree _).ι.mapIso
        (FiniteLocallyFreeSheaf.pullbackFreeIso iso.hom I) ≪≫
      eqToIso (FiniteLocallyFreeSheaf.free_obj _ I)
  exact ⟨f.opensRange, hx, I, hI, ⟨e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩⟩

/-- The projection of the total space of any finite locally free sheaf is smooth and surjective. -/
private theorem totalSpaceScheme_smooth_and_surjective {X : Scheme.{u}}
    (E : FiniteLocallyFreeSheaf X) :
    Smooth ((totalSpaceScheme X).obj E).hom ∧
    Surjective ((totalSpaceScheme X).obj E).hom := by
  constructor
  · obtain ⟨𝒰, h⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover E.obj).mp E.property
    have : IsZariskiLocalAtTarget (@Smooth.{u}) := Stacks.isZariskiLocalAtTarget_smooth
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth.{u}) 𝒰]
    intro i
    obtain ⟨I, hI, ⟨e⟩⟩ := h i
    have : Finite I := hI
    let f := 𝒰.f i
    let e' : (FiniteLocallyFreeSheaf.pullback f).obj E ≅ FiniteLocallyFreeSheaf.free (𝒰.X i) I :=
      ObjectProperty.isoMk _
        (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f E) ≪≫ e ≪≫
          eqToIso (FiniteLocallyFreeSheaf.free_obj (𝒰.X i) I).symm)
    let iso : (baseChangeAffineSchemeOver f).obj ((totalSpaceScheme X).obj E) ≅
        affineSpaceOver (𝒰.X i) I :=
      ((totalSpaceSchemeBaseChangeIso f).app E).symm ≪≫
        (totalSpaceScheme (𝒰.X i)).mapIso e' ≪≫
        totalSpaceFreeIso (𝒰.X i) I
    have hAffSmooth : Smooth (affineSpaceOver (𝒰.X i) I).hom := by
      have hdim : SmoothOfRelativeDimension (Nat.card I) (affineSpaceOver (𝒰.X i) I).hom :=
        AffineSpace.smoothOfRelativeDimension_of_card_eq (𝒰.X i) rfl
      exact hdim.smooth
    have hw : iso.hom.left ≫ (affineSpaceOver (𝒰.X i) I).hom =
        ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme X).obj E)).hom :=
      Over.w ((MorphismProperty.Over.forget _ _ (𝒰.X i)).map iso.hom)
    have hiso : IsIso iso.hom.left :=
      ((MorphismProperty.Over.forget _ _ (𝒰.X i) ⋙ Over.forget (𝒰.X i)).mapIso iso).isIso_hom
    change Smooth ((baseChangeAffineSchemeOver f).obj ((totalSpaceScheme X).obj E)).hom
    rw [← hw]
    exact inferInstance
  · let z : Over.mk (𝟙 X) ⟶ Total E := (totalSpaceHomEquiv E (Over.mk (𝟙 X))).symm 0
    let f : X ⟶ ((totalSpaceScheme X).obj E).left := z.left
    let p : ((totalSpaceScheme X).obj E).left ⟶ X := ((totalSpaceScheme X).obj E).hom
    have hz : f ≫ p = 𝟙 X := Over.w z
    refine ⟨fun x => ⟨f x, ?_⟩⟩
    change p (f x) = x
    rw [← Scheme.Hom.comp_apply, hz]
    rfl

/-- Pullback naturality of `totalSpaceDualHomEquiv` composed with `(pullbackObjUnitIso _).inv`. -/
private theorem totalSpaceDualHomEquiv_comp_inv {X : Scheme.{u}} (W : FiniteLocallyFreeSheaf X)
    {T' T : Over X} (g : T' ⟶ T) (t : T ⟶ DualTotal W) :
    totalSpaceDualHomEquiv W T' (g ≫ t) ≫ (Scheme.Modules.pullbackObjUnitIso T'.hom).inv =
      ((Scheme.Modules.pullbackComp g.left T.hom ≪≫ Scheme.Modules.pullbackCongr g.w).inv.app W.obj) ≫
        (Scheme.Modules.pullback g.left).map
          (totalSpaceDualHomEquiv W T t ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv) ≫
        ((Scheme.Modules.pullbackComp g.left T.hom ≪≫ Scheme.Modules.pullbackCongr g.w).hom.app
          (UnitModule X)) := by
  have h1 := totalSpaceDualHomEquiv_apply W T' (g ≫ t)
  have h2 := totalSpaceDualHomEquiv_apply W T t
  rw [h1, h2, Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcomp := totalSpaceIhomHomEquiv_comp W (𝟙_ (FiniteLocallyFreeSheaf X)) T.hom g.left g.w t
  exact hcomp

set_option backward.isDefEq.respectTransparency false in
private lemma dualTotalPullbackIso_nat_aux {U U' : Scheme.{u}} (h : U' ⟶ U)
    (W : FiniteLocallyFreeSheaf U) {T₁ : Over U'} {X₂ : Scheme.{u}} (gl : X₂ ⟶ T₁.left)
    (w : T₁ ⟶ DualTotal ((FiniteLocallyFreeSheaf.pullback h).obj W)) :
    let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
    let adj := Over.mapPullbackAdj h
    let fwd (T : Over U') (w : T ⟶ DualTotal Wh) : T ⟶ (Over.pullback h).obj (DualTotal W) :=
      let T0 := (Over.map h).obj T
      let ψ : (PB T0).obj W.obj ⟶ UnitModule T.left :=
        (Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
          (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
          totalSpaceDualHomEquiv Wh T w
      adj.homEquiv T (DualTotal W) ((totalSpaceDualHomEquiv W T0).symm ψ)
    let T₂ : Over U' := Over.mk (gl ≫ T₁.hom)
    let g : T₂ ⟶ T₁ := Over.homMk gl rfl
    g ≫ fwd T₁ w = fwd T₂ (g ≫ w) := by
  intro Wh adj fwd T₂ g
  dsimp only [fwd]
  apply (adj.homEquiv T₂ (DualTotal W)).symm.injective
  rw [adj.homEquiv_naturality_left_symm, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  apply (totalSpaceDualHomEquiv W ((Over.map h).obj T₂)).injective
  apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T₂).hom).inv).mp
  rw [Equiv.apply_symm_apply]
  rw [totalSpaceDualHomEquiv_comp_inv W ((Over.map h).map g)]
  rw [Equiv.apply_symm_apply]
  have hwh := totalSpaceDualHomEquiv_comp_inv Wh g w
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_refl] at hwh
  have hT₂hom : T₂.hom = gl ≫ T₁.hom := rfl
  have hwh' : totalSpaceDualHomEquiv Wh T₂ (g ≫ w) ≫
        (Scheme.Modules.pullbackObjUnitIso (gl ≫ T₁.hom)).inv =
      (Scheme.Modules.pullbackComp (Over.Hom.left g) T₁.hom).inv.app Wh.obj ≫
        (Scheme.Modules.pullback (Over.Hom.left g)).map
          (totalSpaceDualHomEquiv Wh T₁ w ≫ (Scheme.Modules.pullbackObjUnitIso T₁.hom).inv) ≫
        (Scheme.Modules.pullbackComp (Over.Hom.left g) T₁.hom).hom.app (UnitModule U') :=
    hwh
  change (Scheme.Modules.pullbackComp gl (T₁.hom ≫ h) ≪≫
        Scheme.Modules.pullbackCongr (Category.assoc gl T₁.hom h).symm).inv.app W.obj ≫
      (Scheme.Modules.pullback gl).map
        (((Scheme.Modules.pullbackComp T₁.hom h).inv.app W.obj ≫
            (PB T₁).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
            totalSpaceDualHomEquiv Wh T₁ w) ≫
          (Scheme.Modules.pullbackObjUnitIso (T₁.hom ≫ h)).inv) ≫
      (Scheme.Modules.pullbackComp gl (T₁.hom ≫ h) ≪≫
        Scheme.Modules.pullbackCongr (Category.assoc gl T₁.hom h).symm).hom.app (UnitModule U) =
    ((Scheme.Modules.pullbackComp (gl ≫ T₁.hom) h).inv.app W.obj ≫
        (Scheme.Modules.pullback (gl ≫ T₁.hom)).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
        totalSpaceDualHomEquiv Wh T₂ (g ≫ w)) ≫
      (Scheme.Modules.pullbackObjUnitIso ((gl ≫ T₁.hom) ≫ h)).inv
  rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp T₁.hom h,
    ← Scheme.Modules.pullbackObjUnitIso_inv_comp (gl ≫ T₁.hom) h]
  simp only [Category.assoc]
  rw [← Category.assoc (totalSpaceDualHomEquiv Wh T₂ (g ≫ w)), hwh']
  have hnat_u : (Scheme.Modules.pullback gl).map ((PB T₁).map (Scheme.Modules.pullbackObjUnitIso h).inv) ≫
      (Scheme.Modules.pullbackComp gl T₁.hom).hom.app ((Scheme.Modules.pullback h).obj (UnitModule U)) =
      (Scheme.Modules.pullbackComp gl T₁.hom).hom.app (UnitModule U') ≫
        (Scheme.Modules.pullback (gl ≫ T₁.hom)).map (Scheme.Modules.pullbackObjUnitIso h).inv := by
    have hn := (Scheme.Modules.pullbackComp gl T₁.hom).hom.naturality
      (Scheme.Modules.pullbackObjUnitIso h).inv
    simpa using hn
  simp only [Functor.map_comp, Iso.trans_hom, Iso.trans_inv, NatTrans.comp_app, Category.assoc]
  have hhom : (Scheme.Modules.pullback gl).map
        ((Scheme.Modules.pullbackComp T₁.hom h).hom.app (UnitModule U)) ≫
      (Scheme.Modules.pullbackComp gl (T₁.hom ≫ h)).hom.app (UnitModule U) =
    (Scheme.Modules.pullbackComp gl T₁.hom).hom.app
        ((Scheme.Modules.pullback h).obj (UnitModule U)) ≫
      (Scheme.Modules.pullbackComp (gl ≫ T₁.hom) h).hom.app (UnitModule U) ≫
      (Scheme.Modules.pullbackCongr (Category.assoc gl T₁.hom h).symm).inv.app (UnitModule U) :=
    Stacks.Groupoids.map_pullbackComp_hom_app_comp gl T₁.hom h (UnitModule U)
  rw [← Category.assoc ((Scheme.Modules.pullback gl).map ((Scheme.Modules.pullbackComp T₁.hom h).hom.app (UnitModule U))), hhom]
  have h1 : (Scheme.Modules.pullbackComp gl (T₁.hom ≫ h)).inv.app W.obj ≫
      (Scheme.Modules.pullback gl).map ((Scheme.Modules.pullbackComp T₁.hom h).inv.app W.obj) =
    (Scheme.Modules.pullbackCongr (Category.assoc gl T₁.hom h).symm).hom.app W.obj ≫
      (Scheme.Modules.pullbackComp (gl ≫ T₁.hom) h).inv.app W.obj ≫
      (Scheme.Modules.pullbackComp gl T₁.hom).inv.app ((Scheme.Modules.pullback h).obj W.obj) :=
    AlgebraicGeometry.Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
      gl T₁.hom h W.obj
  rw [← Category.assoc ((Scheme.Modules.pullbackComp gl (T₁.hom ≫ h)).inv.app W.obj), h1]
  rw [Category.assoc ((Scheme.Modules.pullbackCongr (Category.assoc gl T₁.hom h).symm).hom.app W.obj),
    Iso.inv_hom_id_app_assoc,
    Category.assoc ((Scheme.Modules.pullbackComp (gl ≫ T₁.hom) h).inv.app W.obj),
    Category.assoc ((Scheme.Modules.pullbackComp gl T₁.hom).hom.app _),
    Category.assoc ((Scheme.Modules.pullbackComp (gl ≫ T₁.hom) h).hom.app _),
    Iso.inv_hom_id_app, Category.comp_id]
  have hnat_eq := (Scheme.Modules.pullbackComp gl T₁.hom).inv.naturality
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm)
  simp only [Functor.comp_map] at hnat_eq
  rw [← Category.assoc ((Scheme.Modules.pullbackComp gl T₁.hom).inv.app _), ← hnat_eq]
  rw [Category.assoc ((Scheme.Modules.pullback (gl ≫ T₁.hom)).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm))]
  exact congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
    (by rw [← Category.assoc, hnat_u]; exact Category.assoc _ _ _)))))

private lemma dualTotalPullbackIso_nat {U U' : Scheme.{u}} (h : U' ⟶ U)
    (W : FiniteLocallyFreeSheaf U) {T₁ T₂ : Over U'} (g : T₂ ⟶ T₁)
    (w : T₁ ⟶ DualTotal ((FiniteLocallyFreeSheaf.pullback h).obj W)) :
    let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
    let adj := Over.mapPullbackAdj h
    let fwd (T : Over U') (w : T ⟶ DualTotal Wh) : T ⟶ (Over.pullback h).obj (DualTotal W) :=
      let T0 := (Over.map h).obj T
      let ψ : (PB T0).obj W.obj ⟶ UnitModule T.left :=
        (Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
          (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
          totalSpaceDualHomEquiv Wh T w
      adj.homEquiv T (DualTotal W) ((totalSpaceDualHomEquiv W T0).symm ψ)
    g ≫ fwd T₁ w = fwd T₂ (g ≫ w) := by
  have h1 : ∀ (T₂l : Scheme.{u}) (T₂h : T₂l ⟶ U') (gl : T₂l ⟶ T₁.left)
      (gw : gl ≫ T₁.hom = T₂h),
      (Over.homMk gl gw : Over.mk T₂h ⟶ T₁) ≫
        (let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
         let adj := Over.mapPullbackAdj h
         let T0 := (Over.map h).obj T₁
         let ψ : (PB T0).obj W.obj ⟶ UnitModule T₁.left :=
           (Scheme.Modules.pullbackComp T₁.hom h).inv.app W.obj ≫
             (PB T₁).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
             totalSpaceDualHomEquiv Wh T₁ w
         adj.homEquiv T₁ (DualTotal W) ((totalSpaceDualHomEquiv W T0).symm ψ)) =
      (let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
       let adj := Over.mapPullbackAdj h
       let T0 := (Over.map h).obj (Over.mk T₂h)
       let ψ : (PB T0).obj W.obj ⟶ UnitModule T₂l :=
         (Scheme.Modules.pullbackComp T₂h h).inv.app W.obj ≫
           (Scheme.Modules.pullback T₂h).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
           totalSpaceDualHomEquiv Wh (Over.mk T₂h) ((Over.homMk gl gw : Over.mk T₂h ⟶ T₁) ≫ w)
       adj.homEquiv (Over.mk T₂h) (DualTotal W) ((totalSpaceDualHomEquiv W T0).symm ψ)) := by
    intro T₂l T₂h gl gw
    subst gw
    exact dualTotalPullbackIso_nat_aux h W gl w
  rcases T₂ with ⟨T₂l, ⟨⟨⟩⟩, T₂h⟩
  rcases g with ⟨gl, ⟨eqr⟩, gw⟩
  exact h1 T₂l T₂h gl (by simpa using gw)

/-- Natural isomorphism `yoneda.obj (DualTotal (h^* W)) ≅ yoneda.obj ((Over.pullback h).obj (DualTotal W))`
whose action on points corresponds to `transportMap`. -/
private def dualTotalPullbackIso {U U' : Scheme.{u}} (h : U' ⟶ U) (W : FiniteLocallyFreeSheaf U) :
    DualTotal ((FiniteLocallyFreeSheaf.pullback h).obj W) ≅
      (Over.pullback h).obj (DualTotal W) := by
  let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
  let E := (Over.pullback h).obj (DualTotal W)
  let adj := Over.mapPullbackAdj h
  let fwd (T : Over U') (w : T ⟶ DualTotal Wh) : T ⟶ E :=
    let T0 := (Over.map h).obj T
    let ψ : (PB T0).obj W.obj ⟶ UnitModule T.left :=
      (Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
        (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
        totalSpaceDualHomEquiv Wh T w
    adj.homEquiv T (DualTotal W) ((totalSpaceDualHomEquiv W T0).symm ψ)
  let bwd (T : Over U') (v : T ⟶ E) : T ⟶ DualTotal Wh :=
    let T0 := (Over.map h).obj T
    let φ : (PB T).obj Wh.obj ⟶ UnitModule T.left :=
      (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W)) ≫
        (Scheme.Modules.pullbackComp T.hom h).hom.app W.obj ≫
        totalSpaceDualHomEquiv W T0 ((adj.homEquiv T (DualTotal W)).symm v)
    (totalSpaceDualHomEquiv Wh T).symm φ
  have hfwd_bwd : ∀ T v, fwd T (bwd T v) = v := fun T v => by
    dsimp only [fwd, bwd]
    rw [Equiv.apply_symm_apply]
    have hcan : (Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
        (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
        (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W)) ≫
        (Scheme.Modules.pullbackComp T.hom h).hom.app W.obj ≫
        totalSpaceDualHomEquiv W ((Over.map h).obj T) ((adj.homEquiv T (DualTotal W)).symm v) =
        totalSpaceDualHomEquiv W ((Over.map h).obj T) ((adj.homEquiv T (DualTotal W)).symm v) := by
      rw [← Category.assoc ((PB T).map _), ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
        CategoryTheory.Functor.map_id, Category.id_comp, ← Category.assoc, Iso.inv_hom_id_app,
        Category.id_comp]
    rw [hcan, Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have hbwd_fwd : ∀ T w, bwd T (fwd T w) = w := fun T w => by
    dsimp only [fwd, bwd]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
    have hcan : (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W)) ≫
        (Scheme.Modules.pullbackComp T.hom h).hom.app W.obj ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
        (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
        totalSpaceDualHomEquiv Wh T w = totalSpaceDualHomEquiv Wh T w := by
      rw [← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).hom.app _),
        Iso.hom_inv_id_app, Category.id_comp, ← Category.assoc, ← Functor.map_comp,
        eqToHom_trans, eqToHom_refl, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [hcan, Equiv.symm_apply_apply]
  let natIso : yoneda.obj (DualTotal Wh) ≅ yoneda.obj E :=
    NatIso.ofComponents
      (fun T => Equiv.toIso ⟨fwd T.unop, bwd T.unop, hbwd_fwd T.unop, hfwd_bwd T.unop⟩)
      (fun {T₁ T₂} g => by
        ext w
        exact (dualTotalPullbackIso_nat h W g.unop w).symm)
  exact yoneda.preimageIso natIso

set_option backward.isDefEq.respectTransparency false in
/-- Evaluating `dualTotalPullbackIso` on points recovers `transportMap`. -/
private theorem dualTotalPullbackIso_tangent {U U' : Scheme.{u}} (h : U' ⟶ U)
    (W : FiniteLocallyFreeSheaf U) (T : Over U')
    (w : T ⟶ DualTotal ((FiniteLocallyFreeSheaf.pullback h).obj W)) :
    let T0 := (Over.map h).obj T
    let Wh := (FiniteLocallyFreeSheaf.pullback h).obj W
    transportMap h T W.obj
      (totalSpaceDualHomEquiv W T0
          (((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
            (w ≫ (dualTotalPullbackIso h W).hom)) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv) =
    (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
      totalSpaceDualHomEquiv Wh T w ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv := by
  intro T0 Wh
  have hpt : w ≫ (dualTotalPullbackIso h W).hom =
      (Over.mapPullbackAdj h).homEquiv T (DualTotal W)
        ((totalSpaceDualHomEquiv W T0).symm
          ((Scheme.Modules.pullbackComp T.hom h).inv.app W.obj ≫
            (PB T).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W).symm) ≫
            totalSpaceDualHomEquiv Wh T w)) := by
    change (yoneda.map (dualTotalPullbackIso h W).hom).app (op T) w = _
    dsimp only [dualTotalPullbackIso, Functor.preimageIso, Iso.symm]
    rw [yoneda.map_preimage]
    rfl
  rw [hpt, Equiv.symm_apply_apply, Equiv.apply_symm_apply, transportMap_eq]
  simp only [Category.assoc]
  rw [← Category.assoc ((Scheme.Modules.pullbackComp T.hom h).hom.app W.obj),
    Iso.hom_inv_id_app, Category.id_comp]
  congr 2
  change (Scheme.Modules.pullbackObjUnitIso (T.hom ≫ h)).inv ≫
      (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
      (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom =
    (Scheme.Modules.pullbackObjUnitIso T.hom).inv
  rw [← Scheme.Modules.pullbackObjUnitIso_inv_comp T.hom h]
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_map, Category.comp_id]

private lemma dualFunctor_map_zero {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X} :
    FiniteLocallyFreeSheaf.dualFunctor.map (0 : E ⟶ F).op = 0 := by
  haveI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive (R := X.sheaf)
  apply ObjectProperty.hom_ext
  change (MonoidalClosed.pre (0 : E.obj ⟶ F.obj)).app (𝟙_ X.Modules) = 0
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_zero,
    Limits.zero_comp, MonoidalPreadditive.zero_whiskerRight, Limits.zero_comp]

lemma dualFunctor_map_add {X : Scheme.{u}} {E F : FiniteLocallyFreeSheaf X}
    (f g : E ⟶ F) :
    FiniteLocallyFreeSheaf.dualFunctor.map (f + g).op =
      FiniteLocallyFreeSheaf.dualFunctor.map f.op + FiniteLocallyFreeSheaf.dualFunctor.map g.op := by
  haveI : MonoidalPreadditive X.Modules := TauCeti.SheafOfModules.monoidalPreadditive (R := X.sheaf)
  apply ObjectProperty.hom_ext
  change (MonoidalClosed.pre (f.hom + g.hom)).app (𝟙_ X.Modules) =
    (MonoidalClosed.pre f.hom).app (𝟙_ X.Modules) + (MonoidalClosed.pre g.hom).app (𝟙_ X.Modules)
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_eq, MonoidalPreadditive.whiskerLeft_add,
    Preadditive.add_comp, ← MonoidalClosed.uncurry_eq, ← MonoidalClosed.uncurry_eq,
    MonoidalClosed.uncurry_pre, MonoidalClosed.uncurry_pre,
    MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Given a short exact sequence `0 → Wh --dq--> W' --rq--> Wq → 0` of finite locally free
sheaves on `U'`, the dual total space map `DualTotal W' ⟶ DualTotal Wh` is smooth and surjective. -/
private theorem totalSpaceScheme_dualMap_smooth_and_surjective {U' : Scheme.{u}}
    (Wh W' Wq : FiniteLocallyFreeSheaf U')
    (dq : Wh ⟶ W') (rq : W' ⟶ Wq) (w : dq.hom ≫ rq.hom = 0)
    (hEx : (ShortComplex.mk dq.hom rq.hom w).ShortExact) :
    let uCore : DualTotal W' ⟶ DualTotal Wh :=
      (MorphismProperty.Over.forget _ _ U').map
        ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op))
    Smooth uCore.left ∧ Surjective uCore.left := by
  intro uCore
  -- Cover `U'` by opens `O` on which the short exact sequence splits.
  have hsplit : ∀ x : U', ∃ O : U'.Opens, x ∈ O ∧
      Nonempty (((ShortComplex.mk dq.hom rq.hom w).map (Scheme.Modules.pullback O.ι)).Splitting) := by
    intro x
    obtain ⟨O, hx, ⟨sp⟩⟩ := Stacks.AlgebraicGeometry.Scheme.Modules.exists_nonempty_splitting_restrict
      (ShortComplex.mk dq.hom rq.hom w) hEx (isFiniteLocallyFree_stacks_of_tauCeti Wq.2) x
    exact ⟨O, hx, ⟨sp.ofIso ((ShortComplex.mk dq.hom rq.hom w).mapNatIso
      (Scheme.Modules.restrictFunctorIsoPullback O.ι))⟩⟩
  let 𝒰 : U'.OpenCover := Scheme.Cover.mkOfCovers U'
    (fun x => (hsplit x).choose.toScheme)
    (fun x => (hsplit x).choose.ι)
    (fun x => ⟨x, ⟨x, (hsplit x).choose_spec.1⟩, rfl⟩)
    (fun x => inferInstance)
  let 𝒱 : (DualTotal Wh).left.OpenCover := 𝒰.pullback₁ ((totalSpaceScheme U').obj Wh.dual).hom
  -- Show both `Smooth` and `Surjective` locally on the open cover `𝒱` of `(DualTotal Wh).left`.
  have hlocal : ∀ x : U',
      Smooth (pullback.snd uCore.left (𝒱.f x)) ∧ Surjective (pullback.snd uCore.left (𝒱.f x)) := by
    intro x
    let O := (hsplit x).choose
    obtain ⟨sp⟩ := (hsplit x).choose_spec.2
    let pO := FiniteLocallyFreeSheaf.pullback O.ι
    let WhO := pO.obj Wh
    let W'O := pO.obj W'
    let WqO := pO.obj Wq
    let dqO : WhO ⟶ W'O := pO.map dq
    let rqO : W'O ⟶ WqO := pO.map rq
    -- Transport the splitting to `FiniteLocallyFreeSheaf O.toScheme`.
    let r_raw : (Scheme.Modules.pullback O.ι).obj W'.obj ⟶
        (Scheme.Modules.pullback O.ι).obj Wh.obj := sp.r
    let s_raw : (Scheme.Modules.pullback O.ι).obj Wq.obj ⟶
        (Scheme.Modules.pullback O.ι).obj W'.obj := sp.s
    let rO : W'O ⟶ WhO := ObjectProperty.homMk
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj O.ι W') ≫ r_raw ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj O.ι Wh).symm)
    let sO : WqO ⟶ W'O := ObjectProperty.homMk
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj O.ι Wq) ≫ s_raw ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj O.ι W').symm)
    have h_dq_r : dqO ≫ rO = 𝟙 WhO := by
      apply ObjectProperty.hom_ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        dqO, rO, pO, FiniteLocallyFreeSheaf.pullback_map_hom, ObjectProperty.homMk_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hfr : (Scheme.Modules.pullback O.ι).map dq.hom ≫ r_raw = 𝟙 _ := sp.f_r
      rw [reassoc_of% hfr, eqToHom_trans, eqToHom_refl]
    have h_s_rq : sO ≫ rqO = 𝟙 WqO := by
      apply ObjectProperty.hom_ext
      simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.id_hom,
        sO, rqO, pO, FiniteLocallyFreeSheaf.pullback_map_hom, ObjectProperty.homMk_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hsg : s_raw ≫ (Scheme.Modules.pullback O.ι).map rq.hom = 𝟙 _ := sp.s_g
      rw [reassoc_of% hsg, eqToHom_trans, eqToHom_refl]
    have h_dq_rq : dqO ≫ rqO = 0 := by
      apply ObjectProperty.hom_ext
      change (dqO ≫ rqO).hom = 0
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        dqO, rqO, pO, FiniteLocallyFreeSheaf.pullback_map_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        ← Functor.map_comp_assoc, w, Functor.map_zero, Limits.zero_comp, Limits.comp_zero]
    have h_s_r : sO ≫ rO = 0 := by
      apply ObjectProperty.hom_ext
      change (sO ≫ rO).hom = 0
      simp only [ObjectProperty.FullSubcategory.comp_hom,
        sO, rO, ObjectProperty.homMk_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have hsr : s_raw ≫ r_raw = 0 := sp.s_r
      rw [reassoc_of% hsr, Limits.zero_comp, Limits.comp_zero]
    have h_id : rO ≫ dqO + rqO ≫ sO = 𝟙 W'O := by
      apply ObjectProperty.hom_ext
      change (rO ≫ dqO).hom + (rqO ≫ sO).hom = 𝟙 W'O.obj
      simp only [ObjectProperty.FullSubcategory.comp_hom, rO, dqO, rqO, sO, pO,
        FiniteLocallyFreeSheaf.pullback_map_hom, ObjectProperty.homMk_hom,
        Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← Preadditive.comp_add, ← Category.assoc r_raw,
        ← Category.assoc ((Scheme.Modules.pullback O.ι).map rq.hom), ← Preadditive.add_comp]
      have hsp_id :
          r_raw ≫ (Scheme.Modules.pullback O.ι).map dq.hom +
          (Scheme.Modules.pullback O.ι).map rq.hom ≫ s_raw =
          𝟙 ((Scheme.Modules.pullback O.ι).obj W'.obj) := sp.id
      rw [hsp_id, Category.id_comp, eqToHom_trans, eqToHom_refl]
    -- Build the dual `BinaryBicone` in `FiniteLocallyFreeSheaf O.toScheme`.
    let b : BinaryBicone WhO.dual WqO.dual :=
      { pt := W'O.dual
        fst := FiniteLocallyFreeSheaf.dualFunctor.map dqO.op
        snd := FiniteLocallyFreeSheaf.dualFunctor.map sO.op
        inl := FiniteLocallyFreeSheaf.dualFunctor.map rO.op
        inr := FiniteLocallyFreeSheaf.dualFunctor.map rqO.op
        inl_fst := by
          change FiniteLocallyFreeSheaf.dualFunctor.map rO.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map dqO.op =
            𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj (op WhO))
          rw [← Functor.map_comp, ← op_comp, h_dq_r, op_id, CategoryTheory.Functor.map_id]
        inl_snd := by
          change FiniteLocallyFreeSheaf.dualFunctor.map rO.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map sO.op = 0
          rw [← Functor.map_comp, ← op_comp, h_s_r, dualFunctor_map_zero]
        inr_fst := by
          change FiniteLocallyFreeSheaf.dualFunctor.map rqO.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map dqO.op = 0
          rw [← Functor.map_comp, ← op_comp, h_dq_rq, dualFunctor_map_zero]
        inr_snd := by
          change FiniteLocallyFreeSheaf.dualFunctor.map rqO.op ≫
            FiniteLocallyFreeSheaf.dualFunctor.map sO.op =
            𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj (op WqO))
          rw [← Functor.map_comp, ← op_comp, h_s_rq, op_id, CategoryTheory.Functor.map_id] }
    have htotal : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
      change FiniteLocallyFreeSheaf.dualFunctor.map dqO.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map rO.op +
        FiniteLocallyFreeSheaf.dualFunctor.map sO.op ≫
          FiniteLocallyFreeSheaf.dualFunctor.map rqO.op =
        𝟙 (FiniteLocallyFreeSheaf.dualFunctor.obj (op W'O))
      rw [← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
        ← dualFunctor_map_add, h_id, op_id, CategoryTheory.Functor.map_id]
    obtain ⟨hb⟩ := (Stacks.CategoryTheory.Limits.BinaryBicone.nonempty_isBilimit_iff_total_and_unique b).1.mpr htotal
    have hpb_b := isPullback_totalSpaceScheme_map_fst_snd hb
    have hq_ss := totalSpaceScheme_smooth_and_surjective WqO.dual
    have hfst_smooth : Smooth ((totalSpaceScheme O.toScheme).map b.fst).left :=
      MorphismProperty.of_isPullback hpb_b.flip hq_ss.1
    have hfst_surj : Surjective ((totalSpaceScheme O.toScheme).map b.fst).left :=
      MorphismProperty.of_isPullback hpb_b.flip hq_ss.2
    -- Identify `pullback.snd uCore.left (𝒱.f x)` with `((totalSpaceScheme O.toScheme).map b.fst).left`
    -- via `totalSpaceSchemeBaseChangeIso O.ι` and `pullbackDualIso O.ι`.
    let bc := (totalSpaceSchemeBaseChangeIso O.ι)
    let eWh : (totalSpaceScheme O.toScheme).obj WhO.dual ≅
        (baseChangeAffineSchemeOver O.ι).obj ((totalSpaceScheme U').obj Wh.dual) :=
      (totalSpaceScheme O.toScheme).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso O.ι Wh).symm ≪≫
        bc.app Wh.dual
    let eW' : (totalSpaceScheme O.toScheme).obj W'O.dual ≅
        (baseChangeAffineSchemeOver O.ι).obj ((totalSpaceScheme U').obj W'.dual) :=
      (totalSpaceScheme O.toScheme).mapIso (FiniteLocallyFreeSheaf.pullbackDualIso O.ι W').symm ≪≫
        bc.app W'.dual
    have hsq_map : (totalSpaceScheme O.toScheme).map b.fst ≫ eWh.hom =
        eW'.hom ≫ (baseChangeAffineSchemeOver O.ι).map
          ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op)) := by
      have hnat_pb :
          (FiniteLocallyFreeSheaf.pullbackDualIso O.ι W').hom ≫
            FiniteLocallyFreeSheaf.dualFunctor.map dqO.op =
          (FiniteLocallyFreeSheaf.pullback O.ι).map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op) ≫
            (FiniteLocallyFreeSheaf.pullbackDualIso O.ι Wh).hom :=
        (FiniteLocallyFreeSheaf.pullbackDualIso_naturality O.ι dq).symm
      have hnat_inv :
          b.fst ≫ (FiniteLocallyFreeSheaf.pullbackDualIso O.ι Wh).inv =
          (FiniteLocallyFreeSheaf.pullbackDualIso O.ι W').inv ≫
            (FiniteLocallyFreeSheaf.pullback O.ι).map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact hnat_pb
      have hnat_bc := (totalSpaceSchemeBaseChangeIso O.ι).hom.naturality
        (FiniteLocallyFreeSheaf.dualFunctor.map dq.op)
      change (totalSpaceScheme O.toScheme).map b.fst ≫
          ((totalSpaceScheme O.toScheme).map (FiniteLocallyFreeSheaf.pullbackDualIso O.ι Wh).inv ≫
            (totalSpaceSchemeBaseChangeIso O.ι).hom.app Wh.dual) =
        ((totalSpaceScheme O.toScheme).map (FiniteLocallyFreeSheaf.pullbackDualIso O.ι W').inv ≫
            (totalSpaceSchemeBaseChangeIso O.ι).hom.app W'.dual) ≫
          (baseChangeAffineSchemeOver O.ι).map
            ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op))
      rw [← Category.assoc, ← Functor.map_comp, hnat_inv, Functor.map_comp, Category.assoc,
        Category.assoc]
      exact congrArg (_ ≫ ·) hnat_bc
    have hu_w : uCore.left ≫ ((totalSpaceScheme U').obj Wh.dual).hom =
        ((totalSpaceScheme U').obj W'.dual).hom := Over.w uCore
    -- Directly construct the isomorphism `eTop : (totalSpaceScheme O.toScheme).obj W'O.dual ≅ pullback uCore.left (𝒱.f x)`.
    let φ1 : ((totalSpaceScheme O.toScheme).obj W'O.dual).left ⟶ (DualTotal W').left :=
      eW'.hom.left ≫ pullback.fst ((totalSpaceScheme U').obj W'.dual).hom O.ι
    let φ2 : ((totalSpaceScheme O.toScheme).obj W'O.dual).left ⟶ 𝒱.X x :=
      ((totalSpaceScheme O.toScheme).map b.fst).left ≫ eWh.hom.left
    have hφ_cond : φ1 ≫ uCore.left = φ2 ≫ 𝒱.f x := by
      dsimp only [φ1, φ2, 𝒱]
      have hsqL := congrArg (fun k => k.left) hsq_map
      change ((totalSpaceScheme O.toScheme).map b.fst).left ≫ eWh.hom.left =
        eW'.hom.left ≫ ((baseChangeAffineSchemeOver O.ι).map
          ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op))).left at hsqL
      rw [hsqL, Category.assoc, Category.assoc]
      congr 1
      exact (pullback.lift_fst _ _ _).symm
    let toPb : ((totalSpaceScheme O.toScheme).obj W'O.dual).left ⟶ pullback uCore.left (𝒱.f x) :=
      pullback.lift φ1 φ2 hφ_cond
    have htoPb_iso : IsIso toPb := by
      have hback_w : pullback.fst uCore.left (𝒱.f x) ≫ ((totalSpaceScheme U').obj W'.dual).hom =
          (pullback.snd uCore.left (𝒱.f x) ≫ pullback.snd ((totalSpaceScheme U').obj Wh.dual).hom O.ι) ≫ O.ι := by
        rw [← hu_w, ← Category.assoc, pullback.condition, Category.assoc, Category.assoc]
        exact congrArg (_ ≫ ·) pullback.condition
      let back : pullback uCore.left (𝒱.f x) ⟶ ((totalSpaceScheme O.toScheme).obj W'O.dual).left :=
        pullback.lift (pullback.fst uCore.left (𝒱.f x))
          (pullback.snd uCore.left (𝒱.f x) ≫ pullback.snd ((totalSpaceScheme U').obj Wh.dual).hom O.ι)
          hback_w ≫ eW'.inv.left
      have heW' : IsIso eW'.hom.left :=
        ((MorphismProperty.Over.forget _ _ O.toScheme ⋙ Over.forget O.toScheme).mapIso eW').isIso_hom
      have heW'_hi : eW'.hom.left ≫ eW'.inv.left = 𝟙 _ :=
        congrArg (fun k => k.left) eW'.hom_inv_id
      have heW'_ih : eW'.inv.left ≫ eW'.hom.left = 𝟙 _ :=
        congrArg (fun k => k.left) eW'.inv_hom_id
      refine ⟨⟨back, ?_, ?_⟩⟩
      · dsimp only [toPb, back]
        rw [← Category.assoc]
        have hcomp : toPb ≫ pullback.lift (pullback.fst uCore.left (𝒱.f x))
            (pullback.snd uCore.left (𝒱.f x) ≫ pullback.snd ((totalSpaceScheme U').obj Wh.dual).hom O.ι)
            hback_w = eW'.hom.left := by
          apply pullback.hom_ext
          · simp [toPb, φ1]
          · simp only [Category.assoc, CategoryTheory.Limits.pullback.lift_snd,
              CategoryTheory.Limits.pullback.lift_snd_assoc, toPb, φ2]
            have hsqL := congrArg (fun k => k.left) hsq_map
            change ((totalSpaceScheme O.toScheme).map b.fst).left ≫ eWh.hom.left =
              eW'.hom.left ≫ ((baseChangeAffineSchemeOver O.ι).map
                ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op))).left at hsqL
            rw [← Category.assoc, hsqL, Category.assoc]
            congr 1
            exact pullback.lift_snd _ _ _
        rw [hcomp, heW'_hi]
      · apply pullback.hom_ext
        · dsimp only [back, toPb, φ1]
          rw [Category.assoc, pullback.lift_fst, Category.assoc, ← Category.assoc eW'.inv.left,
            heW'_ih, Category.id_comp, pullback.lift_fst, Category.id_comp]
        · dsimp only [back, toPb, φ2]
          have hsqL := congrArg (fun k => k.left) hsq_map
          change ((totalSpaceScheme O.toScheme).map b.fst).left ≫ eWh.hom.left =
            eW'.hom.left ≫ ((baseChangeAffineSchemeOver O.ι).map
              ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dq.op))).left at hsqL
          rw [Category.assoc, Category.assoc, pullback.lift_snd, hsqL, ← Category.assoc eW'.inv.left,
            heW'_ih, Category.id_comp]
          apply pullback.hom_ext
          · have hcond := pullback.condition (f := (Over.Hom.left uCore)) (g := (𝒱.f x))
            simp only [Category.assoc, Category.id_comp]
            change pullback.lift _ _ _ ≫
              (pullback.lift _ _ _ ≫ pullback.fst ((totalSpaceScheme U').obj Wh.dual).hom O.ι) = _
            rw [pullback.lift_fst, ← Category.assoc]
            exact (congrArg (· ≫ ((totalSpaceScheme U').map
              (FiniteLocallyFreeSheaf.dualFunctor.map dq.op)).left)
              (pullback.lift_fst (pullback.fst (Over.Hom.left uCore) (𝒱.f x))
                (pullback.snd (Over.Hom.left uCore) (𝒱.f x) ≫
                  pullback.snd ((totalSpaceScheme U').obj Wh.dual).hom O.ι) hback_w)).trans hcond
          · simp only [Category.assoc, Category.id_comp]
            change pullback.lift _ _ _ ≫ (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
            rw [pullback.lift_snd]
            change pullback.lift _ _ _ ≫ pullback.snd ((totalSpaceScheme U').obj W'.dual).hom O.ι = _
            exact pullback.lift_snd _ _ _
    have hcomm : toPb ≫ pullback.snd uCore.left (𝒱.f x) =
        ((totalSpaceScheme O.toScheme).map b.fst).left ≫ eWh.hom.left :=
      pullback.lift_snd _ _ _
    haveI : IsIso toPb := htoPb_iso
    haveI : IsIso eWh.hom.left :=
      ((MorphismProperty.Over.forget _ _ O.toScheme ⋙ Over.forget O.toScheme).mapIso eWh).isIso_hom
    haveI : Smooth ((totalSpaceScheme O.toScheme).map b.fst).left := hfst_smooth
    haveI : Surjective ((totalSpaceScheme O.toScheme).map b.fst).left := hfst_surj
    have hsm : Smooth (toPb ≫ pullback.snd uCore.left (𝒱.f x)) := by
      rw [hcomm]
      have : Smooth eWh.hom.left := inferInstance
      exact MorphismProperty.comp_mem (@Smooth.{u}) _ _ hfst_smooth this
    have hsu : Surjective (toPb ≫ pullback.snd uCore.left (𝒱.f x)) := by
      rw [hcomm]
      have : Surjective eWh.hom.left := inferInstance
      exact MorphismProperty.comp_mem (@Surjective.{u}) _ _ hfst_surj this
    haveI : Smooth (toPb ≫ pullback.snd uCore.left (𝒱.f x)) := hsm
    haveI : Surjective (toPb ≫ pullback.snd uCore.left (𝒱.f x)) := hsu
    have hfac : pullback.snd uCore.left (𝒱.f x) =
        inv toPb ≫ (toPb ≫ pullback.snd uCore.left (𝒱.f x)) := by simp
    rw [hfac]
    exact ⟨inferInstance, inferInstance⟩
  constructor
  · have : IsZariskiLocalAtTarget (@Smooth.{u}) := Stacks.isZariskiLocalAtTarget_smooth
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Smooth.{u}) 𝒱]
    exact fun x => (hlocal x).1
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Surjective.{u}) 𝒱]
    exact fun x => (hlocal x).2

/-- Given a short exact sequence `0 → h^* W --dq--> W' --rq--> Wq → 0` of finite locally
free sheaves on `U'`, construct the dual vector-group maps `κ : K ⟶ E'`, `u : E' ⟶ E`,
and the zero section `zeroE : U' ⟶ E` satisfying the dual tangent equations, smoothness
and surjectivity of `u`, vanishing of `zeroE`, and the pullback `K ≅ u⁻¹(zeroE)`. -/
@[blueprint "vector_bundle_dual_exact"]
theorem vectorBundleDualExact {U U' : Scheme.{u}} (h : U' ⟶ U)
    (W : FiniteLocallyFreeSheaf U) (W' Wq : FiniteLocallyFreeSheaf U')
    (dq : (Scheme.Modules.pullback h).obj W.obj ⟶ W'.obj)
    (rq : W'.obj ⟶ Wq.obj)
    (w : dq ≫ rq = 0)
    (hEx : (ShortComplex.mk dq rq w).ShortExact) :
    let K := DualTotal Wq
    let E' := DualTotal W'
    let E := (Over.pullback h).obj (DualTotal W)
    let one : Over U' := Over.mk (𝟙 U')
    let pointToBase := fun (T : Over U') => (Over.mkIdTerminal (X := U')).from T
    let pointE := fun (T : Over U') => ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm
    let transport := fun (T : Over U') (M : U.Modules)
        (x : (PB ((Over.map h).obj T)).obj M ⟶
          (PB ((Over.map h).obj T)).obj (UnitModule U)) =>
      (Scheme.Modules.pullbackComp T.hom h).hom.app M ≫ x ≫
        (Scheme.Modules.pullbackComp T.hom h).inv.app (UnitModule U) ≫
        (PB T).map (Scheme.Modules.pullbackObjUnitIso h).hom
    let tangent := fun (T : Over U') (v : T ⟶ E) =>
      let T0 := (Over.map h).obj T
      transport T W.obj (totalSpaceDualHomEquiv W T0 (pointE T v) ≫
        (Scheme.Modules.pullbackObjUnitIso T0.hom).inv)
    let tangent' := fun (T : Over U') (v : T ⟶ E') =>
      totalSpaceDualHomEquiv W' T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    let relativeTangent := fun (T : Over U') (v : T ⟶ K) =>
      totalSpaceDualHomEquiv Wq T v ≫ (Scheme.Modules.pullbackObjUnitIso T.hom).inv
    ∃ (κ : K ⟶ E') (u : E' ⟶ E) (zeroE : one ⟶ E),
      (∀ (T : Over U') (v : T ⟶ E') (k : T ⟶ K),
        tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v ∧
        tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k) ∧
      Smooth u.left ∧ Surjective u.left ∧
      totalSpaceDualHomEquiv W ((Over.map h).obj one) (pointE one zeroE) = 0 ∧
      IsPullback κ (pointToBase K) u zeroE := by
  intro K E' E one pointToBase pointE transport tangent tangent' relativeTangent
  let Wh : FiniteLocallyFreeSheaf U' := (FiniteLocallyFreeSheaf.pullback h).obj W
  let dqFlf : Wh ⟶ W' := ObjectProperty.homMk
    (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj h W) ≫ dq)
  let rqFlf : W' ⟶ Wq := ObjectProperty.homMk rq
  have hwFlf : dqFlf.hom ≫ rqFlf.hom = 0 := by
    change (eqToHom _ ≫ dq) ≫ rq = 0
    rw [Category.assoc, w, Limits.comp_zero]
  have hExFlf : (ShortComplex.mk dqFlf.hom rqFlf.hom hwFlf).ShortExact := by
    let eSC : ShortComplex.mk dqFlf.hom rqFlf.hom hwFlf ≅ ShortComplex.mk dq rq w :=
      ShortComplex.isoMk (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj h W))
        (Iso.refl _) (Iso.refl _) (by simp [dqFlf]) (by simp [rqFlf])
    exact ShortComplex.shortExact_of_iso eSC.symm hEx
  let κ : K ⟶ E' := (MorphismProperty.Over.forget _ _ U').map
    ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map rqFlf.op))
  let uCore : E' ⟶ DualTotal Wh := (MorphismProperty.Over.forget _ _ U').map
    ((totalSpaceScheme U').map (FiniteLocallyFreeSheaf.dualFunctor.map dqFlf.op))
  let eE : DualTotal Wh ≅ E := dualTotalPullbackIso h W
  let u : E' ⟶ E := uCore ≫ eE.hom
  let zeroE : one ⟶ E := (Over.mapPullbackAdj h).homEquiv one (DualTotal W)
    ((totalSpaceDualHomEquiv W ((Over.map h).obj one)).symm 0)
  have hAL6_1 : ∀ (T : Over U') (v : T ⟶ E'),
      tangent T (v ≫ u) = (PB T).map dq ≫ tangent' T v := by
    intro T v
    dsimp only [tangent, tangent', transport, u]
    rw [← transportMap_eq, ← Category.assoc v uCore eE.hom]
    rw [dualTotalPullbackIso_tangent h W T (v ≫ uCore)]
    rw [totalSpaceDualHomEquiv_comp_map dqFlf T v]
    dsimp only [dqFlf, ObjectProperty.homMk_hom]
    rw [← Category.assoc, ← Functor.map_comp_assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp, Category.assoc]
  have hAL6_2 : ∀ (T : Over U') (k : T ⟶ K),
      tangent' T (k ≫ κ) = (PB T).map rq ≫ relativeTangent T k := by
    intro T k
    dsimp only [tangent', relativeTangent, κ]
    rw [totalSpaceDualHomEquiv_comp_map rqFlf T k, Category.assoc]
    rfl
  have hAL8 : Smooth u.left ∧ Surjective u.left := by
    have hcore := totalSpaceScheme_dualMap_smooth_and_surjective Wh W' Wq dqFlf rqFlf hwFlf hExFlf
    have : Smooth uCore.left := hcore.1
    have : Surjective uCore.left := hcore.2
    have : IsIso eE.hom.left := (Over.forget U' |>.mapIso eE).isIso_hom
    change Smooth (uCore.left ≫ eE.hom.left) ∧ Surjective (uCore.left ≫ eE.hom.left)
    exact ⟨inferInstance, inferInstance⟩
  have hAL9 : totalSpaceDualHomEquiv W ((Over.map h).obj one) (pointE one zeroE) = 0 := by
    dsimp only [pointE, zeroE]
    rw [Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  have htangent_inj : ∀ (T : Over U'), Function.Injective (tangent T) := by
    intro T v₁ v₂ hv
    have hv' : transportMap h T W.obj (totalSpaceDualHomEquiv W ((Over.map h).obj T) (pointE T v₁) ≫
          (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv) =
        transportMap h T W.obj (totalSpaceDualHomEquiv W ((Over.map h).obj T) (pointE T v₂) ≫
          (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv) := by
      simpa only [transportMap_eq] using hv
    have h1 := transportMap_injective h T W.obj hv'
    have h2 := (cancel_mono (Scheme.Modules.pullbackObjUnitIso ((Over.map h).obj T).hom).inv).mp h1
    have h3 := (totalSpaceDualHomEquiv W ((Over.map h).obj T)).injective h2
    exact ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm.injective h3
  have htangent'_inj : ∀ (T : Over U'), Function.Injective (tangent' T) := by
    intro T v₁ v₂ hv
    have h1 := (cancel_mono (Scheme.Modules.pullbackObjUnitIso T.hom).inv).mp hv
    exact (totalSpaceDualHomEquiv W' T).injective h1
  have htangent_zero : ∀ (T : Over U'), tangent T (pointToBase T ≫ zeroE) = 0 := by
    intro T
    dsimp only [tangent, transport, pointE]
    rw [← transportMap_eq]
    have hcomp : ((Over.mapPullbackAdj h).homEquiv T (DualTotal W)).symm (pointToBase T ≫ zeroE) =
        (Over.map h).map (pointToBase T) ≫
          ((Over.mapPullbackAdj h).homEquiv one (DualTotal W)).symm zeroE :=
      (Over.mapPullbackAdj h).homEquiv_naturality_left_symm _ _
    rw [hcomp, totalSpaceDualHomEquiv_comp_inv W ((Over.map h).map (pointToBase T)), hAL9,
      Limits.zero_comp, Functor.map_zero, Limits.zero_comp, Limits.comp_zero, transportMap_zero]
  have hAL10 : IsPullback κ (pointToBase K) u zeroE := by
    have hcomm : κ ≫ u = pointToBase K ≫ zeroE := by
      apply htangent_inj K
      rw [hAL6_1 K κ, htangent_zero K]
      have hκ := hAL6_2 K (𝟙 K)
      rw [Category.id_comp] at hκ
      rw [hκ, ← Category.assoc, ← Functor.map_comp, w, Functor.map_zero, Limits.zero_comp]
    refine ⟨⟨hcomm⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => ?_) (fun s => ?_) (fun s => ?_)
      (fun s m hm1 _ => ?_)⟩⟩
    · -- Given `s.fst : s.pt ⟶ E'` with `s.fst ≫ u = s.snd ≫ zeroE`, construct `s.pt ⟶ K`.
      have hzero : (PB s.pt).map dq ≫ tangent' s.pt s.fst = 0 := by
        rw [← hAL6_1 s.pt s.fst, s.condition]
        have hsnd : s.snd = pointToBase s.pt := (Over.mkIdTerminal (X := U')).hom_ext _ _
        rw [hsnd, htangent_zero s.pt]
      let hCok : IsColimit (CokernelCofork.ofπ ((PB s.pt).map rq)
          (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
        isColimitCoforkMapOfIsColimit' (PB s.pt) w hEx.gIsCokernel
      let ψ : (PB s.pt).obj Wq.obj ⟶ (PB s.pt).obj (UnitModule U') :=
        hCok.desc (CokernelCofork.ofπ (tangent' s.pt s.fst) hzero)
      exact (totalSpaceDualHomEquiv Wq s.pt).symm
        (ψ ≫ (Scheme.Modules.pullbackObjUnitIso s.pt.hom).hom)
    · apply htangent'_inj s.pt
      rw [hAL6_2 s.pt]
      dsimp only [relativeTangent]
      rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact (isColimitCoforkMapOfIsColimit' (PB s.pt) w hEx.gIsCokernel).fac
        (CokernelCofork.ofπ (tangent' s.pt s.fst) _) WalkingParallelPair.one
    · exact (Over.mkIdTerminal (X := U')).hom_ext _ _
    · apply (totalSpaceDualHomEquiv Wq s.pt).injective
      apply (cancel_mono (Scheme.Modules.pullbackObjUnitIso s.pt.hom).inv).mp
      let hCok : IsColimit (CokernelCofork.ofπ ((PB s.pt).map rq)
          (by rw [← Functor.map_comp, w, Functor.map_zero])) :=
        isColimitCoforkMapOfIsColimit' (PB s.pt) w hEx.gIsCokernel
      have hEpi : Epi ((PB s.pt).map rq) := ⟨fun f g hfg => by
        refine hCok.hom_ext fun j => ?_
        cases j with
        | zero =>
          change ((PB s.pt).map dq ≫ (PB s.pt).map rq) ≫ f =
            ((PB s.pt).map dq ≫ (PB s.pt).map rq) ≫ g
          rw [Category.assoc, Category.assoc, hfg]
        | one => exact hfg⟩
      apply (cancel_epi ((PB s.pt).map rq)).mp
      rw [← hAL6_2 s.pt m, hm1]
      dsimp only
      rw [Equiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id, Category.comp_id]
      exact (hCok.fac (CokernelCofork.ofπ (tangent' s.pt s.fst) _) WalkingParallelPair.one).symm
  exact ⟨κ, u, zeroE, fun T v k => ⟨hAL6_1 T v, hAL6_2 T k⟩, hAL8.1, hAL8.2, hAL9, hAL10⟩

end HodgeAtoms.Stack.SmoothAmbientConeGeometry
