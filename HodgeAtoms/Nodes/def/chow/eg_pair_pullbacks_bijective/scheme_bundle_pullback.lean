module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleProj
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets_public.ClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products.lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.bundle_geometry_total_space_exists
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.closed_substack_of_scheme
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.«def».section_elements_precomp.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import StacksFrontier.AlgebraicGeometry.Spaces.Groupoids.QuotientStackSquares.FunctorialityComparisonFullness
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage
import StacksFrontier.CategoryTheory.FiberedCategory.GrothendieckArrowCancellation
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints

public noncomputable section

open CategoryTheory Opposite Limits AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

private lemma schemeBundlePullback_transB_id
    {B : Scheme.{u}} (ℱ : FiniteLocallyFreeSheaf B)
    (y : (schemeStack B).toSchPseudofunctor.CoGrothendieck) :
    let ptB : ∀ {T : Scheme.{u}}, (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ B) :=
      fun x => x.down.as
    let objB : (z : (schemeStack B).toSchPseudofunctor.CoGrothendieck) → FiniteLocallyFreeSheaf z.base :=
      fun z => (FiniteLocallyFreeSheaf.pullback (ptB z.fiber)).obj ℱ
    ((FiniteLocallyFreeSheaf.pullbackComp (𝟙 y : y ⟶ y).base (ptB y.fiber)).app ℱ ≪≫
        eqToIso (congrArg (fun g => (FiniteLocallyFreeSheaf.pullback g).obj ℱ)
          (Discrete.eq_of_hom (𝟙 y : y ⟶ y).fiber).symm)) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (objB y) := by
  intro ptB objB
  apply Iso.ext
  apply ObjectProperty.hom_ext
  dsimp only [objB, Iso.trans_hom, ObjectProperty.FullSubcategory.comp_hom,
    Iso.app_hom, eqToIso.hom]
  rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackId_app_hom_hom]
  have hEqHom : ∀ {U : Scheme.{u}} {p q : U ⟶ B} (h : p = q),
      (eqToHom (congrArg (fun g => (FiniteLocallyFreeSheaf.pullback g).obj ℱ) h)).hom =
        eqToHom (congrArg (fun g => ((FiniteLocallyFreeSheaf.pullback g).obj ℱ).obj) h) := by
    intro U p q h; cases h; rfl
  refine (congrArg (_ ≫ ·)
    (hEqHom (Discrete.eq_of_hom (Pseudofunctor.CoGrothendieck.Hom.fiber (𝟙 y))).symm)).trans ?_
  have hru := Scheme.Modules.pseudofunctor_right_unitality_app (ptB y.fiber) ℱ.obj
  have h1 := congrArg ((Scheme.Modules.pullbackComp (𝟙 y.base) (ptB y.fiber)).hom.app ℱ.obj ≫ ·) hru
  rw [Iso.hom_inv_id_app_assoc] at h1
  have h2 : (Scheme.Modules.pullbackComp (𝟙 y.base) (ptB y.fiber)).hom.app ℱ.obj ≫
      eqToHom (by simp : (Scheme.Modules.pullback (𝟙 y.base ≫ ptB y.fiber)).obj ℱ.obj =
        (Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) =
      (Scheme.Modules.pullbackId y.base).hom.app ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) :=
    h1.symm
  have h3 : (Scheme.Modules.pullback (𝟙 y.base)).map
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ)) ≫
      (Scheme.Modules.pullbackId y.base).hom.app ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) =
      (Scheme.Modules.pullbackId y.base).hom.app ((FiniteLocallyFreeSheaf.pullback (ptB y.fiber)).obj ℱ).obj ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ) :=
    (Scheme.Modules.pullbackId y.base).hom.naturality _
  have htail : (Scheme.Modules.pullbackComp (𝟙 y.base) (ptB y.fiber)).hom.app ℱ.obj ≫
      eqToHom (by
        change (Scheme.Modules.pullback (𝟙 y.base ≫ ptB y.fiber)).obj ℱ.obj =
          ((FiniteLocallyFreeSheaf.pullback (ptB y.fiber)).obj ℱ).obj
        rw [Category.id_comp, FiniteLocallyFreeSheaf.pullback_obj_obj]) =
      (Scheme.Modules.pullbackId y.base).hom.app ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ).symm := by
    rw [← eqToHom_trans
        (p := (by rw [Category.id_comp] : (Scheme.Modules.pullback (𝟙 y.base ≫ ptB y.fiber)).obj ℱ.obj =
          (Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj))
        (q := (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ).symm),
      ← Category.assoc]
    exact congrArg (· ≫ _) h2
  have htail' : (Scheme.Modules.pullbackComp (Pseudofunctor.CoGrothendieck.Hom.base (𝟙 y)) (ptB y.fiber)).hom.app ℱ.obj ≫
      eqToHom (by
        change (Scheme.Modules.pullback (𝟙 y.base ≫ ptB y.fiber)).obj ℱ.obj =
          ((FiniteLocallyFreeSheaf.pullback (ptB y.fiber)).obj ℱ).obj
        rw [Category.id_comp, FiniteLocallyFreeSheaf.pullback_obj_obj]) =
      (Scheme.Modules.pullbackId y.base).hom.app ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) ≫
        eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ).symm := htail
  have hlead : eqToHom (by
        change ((FiniteLocallyFreeSheaf.pullback (𝟙 y.base)).obj (objB y)).obj =
          (Scheme.Modules.pullback (𝟙 y.base)).obj ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj)
        rw [FiniteLocallyFreeSheaf.pullback_obj_obj, FiniteLocallyFreeSheaf.pullback_obj_obj]) =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y.base) (objB y)) ≫
        (Scheme.Modules.pullback (𝟙 y.base)).map
          (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ)) := by
    rw [eqToHom_map, eqToHom_trans]
  have halg_id : ∀ {C : Type _} [Category C] {A B D E F G H : C}
      (e₁ : A ⟶ B) (pComp : B ⟶ D) (e₂ : D ⟶ E) (e₃ : E ⟶ F)
      (e₄ : A ⟶ G) (m : G ⟶ B) (pId_pull : B ⟶ H) (e_inv : H ⟶ F) (pId : G ⟶ F) (e_obj : F ⟶ H),
      e₁ = e₄ ≫ m → pComp ≫ e₂ ≫ e₃ = pId_pull ≫ e_inv → m ≫ pId_pull = pId ≫ e_obj → e_obj ≫ e_inv = 𝟙 F →
      (e₁ ≫ pComp ≫ e₂) ≫ e₃ = e₄ ≫ pId := by
    intro C _ A B D E F G H e₁ pComp e₂ e₃ e₄ m pId_pull e_inv pId e_obj hL hT hN hI
    rw [hL, Category.assoc, Category.assoc, Category.assoc, hT, ← Category.assoc m, hN,
      Category.assoc, hI, Category.comp_id]
  exact halg_id _ _ _ _ _ _ _ _ _ _ hlead
    ((congrArg (_ ≫ ·) (eqToHom_trans _ _)).trans htail') h3 (eqToHom_trans _ _)

private lemma schemeBundlePullback_transB_comp
    {B : Scheme.{u}} (ℱ : FiniteLocallyFreeSheaf B)
    {y'' y' y : (schemeStack B).toSchPseudofunctor.CoGrothendieck}
    (f : y'' ⟶ y') (g : y' ⟶ y) :
    let ptB : ∀ {T : Scheme.{u}}, (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ B) :=
      fun x => x.down.as
    let objB : (z : (schemeStack B).toSchPseudofunctor.CoGrothendieck) → FiniteLocallyFreeSheaf z.base :=
      fun z => (FiniteLocallyFreeSheaf.pullback (ptB z.fiber)).obj ℱ
    let transB : ∀ {a b : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (h : a ⟶ b),
        (FiniteLocallyFreeSheaf.pullback h.base).obj (objB b) ≅ objB a :=
      fun {a b} h =>
        (FiniteLocallyFreeSheaf.pullbackComp h.base (ptB b.fiber)).app ℱ ≪≫
          eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj ℱ)
            (Discrete.eq_of_hom h.fiber).symm)
    transB (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (objB y) ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (transB g)) ≪≫ transB f := by
  intro ptB objB transB
  apply Iso.ext
  apply ObjectProperty.hom_ext
  have hf_eq : f.base ≫ ptB y'.fiber = ptB y''.fiber := (Discrete.eq_of_hom f.fiber).symm
  have hg_eq : g.base ≫ ptB y.fiber = ptB y'.fiber := (Discrete.eq_of_hom g.fiber).symm
  have hfg_eq : (f.base ≫ g.base) ≫ ptB y.fiber = ptB y''.fiber :=
    (Discrete.eq_of_hom (f ≫ g).fiber).symm
  have hEqHom : ∀ {U : Scheme.{u}} {p q : U ⟶ B} (h : p = q),
      (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj ℱ) h)).hom =
        eqToHom (congrArg (fun m => ((FiniteLocallyFreeSheaf.pullback m).obj ℱ).obj) h) := by
    intro U p q h; cases h; rfl
  dsimp only [transB, objB, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Functor.mapIso_hom,
    ObjectProperty.FullSubcategory.comp_hom, eqToIso.hom]
  rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom,
    FiniteLocallyFreeSheaf.pullback_map_hom,
    ObjectProperty.FullSubcategory.comp_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom,
    hEqHom hf_eq, hEqHom hg_eq, hEqHom hfg_eq]
  have hassoc :=
    Scheme.Modules.pullback_map_pullbackComp_hom_app_comp_pullbackComp_hom_app f.base g.base
      (ptB y.fiber) ℱ.obj
  generalize ptB y''.fiber = q'' at hf_eq hfg_eq ⊢
  generalize ptB y'.fiber = q' at hf_eq hg_eq ⊢
  cases hf_eq
  cases hg_eq
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.comp_id]
  have hnat : (Scheme.Modules.pullbackComp f.base g.base).inv.app
        ((FiniteLocallyFreeSheaf.pullback (ptB y.fiber)).obj ℱ).obj ≫
      eqToHom (congrArg (Scheme.Modules.pullback f.base).obj
        (congrArg (Scheme.Modules.pullback g.base).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ))) =
      eqToHom (congrArg (Scheme.Modules.pullback (f.base ≫ g.base)).obj
        (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ)) ≫
      (Scheme.Modules.pullbackComp f.base g.base).inv.app
        ((Scheme.Modules.pullback (ptB y.fiber)).obj ℱ.obj) := by
    have hn := (Scheme.Modules.pullbackComp f.base g.base).inv.naturality
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (ptB y.fiber) ℱ))
    simpa only [Functor.comp_map, eqToHom_map] using hn.symm
  rw [← Category.assoc ((Scheme.Modules.pullbackComp f.base g.base).inv.app _), hnat]
  simp only [Category.assoc, Category.id_comp]
  rw [← Category.assoc ((Scheme.Modules.pullback f.base).map _), hassoc]
  simp only [← Category.assoc, Iso.inv_hom_id_app_assoc, Category.assoc, eqToHom_trans_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id]
  try rfl

private lemma schemeBundlePullback_secEquiv_nat
    {S : Scheme.{u}} {M : StackOver S} {B : Scheme.{u}}
    (π_B : StackInGroupoids.Hom M.X (schemeStack B))
    (ℱ : FiniteLocallyFreeSheaf B)
    {y' y : M.X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
    (s : Γ(((FiniteLocallyFreeSheaf.pullback
      ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber).down.as).obj ℱ).obj, ⊤)) :
    let E_B : Over B := (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)
    let ptB : ∀ {T : Scheme.{u}}, (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ B) :=
      fun x => x.down.as
    let objB : (z : (schemeStack B).toSchPseudofunctor.CoGrothendieck) → FiniteLocallyFreeSheaf z.base :=
      fun z => (FiniteLocallyFreeSheaf.pullback (ptB z.fiber)).obj ℱ
    let transB : ∀ {a b : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (h : a ⟶ b),
        (FiniteLocallyFreeSheaf.pullback h.base).obj (objB b) ≅ objB a :=
      fun {a b} h =>
        (FiniteLocallyFreeSheaf.pullbackComp h.base (ptB b.fiber)).app ℱ ≪≫
          eqToIso (congrArg (fun k => (FiniteLocallyFreeSheaf.pullback k).obj ℱ)
            (Discrete.eq_of_hom h.fiber).symm)
    let yB : (schemeStack B).toSchPseudofunctor.CoGrothendieck :=
      (Pseudofunctor.CoGrothendieck.map π_B).obj y
    let fm : (Pseudofunctor.CoGrothendieck.map π_B).obj y' ⟶ yB :=
      (Pseudofunctor.CoGrothendieck.map π_B).map f
    let q := ptB ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber)
    let q' := ptB ((π_B.app ⟨op y'.base⟩).toFunctor.obj y'.fiber)
    let hf : f.base ≫ q = q' := (Discrete.eq_of_hom fm.fiber).symm
    let secEquiv : ∀ {T : Scheme.{u}} (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
        Γ(((FiniteLocallyFreeSheaf.pullback (ptB ((π_B.app ⟨op T⟩).toFunctor.obj x))).obj ℱ).obj, ⊤) ≃
          (Over.mk (ptB ((π_B.app ⟨op T⟩).toFunctor.obj x)) ⟶ E_B) :=
      fun {T} x =>
        let px := ptB ((π_B.app ⟨op T⟩).toFunctor.obj x)
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
          ((FiniteLocallyFreeSheaf.pullback px).obj ℱ).obj).symm.trans <|
        (Iso.homCongr (Iso.refl _) (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj px ℱ))).trans <|
        (totalSpaceHomEquiv ℱ (Over.mk px)).symm
    secEquiv y'.fiber
        ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
          (transB fm).hom.hom).app ⊤ (f.base.pullbackSections (objB yB).obj ⊤ s)) =
      Over.homMk f.base hf ≫ secEquiv y.fiber s := by
  intro E_B ptB objB transB yB fm q q' hf secEquiv
  let gOver : Over.mk q' ⟶ Over.mk q := Over.homMk f.base hf
  change (totalSpaceHomEquiv ℱ (Over.mk q')).symm
      (((Iso.refl _).homCongr (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q' ℱ)))
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm
          ((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
            (transB fm).hom.hom).app ⊤ (f.base.pullbackSections (objB yB).obj ⊤ s)))) =
    gOver ≫ (totalSpaceHomEquiv ℱ (Over.mk q)).symm
      (((Iso.refl _).homCongr (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ)))
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm s))
  rw [comp_totalSpaceHomEquiv_symm_apply ℱ gOver]
  congr 1
  have happ : ∀ {U : Scheme.{u}} {A C : U.Modules} (φ : A ⟶ C) (a : Γ(A, ⊤)),
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop C).symm (φ.app ⊤ a) =
        (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop A).symm a ≫ φ := by
    intro U A C φ a
    apply (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop C).injective
    rw [Equiv.apply_symm_apply]
    have hnat := AlgebraicGeometry.Scheme.Modules.unitHomEquivTop_comp A
      ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop A).symm a) φ
    rw [Equiv.apply_symm_apply] at hnat
    exact hnat.symm
  have hstep : (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((FiniteLocallyFreeSheaf.pullback q').obj ℱ).obj).symm
      (((eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
          (transB fm).hom.hom).app ⊤)
        (Scheme.Hom.pullbackSections f.base (objB yB).obj ⊤ s)) =
      ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
        (Scheme.Modules.pullback f.base).map
          ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop (objB yB).obj).symm s)) ≫
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
          (transB fm).hom.hom) := by
    erw [happ, Scheme.Modules.unitHomEquivTop_symm_pullbackSections]
    rfl
  refine (congrArg ((Iso.refl (SheafOfModules.unit y'.base.ringCatSheaf)).homCongr
      (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q' ℱ))) hstep).trans ?_
  change ((Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm s)) ≫
      (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
        (transB fm).hom.hom) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q' ℱ) =
    (Scheme.Modules.pullbackObjUnitIso f.base).inv ≫
      (Scheme.Modules.pullback f.base).map
        ((AlgebraicGeometry.Scheme.Modules.unitHomEquivTop _).symm s ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ)) ≫
      (Scheme.Modules.pullbackComp f.base q).hom.app ℱ.obj ≫
      (Scheme.Modules.pullbackCongr hf).hom.app ℱ.obj
  have hEqHom : ∀ {p₁ p₂ : y'.base ⟶ B} (h : p₁ = p₂),
      (eqToHom (congrArg (fun m => (FiniteLocallyFreeSheaf.pullback m).obj ℱ) h)).hom =
        eqToHom (congrArg (fun m => ((FiniteLocallyFreeSheaf.pullback m).obj ℱ).obj) h) := by
    intro p₁ p₂ h; cases h; rfl
  have hcongr : ∀ {p₁ p₂ : y'.base ⟶ B} (h : p₁ = p₂),
      eqToHom (congrArg (fun m => (Scheme.Modules.pullback m).obj ℱ.obj) h) =
        (Scheme.Modules.pullbackCongr h).hom.app ℱ.obj := by
    intro p₁ p₂ h; cases h; simp [Scheme.Modules.pullbackCongr]
  have hL1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
      eqToHom ((FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).trans
        (congrArg (Scheme.Modules.pullback f.base).obj
          (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ))) =
      (Scheme.Modules.pullback f.base).map
        (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ)) := by
    rw [eqToHom_trans, eqToHom_map]
    rfl
  have hR1 : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f.base ≫ q) ℱ).symm ≫
      eqToHom (congrArg (fun m => ((FiniteLocallyFreeSheaf.pullback m).obj ℱ).obj) hf) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q' ℱ) =
      (Scheme.Modules.pullbackCongr hf).hom.app ℱ.obj := by
    rw [eqToHom_trans, eqToHom_trans, ← hcongr hf]
  have hmid : (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (objB yB)).symm ≫
      (transB fm).hom.hom) ≫ eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q' ℱ) =
      (Scheme.Modules.pullback f.base).map (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ)) ≫
      (Scheme.Modules.pullbackComp f.base q).hom.app ℱ.obj ≫
      (Scheme.Modules.pullbackCongr hf).hom.app ℱ.obj := by
    dsimp only [transB, Iso.trans_hom, Iso.app_hom, eqToIso.hom,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [FiniteLocallyFreeSheaf.pullbackComp_app_hom_hom]
    refine (congrArg (fun k => (eqToHom _ ≫ (_ ≫ k)) ≫ eqToHom _) (hEqHom hf)).trans ?_
    have halg_mid : ∀ {C : Type _} [Category C] {A B D E F G H : C}
        (e₁ : A ⟶ B) (e₂ : B ⟶ D) (pComp : D ⟶ E) (e₃ : E ⟶ F) (e₄ : F ⟶ G) (e₅ : G ⟶ H)
        (m : A ⟶ D) (pCongr : E ⟶ H),
        e₁ ≫ e₂ = m → e₃ ≫ e₄ ≫ e₅ = pCongr →
        (e₁ ≫ (e₂ ≫ pComp ≫ e₃) ≫ e₄) ≫ e₅ = m ≫ pComp ≫ pCongr := by
      intro C _ A B D E F G H e₁ e₂ pComp e₃ e₄ e₅ m pCongr h1 h2
      simp only [Category.assoc]
      rw [← Category.assoc e₁, h1, h2]
    exact halg_mid _ _ _ _ _ _ _ _ hL1 hR1
  have halg_end : ∀ {C : Type _} [Category C] {A B D E F : C}
      (inv : A ⟶ B) (mu : B ⟶ D) (me : D ⟶ E) (m_ue : B ⟶ E) (tail : E ⟶ F),
      mu ≫ me = m_ue → (inv ≫ mu) ≫ me ≫ tail = inv ≫ m_ue ≫ tail := by
    intro C _ A B D E F inv mu me m_ue tail h
    rw [Category.assoc, ← Category.assoc mu, h]
  exact (congrArg (_ ≫ ·) hmid).trans
    (halg_end _ _ _ _ _ ((Scheme.Modules.pullback f.base).map_comp _ _).symm)

private lemma schemeBundlePullback_lift_isEquiv
    {S : Scheme.{u}} (M : StackOver S) (hM : IsDeligneMumford M.X)
    (B : Scheme.{u}) (π_B : StackInGroupoids.Hom M.X (schemeStack B))
    (r : ℕ) (ℱ : FiniteLocallyFreeSheaf B)
    (ℳ : StackFiniteLocallyFreeModule M.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM r ℳ)
    (secEquiv : ∀ {T : Scheme.{u}} (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
      (PresheafOfModules.presheaf (SheafOfModules.val ℳ.carrier) ⋙
        CategoryTheory.forget AddCommGrpCat).obj (op ⟨T, x⟩) ≃
      (Over.mk ((π_B.app ⟨op T⟩).toFunctor.obj x).down.as ⟶
        (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)))
    (hsecEquiv_nat : ∀ {y' y : M.X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : (PresheafOfModules.presheaf (SheafOfModules.val ℳ.carrier) ⋙
        CategoryTheory.forget AddCommGrpCat).obj (op y)),
      let hf : f.base ≫ ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber).down.as =
          ((π_B.app ⟨op y'.base⟩).toFunctor.obj y'.fiber).down.as :=
        (Discrete.eq_of_hom ((Pseudofunctor.CoGrothendieck.map π_B).map f).fiber).symm
      secEquiv y'.fiber ((PresheafOfModules.presheaf (SheafOfModules.val ℳ.carrier) ⋙
        CategoryTheory.forget AddCommGrpCat).map f.op s) =
        Over.homMk f.base hf ≫ secEquiv y.fiber s)
    (toE_B : StackInGroupoids.Hom (bundleTotalSpace hM bundle).X
      (schemeStack ((MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)).left))
    (htoE_app : ∀ (T : Scheme.{u})
      (y : (bundleTotalSpace hM bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
      ((toE_B.app ⟨op T⟩).toFunctor.obj y).down.as =
        (secEquiv (((bundleProj hM bundle).left.app ⟨op T⟩).toFunctor.obj y)
          (bundle.universal.1 (op ⟨T, y⟩))).left)
    (htoE : toE_B.vcomp (schemeStackMap
        ((MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)).hom) =
      (bundleProj hM bundle).left.vcomp π_B)
    (c : Scheme.{u}ᵒᵖ) :
    ((twoFibreProductLift.{u, u + 1} π_B
      (schemeStackMap ((MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)).hom)
      (bundleProj hM bundle).left toE_B (eqToIso htoE.symm)).app ⟨c⟩).toFunctor.IsEquivalence := by
  let E_B : Over B := (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)
  let E_M := bundleTotalSpace hM bundle
  let p_M := bundleProj hM bundle
  let ΓM : M.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    PresheafOfModules.presheaf (SheafOfModules.val ℳ.carrier) ⋙
      CategoryTheory.forget AddCommGrpCat
  let univSec (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : E_M.X.toSchPseudofunctor.obj b) :
      ΓM.obj (op ⟨b.as.unop, (p_M.left.app b).toFunctor.obj y⟩) :=
    bundle.universal.1 (op ⟨b.as.unop, y⟩)
  let T := unop c
  let L := (twoFibreProductLift.{u, u + 1} π_B (schemeStackMap E_B.hom) p_M.left toE_B
    (eqToIso htoE.symm)).app ⟨op T⟩ |>.toFunctor
  let projection := (Pseudofunctor.CoGrothendieck.map p_M.left).op
  let compG : E_M.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ ΓM.Elements :=
    { obj := fun y => ΓM.elementsMk (projection.obj y) (bundle.universal.1 y)
      map := fun f => Functor.Elements.homMk (projection.map f) (bundle.universal.2 f)
      map_id := fun _ => Functor.Elements.hom_ext (projection.map_id _)
      map_comp := fun _ _ => Functor.Elements.hom_ext (projection.map_comp _ _) }
  have hcompG : compG.IsEquivalence := by
    have hu := bundle.represents
    rw [sectionElementsPrecomp_def] at hu
    exact hu
  have _ : compG.IsEquivalence := hcompG
  have _ : (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  have _ : (Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor T).Faithful :=
    Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_faithful T
  have _ : L.Faithful := by
    constructor
    intro v w f g h
    have hp : (p_M.left.app ⟨op T⟩).toFunctor.map f = (p_M.left.app ⟨op T⟩).toFunctor.map g :=
      congrArg Limits.CategoricalPullback.Hom.fst h
    have htotal : (Pseudofunctor.CoGrothendieck.map p_M.left).map
          ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map f) =
        (Pseudofunctor.CoGrothendieck.map p_M.left).map
          ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map g) :=
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p_M.left T f).trans
        ((congrArg (Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor T).map hp).trans
          (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p_M.left T g).symm)
    have hop : ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map f).op =
        ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map g).op := by
      apply compG.map_injective
      apply Functor.Elements.hom_ext
      exact congrArg Quiver.Hom.op htotal
    exact (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map_injective
      (congrArg Quiver.Hom.unop hop)
  have _ : L.Full := by
    constructor
    intro v w l
    let a : (p_M.left.app ⟨op T⟩).toFunctor.obj v ⟶ (p_M.left.app ⟨op T⟩).toFunctor.obj w := l.fst
    let f := (Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor T).map a
    have hsec : ΓM.map f.op (univSec ⟨op T⟩ w) = univSec ⟨op T⟩ v := by
      apply (secEquiv ((p_M.left.app ⟨op T⟩).toFunctor.obj v)).injective
      erw [hsecEquiv_nat f (univSec ⟨op T⟩ w)]
      apply Over.OverMorphism.ext
      change 𝟙 T ≫ (secEquiv _ (univSec ⟨op T⟩ w)).left = (secEquiv _ (univSec ⟨op T⟩ v)).left
      rw [Category.id_comp, ← htoE_app T w, ← htoE_app T v]
      exact (Discrete.eq_of_hom l.snd).symm
    let α : compG.obj (op ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj w)) ⟶
        compG.obj (op ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj v)) :=
      Functor.Elements.homMk f.op hsec
    obtain ⟨g, hg⟩ := compG.map_surjective α
    let β : (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj v ⟶
        (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj w := g.unop
    have hβ : (Pseudofunctor.CoGrothendieck.map p_M.left).map β = f :=
      congrArg (fun t => t.hom.unop) hg
    have hbase : β.base = 𝟙 T :=
      (Pseudofunctor.CoGrothendieck.map_map_base p_M.left β).symm.trans
        ((congrArg (fun t => t.base) hβ).trans
          (Pseudofunctor.CoGrothendieck.ι_map_base M.X.toSchPseudofunctor T a))
    obtain ⟨γ, hγ⟩ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.exists_homOf_of_base β hbase
    let unit := (Cat.Hom.toNatIso (E_M.X.toSchPseudofunctor.mapId ⟨op T⟩)).app w
    let k : v ⟶ w := γ ≫ unit.hom
    have hk : (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).map k = β := by
      erw [hγ, Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.ι_map_eq_homOf]
      congr 1
      exact (Category.assoc γ unit.hom unit.inv).trans
        ((congrArg (γ ≫ ·) unit.hom_inv_id).trans (Category.comp_id γ))
    have hka : (p_M.left.app ⟨op T⟩).toFunctor.map k = a := by
      apply (Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor T).map_injective
      exact (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.map_ι p_M.left T k).symm.trans
        ((congrArg (Pseudofunctor.CoGrothendieck.map p_M.left).map hk).trans hβ)
    refine ⟨k, Limits.CategoricalPullback.hom_ext hka Discrete.hom_eq⟩
  have _ : L.EssSurj := by
    constructor
    intro z
    have hz_w : z.snd.down.as ≫ E_B.hom = ((π_B.app ⟨op T⟩).toFunctor.obj z.fst).down.as :=
      (Discrete.eq_of_hom z.iso.hom).symm
    let s_z : ΓM.obj (op ⟨T, z.fst⟩) := (secEquiv z.fst).symm (Over.homMk z.snd.down.as hz_w)
    let elem_z : ΓM.Elements := ΓM.elementsMk (op ⟨T, z.fst⟩) s_z
    let y_op := compG.objPreimage elem_z
    let e_elem := compG.objObjPreimageIso elem_z
    let y := y_op.unop
    let φ : (Pseudofunctor.CoGrothendieck.map p_M.left).obj y ⟶ ⟨T, z.fst⟩ :=
      e_elem.inv.hom.unop
    have hφ_iso : IsIso φ := by
      refine ⟨⟨e_elem.hom.hom.unop, ?_, ?_⟩⟩
      · exact congrArg Quiver.Hom.unop (congrArg Functor.Elements.Hom.hom e_elem.hom_inv_id)
      · exact congrArg Quiver.Hom.unop (congrArg Functor.Elements.Hom.hom e_elem.inv_hom_id)
    have hsec_φ : bundle.universal.1 (op y) = ΓM.map φ.op s_z := e_elem.inv.map_val.symm
    have _ : IsIso ((Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map φ) :=
      ((Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).mapIso
        (@asIso (M.X.toSchPseudofunctor.CoGrothendieck) _ _ _ φ hφ_iso)).isIso_hom
    let e := asIso ((Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map φ)
    let g : T ⟶ y.base := e.inv
    let v : E_M.X.toSchPseudofunctor.obj ⟨op T⟩ :=
      (E_M.X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.fiber
    let f : (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj v ⟶ y :=
      Pseudofunctor.CoGrothendieck.cartesianLift (F := E_M.X.toSchPseudofunctor) y.fiber g
    have _ : IsIso f.base := inferInstanceAs (IsIso e.inv)
    have _ : IsIso f.fiber := inferInstanceAs (IsIso (𝟙 v))
    have hf_iso : IsIso f := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber f
      inferInstance inferInstance
    let v' := (p_M.left.app ⟨op T⟩).toFunctor.obj v
    let ψ : (Pseudofunctor.CoGrothendieck.ι M.X.toSchPseudofunctor T).obj v' ⟶ ⟨T, z.fst⟩ :=
      (Pseudofunctor.CoGrothendieck.map p_M.left).map f ≫ φ
    have hψ_iso : IsIso ψ :=
      (((Pseudofunctor.CoGrothendieck.map p_M.left).mapIso (@asIso _ _ _ _ f hf_iso)) ≪≫
        (@asIso (M.X.toSchPseudofunctor.CoGrothendieck) _ _ _ φ hφ_iso)).isIso_hom
    have hbase : ψ.base = 𝟙 T := by
      have hmap : (Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map
          ((Pseudofunctor.CoGrothendieck.map p_M.left).map f) = e.inv :=
        Pseudofunctor.CoGrothendieck.map_map_base p_M.left f
      change (Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map
          ((Pseudofunctor.CoGrothendieck.map p_M.left).map f ≫ φ) = 𝟙 T
      erw [(Pseudofunctor.CoGrothendieck.forget M.X.toSchPseudofunctor).map_comp, hmap]
      exact e.inv_hom_id
    have hvalue : univSec ⟨op T⟩ v = ΓM.map ψ.op s_z := by
      have h1 : bundle.universal.1 (op ((Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor T).obj v)) =
          ΓM.map ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op (bundle.universal.1 (op y)) :=
        (bundle.universal.2 f.op).symm
      have h2 : ΓM.map ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op (ΓM.map φ.op s_z) =
          ΓM.map (((Pseudofunctor.CoGrothendieck.map p_M.left).map f ≫ φ).op) s_z := by
        rw [op_comp]
        exact (ConcreteCategory.congr_hom
          (ΓM.map_comp φ.op ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op) s_z).symm
      exact h1.trans
        ((congrArg (ΓM.map ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op) hsec_φ).trans h2)
    obtain ⟨γ, hγ⟩ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.exists_homOf_of_base ψ hbase
    haveI : IsIso (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.homOf (𝟙 T) γ) := hγ ▸ hψ_iso
    have hγIso : IsIso γ := Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_fiber_of_isIso
      (Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.homOf (𝟙 T) γ)
    let unit := (Cat.Hom.toNatIso (M.X.toSchPseudofunctor.mapId ⟨op T⟩)).app z.fst
    let fiberIso : v' ≅ z.fst := (@asIso _ _ _ _ γ hγIso) ≪≫ unit
    have htoE_eq : ((toE_B.app ⟨op T⟩).toFunctor.obj v).down.as = z.snd.down.as := by
      rw [htoE_app T v]
      change (secEquiv v' (univSec ⟨op T⟩ v)).left = z.snd.down.as
      rw [hvalue]
      have hnat := hsecEquiv_nat ψ s_z
      have hl := congrArg CommaMorphism.left hnat
      simp only [Over.comp_left, Over.homMk_left, hbase, Category.id_comp,
        s_z, Equiv.apply_symm_apply] at hl
      exact hl
    exact ⟨v, ⟨Limits.CategoricalPullback.mkIso fiberIso
      (eqToIso (ULift.ext (Discrete.ext htoE_eq))) Discrete.hom_eq⟩⟩
  exact {}

/-- Pull back a constant-rank finite locally free sheaf `ℱ` on a scheme `B` along a stack morphism
`π_B : M ⟶ h_B` to obtain a Cartesian finite locally free module `ℳ` on `M`, its total-space
package `bundle`, the canonical map `toE_B : E_M ⟶ h_{E_B}` to the scheme total space `E_B`, the
inverse-image closed substack `Z₀` of a closed subset `Z_B ⊆ E_B`, and the natural identification
of sections of `ℳ` over any test object with morphisms into `E_B`. -/
@[blueprint "eg_pair_scheme_bundle_pullback"]
theorem schemeFiniteLocallyFree_pullbackBundle
    {S : Scheme.{u}} (M : StackOver S) (hM : IsDeligneMumford M.X)
    (B : Scheme.{u}) (π_B : StackInGroupoids.Hom M.X (schemeStack B))
    (r : ℕ) (ℱ : FiniteLocallyFreeSheaf B) (hrank : ∀ b : B, ℱ.rank b = r)
    (Z_B : Set ((MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)).left)
    (hZ : IsClosed Z_B) :
    let E_B := (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)
    ∃ (ℳ : StackFiniteLocallyFreeModule M.X)
      (bundle : AlgebraicVectorBundleTotalSpaceZeroSection M.X hM r ℳ)
      (toE_B : StackInGroupoids.Hom (bundleTotalSpace hM bundle).X (schemeStack E_B.left))
      (Z₀ : ClosedSubstack (bundleTotalSpace hM bundle).X),
      toE_B.vcomp (schemeStackMap E_B.hom) = (bundleProj hM bundle).left.vcomp π_B ∧
      (∀ (T : Scheme.{u})
          (y : (bundleTotalSpace hM bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
        Z₀.objects.prop ⟨op T⟩ y →
          Set.range ((toE_B.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_B) ∧
      (∀ (T : Scheme.{u})
          (y : (bundleTotalSpace hM bundle).X.toSchPseudofunctor.obj ⟨op T⟩),
        (Z₀.openComplementObjects (bundleTotalSpace hM bundle).X).prop ⟨op T⟩ y ↔
          Set.range ((toE_B.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Bᶜ) ∧
      (∀ (htoE : toE_B.vcomp (schemeStackMap E_B.hom) = (bundleProj hM bundle).left.vcomp π_B)
          (c : Scheme.{u}ᵒᵖ),
        ((twoFibreProductLift.{u, u + 1} π_B (schemeStackMap E_B.hom)
          (bundleProj hM bundle).left toE_B (eqToIso htoE.symm)).app ⟨c⟩).toFunctor.IsEquivalence) := by
  let E_B : Over B := (MorphismProperty.Over.forget _ _ B).obj ((totalSpaceScheme B).obj ℱ)
  let ptB : ∀ {T : Scheme.{u}}, (schemeStack B).toSchPseudofunctor.obj ⟨op T⟩ → (T ⟶ B) :=
    fun x => x.down.as
  -- Step 1: Lift `ℱ` to `StackFiniteLocallyFreeModule (schemeStack B)` via `stackFiniteLocallyFree_ofTrans`.
  let objB : (y : (schemeStack B).toSchPseudofunctor.CoGrothendieck) → FiniteLocallyFreeSheaf y.base :=
    fun y => (FiniteLocallyFreeSheaf.pullback (ptB y.fiber)).obj ℱ
  let transB : ∀ {y' y : (schemeStack B).toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (objB y) ≅ objB y' :=
    fun {y' y} f =>
      (FiniteLocallyFreeSheaf.pullbackComp f.base (ptB y.fiber)).app ℱ ≪≫
        eqToIso (congrArg (fun g => (FiniteLocallyFreeSheaf.pullback g).obj ℱ)
          (Discrete.eq_of_hom f.fiber).symm)
  have transB_id : ∀ y : (schemeStack B).toSchPseudofunctor.CoGrothendieck,
      transB (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (objB y) :=
    schemeBundlePullback_transB_id ℱ
  have transB_comp : ∀ {y'' y' y : (schemeStack B).toSchPseudofunctor.CoGrothendieck}
      (f : y'' ⟶ y') (g : y' ⟶ y),
      transB (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (objB y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (transB g)) ≪≫ transB f :=
    fun f g => schemeBundlePullback_transB_comp ℱ f g
  let ℳ_B : StackFiniteLocallyFreeModule (schemeStack B) :=
    stackFiniteLocallyFree_ofTrans objB transB transB_id transB_comp
  let ℳ : StackFiniteLocallyFreeModule M.X := stackFiniteLocallyFree_pullback π_B ℳ_B
  have hrank_ℳ : ∀ (y : M.X.toSchPseudofunctor.CoGrothendieck) (t : y.base),
      (ℳ.pullback y).rank t = r := by
    intro y t
    change ((FiniteLocallyFreeSheaf.pullback
      ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber).down.as).obj ℱ).rank t = r
    have h1 := congrFun (congrArg DFunLike.coe
      (FiniteLocallyFreeSheaf.rank_pullback
        ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber).down.as ℱ)) t
    exact h1.trans (hrank _)
  obtain ⟨bundle⟩ := bundleGeometry_totalSpaceExists M.X hM r ℳ hrank_ℳ
  let E_M := bundleTotalSpace hM bundle
  let p_M := bundleProj hM bundle
  -- Step 2: Equivalence `secEquiv` between sections of `ℳ` and morphisms `Over.mk q_x ⟶ E_B`.
  let ΓM : M.X.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ Type u :=
    PresheafOfModules.presheaf (SheafOfModules.val ℳ.carrier) ⋙
      CategoryTheory.forget AddCommGrpCat
  let secEquiv : ∀ {T : Scheme.{u}} (x : M.X.toSchPseudofunctor.obj ⟨op T⟩),
      ΓM.obj (op ⟨T, x⟩) ≃
        (Over.mk (ptB ((π_B.app ⟨op T⟩).toFunctor.obj x)) ⟶ E_B) :=
    fun {T} x =>
      let q := ptB ((π_B.app ⟨op T⟩).toFunctor.obj x)
      (AlgebraicGeometry.Scheme.Modules.unitHomEquivTop
        ((FiniteLocallyFreeSheaf.pullback q).obj ℱ).obj).symm.trans <|
      (Iso.homCongr (Iso.refl _) (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj q ℱ))).trans <|
      (totalSpaceHomEquiv ℱ (Over.mk q)).symm
  have hsecEquiv_nat : ∀ {y' y : M.X.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y)
      (s : ΓM.obj (op y)),
      let hf : f.base ≫ ptB ((π_B.app ⟨op y.base⟩).toFunctor.obj y.fiber) =
          ptB ((π_B.app ⟨op y'.base⟩).toFunctor.obj y'.fiber) :=
        (Discrete.eq_of_hom ((Pseudofunctor.CoGrothendieck.map π_B).map f).fiber).symm
      secEquiv y'.fiber (ΓM.map f.op s) =
        Over.homMk f.base hf ≫ secEquiv y.fiber s :=
    fun f s => schemeBundlePullback_secEquiv_nat π_B ℱ f s
  -- Step 3: Build `toE_B : E_M.X ⟶ schemeStack E_B.left` purely from `bundle.universal` and `secEquiv`.
  let univSec (b : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : E_M.X.toSchPseudofunctor.obj b) :
      ΓM.obj (op ⟨b.as.unop, (p_M.left.app b).toFunctor.obj y⟩) :=
    bundle.universal.1 (op ⟨b.as.unop, y⟩)
  let toE_B_app : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ,
      E_M.X.toSchPseudofunctor.obj b ⟶ (schemeStack E_B.left).toSchPseudofunctor.obj b :=
    fun b => Functor.toCatHom
      { obj := fun y => ⟨⟨(secEquiv ((p_M.left.app b).toFunctor.obj y) (univSec b y)).left⟩⟩
        map := fun {y₁ y₂} φ => by
          let f : (⟨b.as.unop, y₁⟩ : E_M.X.toSchPseudofunctor.CoGrothendieck) ⟶
              ⟨b.as.unop, y₂⟩ :=
            (Pseudofunctor.CoGrothendieck.ι E_M.X.toSchPseudofunctor b.as.unop).map φ
          have hsec : ΓM.map ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op (univSec b y₂) =
              univSec b y₁ :=
            bundle.universal.2 f.op
          have hnat := (congrArg (secEquiv ((p_M.left.app b).toFunctor.obj y₁)) hsec).symm.trans
            (hsecEquiv_nat ((Pseudofunctor.CoGrothendieck.map p_M.left).map f) (univSec b y₂))
          have hleft : (secEquiv ((p_M.left.app b).toFunctor.obj y₁) (univSec b y₁)).left =
              (secEquiv ((p_M.left.app b).toFunctor.obj y₂) (univSec b y₂)).left := by
            have hl := congrArg CommaMorphism.left hnat
            change (secEquiv ((p_M.left.app b).toFunctor.obj y₁) (univSec b y₁)).left =
              𝟙 b.as.unop ≫ (secEquiv ((p_M.left.app b).toFunctor.obj y₂) (univSec b y₂)).left at hl
            rw [Category.id_comp] at hl
            exact hl
          exact eqToHom (ULift.ext (Discrete.ext hleft))
        map_id := fun _ => Discrete.hom_eq
        map_comp := fun _ _ => Discrete.hom_eq }
  let toE_B : StackInGroupoids.Hom E_M.X (schemeStack E_B.left) :=
    { app := toE_B_app
      naturality := fun {a b} u =>
        Cat.Hom.isoMk (NatIso.ofComponents
          (fun y => by
            let f : (⟨b.as.unop, (E_M.X.toSchPseudofunctor.map u).toFunctor.obj y⟩ :
                E_M.X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨a.as.unop, y⟩ :=
              Pseudofunctor.CoGrothendieck.cartesianLift y u.as.unop
            have hsec : ΓM.map ((Pseudofunctor.CoGrothendieck.map p_M.left).map f).op (univSec a y) =
                univSec b ((E_M.X.toSchPseudofunctor.map u).toFunctor.obj y) :=
              bundle.universal.2 f.op
            have hnat := (congrArg (secEquiv ((p_M.left.app b).toFunctor.obj
                ((E_M.X.toSchPseudofunctor.map u).toFunctor.obj y))) hsec).symm.trans
              (hsecEquiv_nat ((Pseudofunctor.CoGrothendieck.map p_M.left).map f) (univSec a y))
            have hleft : (secEquiv _ (univSec b ((E_M.X.toSchPseudofunctor.map u).toFunctor.obj y))).left =
                u.as.unop ≫ (secEquiv _ (univSec a y)).left := by
              have hl := congrArg CommaMorphism.left hnat
              exact hl
            exact eqToIso (ULift.ext (Discrete.ext hleft)))
          (fun _ => Discrete.hom_eq))
      naturality_naturality := fun _ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext y; exact Discrete.hom_eq
      naturality_id := fun _ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext y; exact Discrete.hom_eq
      naturality_comp := fun _ _ => by
        apply Cat.Hom₂.ext; apply NatTrans.ext; funext y; exact Discrete.hom_eq }
  have htoE_B_comm : toE_B.vcomp (schemeStackMap E_B.hom) = p_M.left.vcomp π_B := by
    apply strongTrans_eq_of_pt (P := yoneda.obj B)
    intro T y
    change (secEquiv ((p_M.left.app ⟨op T⟩).toFunctor.obj y) (univSec ⟨op T⟩ y)).left ≫ E_B.hom =
      ((π_B.app ⟨op T⟩).toFunctor.obj ((p_M.left.app ⟨op T⟩).toFunctor.obj y)).down.as
    exact (secEquiv ((p_M.left.app ⟨op T⟩).toFunctor.obj y) (univSec ⟨op T⟩ y)).w
  -- Step 4: Closed substack `Z₀ := W_B.inverseImage toE_B`.
  obtain ⟨W_B, hW_B_sub, hW_B_red⟩ := closedSubstack_of_isClosed_scheme Z_B hZ
  let Z₀ : ClosedSubstack E_M.X := W_B.inverseImage toE_B
  have hZ₀_open : ∀ (T : Scheme.{u}) (y : E_M.X.toSchPseudofunctor.obj ⟨op T⟩),
      (Z₀.openComplementObjects E_M.X).prop ⟨op T⟩ y ↔
        Set.range ((toE_B.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Bᶜ := by
    have hgen : ∀ (g : E_M.X.Hom (schemeStack E_B.left)) (T : Scheme.{u})
        (y : E_M.X.toSchPseudofunctor.obj ⟨op T⟩),
        ((W_B.inverseImage g).openComplementObjects E_M.X).prop ⟨op T⟩ y ↔
          Set.range ((g.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_Bᶜ := by
      intro g T y
      constructor
      · intro hy x hx hmem
        rcases hx with ⟨t, ht⟩
        rw [← ht] at hmem
        let L := T.residueField t
        let f : Spec L ⟶ T := T.fromSpecResidueField t
        apply hy L f
        rw [ClosedSubstack.mem_inverseImage_iff]
        have hnat_obj : ((g.app ⟨op (Spec L)⟩).toFunctor.obj
            ((E_M.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)).down.as =
            f ≫ ((g.app ⟨op T⟩).toFunctor.obj y).down.as :=
          Discrete.eq_of_hom ((Cat.Hom.toNatIso (g.naturality f.op.toLoc)).hom.app y)
        change W_B.objects.prop ⟨op (Spec L)⟩
          ⟨⟨((g.app ⟨op (Spec L)⟩).toFunctor.obj
            ((E_M.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)).down.as⟩⟩
        rw [hnat_obj, hW_B_red (Spec L)]
        rintro _ ⟨s, rfl⟩
        change ((g.app ⟨op T⟩).toFunctor.obj y).down.as.base (f.base s) ∈ Z_B
        rw [Scheme.fromSpecResidueField_apply t s]
        exact hmem
      · intro hrange L _ f hf
        rw [ClosedSubstack.mem_inverseImage_iff] at hf
        have hnat_obj : ((g.app ⟨op (Spec (.of L))⟩).toFunctor.obj
            ((E_M.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)).down.as =
            f ≫ ((g.app ⟨op T⟩).toFunctor.obj y).down.as :=
          Discrete.eq_of_hom ((Cat.Hom.toNatIso (g.naturality f.op.toLoc)).hom.app y)
        have hsub := hW_B_sub (Spec (.of L)) _ hf
        change Set.range ((g.app ⟨op (Spec (.of L))⟩).toFunctor.obj
          ((E_M.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj y)).down.as.base ⊆ Z_B at hsub
        rw [hnat_obj] at hsub
        let s₀ : Spec (.of L) := Classical.arbitrary _
        exact hrange ⟨f.base s₀, rfl⟩ (hsub ⟨s₀, rfl⟩)
    exact hgen toE_B
  have hZ₀_sub : ∀ (T : Scheme.{u}) (y : E_M.X.toSchPseudofunctor.obj ⟨op T⟩),
      Z₀.objects.prop ⟨op T⟩ y →
        Set.range ((toE_B.app ⟨op T⟩).toFunctor.obj y).down.as.base ⊆ Z_B := by
    intro T y hy
    exact hW_B_sub T _ ((ClosedSubstack.mem_inverseImage_iff W_B toE_B ⟨op T⟩ y).mp hy)
  -- Step 5: Prove `twoFibreProductLift π_B (schemeStackMap E_B.hom) p_M.left toE_B` is a fibrewise
  -- equivalence directly from `bundle.represents`!
  have hL_equiv : ∀ (htoE : toE_B.vcomp (schemeStackMap E_B.hom) = p_M.left.vcomp π_B)
      (c : Scheme.{u}ᵒᵖ),
      ((twoFibreProductLift.{u, u + 1} π_B (schemeStackMap E_B.hom) p_M.left toE_B
        (eqToIso htoE.symm)).app ⟨c⟩).toFunctor.IsEquivalence :=
    fun htoE c => schemeBundlePullback_lift_isEquiv M hM B π_B r ℱ ℳ bundle
      secEquiv hsecEquiv_nat toE_B (fun _ _ => rfl) htoE c
  exact ⟨ℳ, bundle, toE_B, Z₀, htoE_B_comm, hZ₀_sub, hZ₀_open, hL_equiv⟩

end HodgeAtoms.Stack
