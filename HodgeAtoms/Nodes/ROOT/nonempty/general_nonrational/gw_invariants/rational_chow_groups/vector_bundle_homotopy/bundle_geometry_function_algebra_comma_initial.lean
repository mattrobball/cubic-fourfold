module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
import HodgeAtoms.Nodes.def.chow.bundle_space_rep_bridge
import HodgeAtoms.Nodes.def.section_elements_precomp.api
import StacksCore.CategoryTheory.FiberedInGroupoids
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.FunctorOfPoints
import TauCeti.CategoryTheory.FiberedCategory.Grothendieck

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "Γₛ[" E "]" =>
  PresheafOfModules.presheaf (SheafOfModules.val (StackFiniteLocallyFreeModule.carrier E))
    ⋙ CategoryTheory.forget AddCommGrpCat




/-- The terminal-object data over `x`: the comparison isomorphism, its base
isomorphism, the tautological-section computation, and section transport. -/
private lemma commaInitialData {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    ∃ (yt : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
      (isoF : (map G.proj).obj yt ≅ (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor))
      (isob : yt.base ≅ ((totalSpaceScheme x.base).obj (E.pullback x)).left)
      (aT : (map G.proj).obj yt ⟶ x)
      (haT : aT = isoF.hom ≫ (⟨((totalSpaceScheme x.base).obj (E.pullback x)).hom, 𝟙 _⟩ : (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) ⟶ x)),
      isob.hom = eqToHom (map_obj_base G.proj yt).symm ≫ isoF.hom.base ∧
      eqToHom (map_obj_base G.proj yt).symm ≫ aT.base = isob.hom ≫ ((totalSpaceScheme x.base).obj (E.pullback x)).hom ∧
      ((E.pullbackIso x).hom.app (op (Over.mk aT))).hom (G.universal.1 (op yt)) =
        Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
          (Over.homMk isoF.hom.base (by rw [haT]; exact (categoryStruct_comp_base isoF.hom (⟨((totalSpaceScheme x.base).obj (E.pullback x)).hom, 𝟙 _⟩ : (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) ⟶ x)).symm))
          (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback ((totalSpaceScheme x.base).obj (E.pullback x)).hom).obj (E.pullback x).obj) (totalSpaceHomEquiv (E.pullback x) (Over.mk ((totalSpaceScheme x.base).obj (E.pullback x)).hom) (Over.homMk (𝟙 _) (Category.id_comp _)))) ∧
      (∀ {w₁ w₂ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (φ : w₁ ⟶ w₂)
        {a₁ : w₁ ⟶ x} {a₂ : w₂ ⟶ x} (hφ : φ ≫ a₂ = a₁)
        (v₂ : (Γₛ[E]).obj (op w₂)),
        ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom ((Γₛ[E]).map φ.op v₂) =
          Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
            (Over.homMk φ.base (by rw [← hφ]; exact (categoryStruct_comp_base φ a₂).symm))
            (((E.pullbackIso x).hom.app (op (Over.mk a₂))).hom v₂)) ∧
      (∀ {w : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : w ⟶ x)
        {v₁ v₂ : (Γₛ[E]).obj (op w)},
        ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₁ =
          ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₂ → v₁ = v₂) := by
  -- The comparison functor into the category of elements of the section presheaf.
  let C : (Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)ᵒᵖ ⥤ (Γₛ[E]).Elements :=
    { obj := fun y => ⟨G.universal.1 y⟩
      map := fun f => ⟨(map G.proj).op.map f, G.universal.2 f⟩ }
  haveI : C.IsEquivalence := by
    have h := G.represents
    rw [sectionElementsPrecomp_def] at h
    exact h
  -- The scheme total space of the pullback of `E` to `x`.
  let S := x.base
  let Ex := E.pullback x
  let YObj := (MorphismProperty.Over.forget _ _ S).obj ((totalSpaceScheme S).obj Ex)
  let Y := YObj.left
  let π := YObj.hom
  let tid : Over.mk π ⟶ YObj := Over.homMk (𝟙 Y) (Category.id_comp π)
  let taut := Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback π).obj Ex.obj)
    (totalSpaceHomEquiv Ex (Over.mk π) tid)
  let Fx := X.toSchPseudofunctor
  let xπ : Pseudofunctor.CoGrothendieck Fx :=
    ⟨Y, (Fx.map π.op.toLoc).toFunctor.obj x.fiber⟩
  let pull : xπ ⟶ x := ⟨π, 𝟙 _⟩
  let sxπ : (Γₛ[E]).obj (op xπ) :=
    ((E.pullbackIso x).inv.app (op (Over.mk pull))).hom taut
  let elxπ := Functor.elementsMk (Γₛ[E]) (op xπ) sxπ
  let cyt := C.objPreimage elxπ
  let isoC := C.objObjPreimageIso elxπ
  let yt : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor := cyt.unop
  have hobj : (C.obj cyt).obj = op ((map G.proj).obj yt) := rfl
  let isoO : op ((map G.proj).obj yt) ≅ op xπ :=
    eqToIso hobj.symm ≪≫ (Functor.Elements.π (Γₛ[E])).mapIso isoC
  let isoF : (map G.proj).obj yt ≅ xπ := isoO.symm.unop
  let aT : (map G.proj).obj yt ⟶ x := isoF.hom ≫ pull
  -- Naturality of the pullback identification of sections.
  have hnatT : ∀ {w₁ w₂ : Pseudofunctor.CoGrothendieck Fx} (φ : w₁ ⟶ w₂)
      {a₁ : w₁ ⟶ x} {a₂ : w₂ ⟶ x} (hφ : φ ≫ a₂ = a₁) (v₂ : (Γₛ[E]).obj (op w₂)),
      ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom ((Γₛ[E]).map φ.op v₂) =
        Scheme.Modules.bigSectionsRestrict Ex.obj
          (Over.homMk φ.base (by rw [← hφ]; exact (categoryStruct_comp_base φ a₂).symm))
          (((E.pullbackIso x).hom.app (op (Over.mk a₂))).hom v₂) := by
    intro w₁ w₂ φ a₁ a₂ hφ v₂
    subst hφ
    let hOver : Over.mk (φ ≫ a₂) ⟶ Over.mk a₂ :=
      Over.homMk φ rfl
    exact congrArg (fun τ => τ.hom v₂) ((E.pullbackIso x).hom.naturality hOver.op)
  -- The pullback identification is injective on sections.
  have hTinj : ∀ {w : Pseudofunctor.CoGrothendieck Fx} (a : w ⟶ x)
      {v₁ v₂ : (Γₛ[E]).obj (op w)},
      ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₁ =
        ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₂ → v₁ = v₂ := by
    intro w a v₁ v₂ hv
    have hinv := congrArg ((E.pullbackIso x).inv.app (op (Over.mk a))).hom hv
    have hcancel : ∀ v, ((E.pullbackIso x).inv.app (op (Over.mk a))).hom
        (((E.pullbackIso x).hom.app (op (Over.mk a))).hom v) = v := fun v => by
      have happ : (E.pullbackIso x).hom.app (op (Over.mk a)) ≫
          (E.pullbackIso x).inv.app (op (Over.mk a)) = 𝟙 _ :=
        congrArg (fun τ => τ.app (op (Over.mk a))) (E.pullbackIso x).hom_inv_id
      exact congrArg (fun φ => φ.hom v) happ
    exact (hcancel _).symm.trans (hinv.trans (hcancel _))
  -- The terminal arrow exists and is unique over every arrow to `x`.
  have huniv_yt : (Γₛ[E]).map isoF.inv.op (G.universal.1 (op yt)) = sxπ := by
    simpa [isoF, isoO, hobj] using isoC.hom.map_val
  have hsxπ : (Γₛ[E]).map isoF.hom.op sxπ = G.universal.1 (op yt) := by
    have hid : isoF.inv.op ≫ isoF.hom.op = 𝟙 _ := by
      rw [← op_comp, Iso.hom_inv_id]
      rfl
    have h2 : (Γₛ[E]).map (isoF.inv.op ≫ isoF.hom.op) (G.universal.1 (op yt)) =
        (Γₛ[E]).map isoF.hom.op sxπ := by
      rw [CategoryTheory.Functor.map_comp]
      simp only [CategoryTheory.comp_apply, huniv_yt]
    rw [hid] at h2
    have hidapply : (Γₛ[E]).map (𝟙 (op ((map G.proj).obj yt))) (G.universal.1 (op yt)) =
        G.universal.1 (op yt) := by
      simp only [CategoryTheory.Functor.map_id]
      rfl
    exact (hidapply.symm.trans h2).symm
  have hTpull : ((E.pullbackIso x).hom.app (op (Over.mk pull))).hom sxπ = taut := by
    have happ : (E.pullbackIso x).inv.app (op (Over.mk pull)) ≫
        (E.pullbackIso x).hom.app (op (Over.mk pull)) = 𝟙 _ :=
      congrArg (fun τ => τ.app (op (Over.mk pull))) (E.pullbackIso x).inv_hom_id
    exact congrArg (fun φ => φ.hom taut) happ
  have hTat : ((E.pullbackIso x).hom.app (op (Over.mk aT))).hom (G.universal.1 (op yt)) =
      Scheme.Modules.bigSectionsRestrict Ex.obj
        (Over.homMk isoF.hom.base (categoryStruct_comp_base isoF.hom pull).symm) taut := by
    have h := hnatT isoF.hom (a₂ := pull) rfl sxπ
    rw [hsxπ, hTpull] at h
    exact h
  let isob : yt.base ≅ Y :=
    eqToIso (map_obj_base G.proj yt).symm ≪≫
      (Pseudofunctor.CoGrothendieck.forget Fx).mapIso isoF
  have hisob : isob.hom =
      eqToHom (map_obj_base G.proj yt).symm ≫ isoF.hom.base := rfl
  have haTbase' : eqToHom (map_obj_base G.proj yt).symm ≫ aT.base =
      isob.hom ≫ π := by
    have h1 : aT.base = isoF.hom.base ≫ π := categoryStruct_comp_base isoF.hom pull
    rw [h1, hisob, Category.assoc]
  refine ⟨yt, isoF, isob, aT, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · exact hisob
  · exact haTbase'
  · exact hTat
  · exact hnatT
  · exact hTinj

/-- The section transported from a point over `x` gives a chart map to the total
space and a lift to the total stack, with the expected section identity. -/
private lemma commaSectionAux {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor)
    (yt : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
    (isoF : (map G.proj).obj yt ≅ (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor))
    (isob : yt.base ≅ ((totalSpaceScheme x.base).obj (E.pullback x)).left)
    (aT : (map G.proj).obj yt ⟶ x)
    (haT : aT = isoF.hom ≫ (⟨((totalSpaceScheme x.base).obj (E.pullback x)).hom, 𝟙 _⟩ : (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) ⟶ x))
    (hisob : isob.hom = eqToHom (map_obj_base G.proj yt).symm ≫ isoF.hom.base)
    (haTbase' : eqToHom (map_obj_base G.proj yt).symm ≫ aT.base = isob.hom ≫ ((totalSpaceScheme x.base).obj (E.pullback x)).hom)
    (hTat : ((E.pullbackIso x).hom.app (op (Over.mk aT))).hom (G.universal.1 (op yt)) =
      Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
        (Over.homMk isoF.hom.base (by rw [haT]; exact (categoryStruct_comp_base isoF.hom (⟨((totalSpaceScheme x.base).obj (E.pullback x)).hom, 𝟙 _⟩ : (⟨((totalSpaceScheme x.base).obj (E.pullback x)).left, (X.toSchPseudofunctor.map ((totalSpaceScheme x.base).obj (E.pullback x)).hom.op.toLoc).toFunctor.obj x.fiber⟩ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) ⟶ x)).symm))
        (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback ((totalSpaceScheme x.base).obj (E.pullback x)).hom).obj (E.pullback x).obj) (totalSpaceHomEquiv (E.pullback x) (Over.mk ((totalSpaceScheme x.base).obj (E.pullback x)).hom) (Over.homMk (𝟙 _) (Category.id_comp _)))))
    (hnatT : ∀ {w₁ w₂ : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (φ : w₁ ⟶ w₂)
      {a₁ : w₁ ⟶ x} {a₂ : w₂ ⟶ x} (hφ : φ ≫ a₂ = a₁)
      (v₂ : (Γₛ[E]).obj (op w₂)),
      ((E.pullbackIso x).hom.app (op (Over.mk a₁))).hom ((Γₛ[E]).map φ.op v₂) =
        Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
          (Over.homMk φ.base (by rw [← hφ]; exact (categoryStruct_comp_base φ a₂).symm))
          (((E.pullbackIso x).hom.app (op (Over.mk a₂))).hom v₂))
    (hTinj : ∀ {w : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : w ⟶ x)
      {v₁ v₂ : (Γₛ[E]).obj (op w)},
      ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₁ =
        ((E.pullbackIso x).hom.app (op (Over.mk a))).hom v₂ → v₁ = v₂) :
    (∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
      (a : (map G.proj).obj y ⟶ x),
      ∃ (c : y.base ⟶ ((totalSpaceScheme x.base).obj (E.pullback x)).left)
        (φ : (map G.proj).obj y ⟶ (map G.proj).obj yt)
        (hc : c ≫ ((totalSpaceScheme x.base).obj (E.pullback x)).hom = a.base),
        Scheme.Modules.bigSectionsRestrict (E.pullback x).obj
            (Over.homMk c hc) (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback ((totalSpaceScheme x.base).obj (E.pullback x)).hom).obj (E.pullback x).obj) (totalSpaceHomEquiv (E.pullback x) (Over.mk ((totalSpaceScheme x.base).obj (E.pullback x)).hom) (Over.homMk (𝟙 _) (Category.id_comp _)))) =
          ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (G.universal.1 (op y)) ∧
        φ ≫ aT = a ∧ φ.base ≫ isob.hom = c ∧
        (Γₛ[E]).map φ.op (G.universal.1 (op yt)) = G.universal.1 (op y)) ∧
    (∀ {T' T : Over x.base} (g : T' ⟶ T)
      (t : T ⟶ (MorphismProperty.Over.forget _ _ x.base).obj
        ((totalSpaceScheme x.base).obj (E.pullback x))),
      Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T'.hom).obj (E.pullback x).obj)
          (totalSpaceHomEquiv (E.pullback x) T' (g ≫ t)) =
        Scheme.Modules.bigSectionsRestrict (E.pullback x).obj g
          (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T.hom).obj (E.pullback x).obj)
            (totalSpaceHomEquiv (E.pullback x) T t))) := by
  let S := x.base
  let Ex := E.pullback x
  let YObj := (MorphismProperty.Over.forget _ _ S).obj ((totalSpaceScheme S).obj Ex)
  let Y := YObj.left
  let π := YObj.hom
  let tid : Over.mk π ⟶ YObj := Over.homMk (𝟙 Y) (Category.id_comp π)
  let taut := Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback π).obj Ex.obj)
    (totalSpaceHomEquiv Ex (Over.mk π) tid)
  let Fx := X.toSchPseudofunctor
  let xπ : Pseudofunctor.CoGrothendieck Fx :=
    ⟨Y, (Fx.map π.op.toLoc).toFunctor.obj x.fiber⟩
  let pull : xπ ⟶ x := ⟨π, 𝟙 _⟩
  have hunit : ∀ {T' T : Over S} (g : T' ⟶ T) (t : T ⟶ YObj),
      Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T'.hom).obj Ex.obj)
          (totalSpaceHomEquiv Ex T' (g ≫ t)) =
        Scheme.Modules.bigSectionsRestrict Ex.obj g
          (Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback T.hom).obj Ex.obj)
            (totalSpaceHomEquiv Ex T t)) := by
    intro T' T g t
    rw [totalSpaceHomEquiv_comp, Scheme.Modules.bigSectionsRestrict_apply]
    erw [Scheme.Modules.unitHomEquivTop_apply]
    change (((Scheme.Modules.pullbackComp g.left T.hom).hom.app Ex.obj ≫
        (Scheme.Modules.pullbackCongr (Over.w g)).hom.app Ex.obj).app ⊤)
      ((((Scheme.Modules.pullback g.left).map (totalSpaceHomEquiv Ex T t)).app ⊤)
        (((Scheme.Modules.pullbackObjUnitIso g.left).inv.app ⊤) (1 : Γ(T'.left, ⊤)))) = _
    congr 1
    have hn := Scheme.Hom.pullbackSections_naturality g.left (𝟙_ T.left.Modules) ⊤
      (totalSpaceHomEquiv Ex T t) (1 : Γ(T.left, ⊤))
    rw [← Scheme.Hom.pullbackObjUnitIso_inv_app_one g.left] at hn
    erw [Scheme.Modules.unitHomEquivTop_apply]
    exact hn
  refine ⟨fun y a => ?_, hunit⟩
  let Ta := ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (G.universal.1 (op y))
  let cover : Over.mk a.base ⟶ YObj := (totalSpaceHomEquiv Ex (Over.mk a.base)).symm
    ((Scheme.Modules.unitHomEquivTop
      ((Scheme.Modules.pullback (Over.mk a.base).hom).obj Ex.obj)).symm Ta)
  let c : y.base ⟶ Y := cover.left
  have hcπ : c ≫ π = a.base := Over.w cover
  have hrestr_c : Scheme.Modules.bigSectionsRestrict Ex.obj (Over.homMk c hcπ) taut = Ta := by
    have hcc : cover = (Over.homMk c hcπ : Over.mk a.base ⟶ Over.mk π) ≫ tid := by
      apply Over.OverMorphism.ext
      show c = c ≫ 𝟙 Y
      rw [Category.comp_id]
    have h1 := hunit (Over.homMk c hcπ : Over.mk a.base ⟶ Over.mk π) tid
    rw [← hcc] at h1
    have h2 : Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback (Over.mk a.base).hom).obj Ex.obj)
        (totalSpaceHomEquiv Ex (Over.mk a.base) cover) = Ta := by
      show Scheme.Modules.unitHomEquivTop _ (totalSpaceHomEquiv Ex (Over.mk a.base)
        ((totalSpaceHomEquiv Ex (Over.mk a.base)).symm
          ((Scheme.Modules.unitHomEquivTop _).symm Ta))) = Ta
      have step1 : totalSpaceHomEquiv Ex (Over.mk a.base)
          ((totalSpaceHomEquiv Ex (Over.mk a.base)).symm
            ((Scheme.Modules.unitHomEquivTop _).symm Ta)) =
          (Scheme.Modules.unitHomEquivTop _).symm Ta :=
        Equiv.apply_symm_apply _ _
      rw [step1]
      exact Equiv.apply_symm_apply _ _
    exact h1.symm.trans h2
  let f : y.base ⟶ yt.base := c ≫ isob.inv
  have hfiso₀ : f ≫ isob.hom = c :=
    (CategoryTheory.Category.assoc c isob.inv isob.hom).trans
      ((congrArg (c ≫ ·) (Iso.inv_hom_id isob)).trans (CategoryTheory.Category.comp_id c))
  have hfiso : f ≫ isoF.hom.base = c := by
    have hcast : eqToHom (map_obj_base G.proj yt).symm = 𝟙 yt.base := rfl
    have h := hfiso₀
    simp only [hisob, hcast, CategoryTheory.Category.id_comp] at h
    exact h
  have hfbase : f ≫ aT.base = a.base := by
    have e1 : (f ≫ eqToHom (map_obj_base G.proj yt).symm) ≫ aT.base = a.base := by
      rw [Category.assoc, haTbase', ← Category.assoc, hfiso₀]
      exact hcπ
    exact e1
  haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift a.base a :=
    Functor.IsHomLift.map a
  haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift aT.base aT :=
    Functor.IsHomLift.map aT
  let φ : (map G.proj).obj y ⟶ (map G.proj).obj yt :=
    Functor.IsStronglyCartesian.map (Pseudofunctor.CoGrothendieck.forget Fx) aT.base aT
      hfbase.symm a
  have hφcomp : φ ≫ aT = a :=
    Functor.IsStronglyCartesian.fac (Pseudofunctor.CoGrothendieck.forget Fx) aT.base aT
      hfbase.symm a
  haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f φ :=
    Functor.IsStronglyCartesian.map_isHomLift (Pseudofunctor.CoGrothendieck.forget Fx)
      aT.base aT hfbase.symm a
  have hφbase : φ.base = f := by
    haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift
        (show (Pseudofunctor.CoGrothendieck.forget Fx).obj ((map G.proj).obj y) ⟶
          (Pseudofunctor.CoGrothendieck.forget Fx).obj ((map G.proj).obj yt) from f) φ :=
      inferInstanceAs ((Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f φ)
    exact (IsHomLift.eq_of_isHomLift (Pseudofunctor.CoGrothendieck.forget Fx)
      (show (Pseudofunctor.CoGrothendieck.forget Fx).obj ((map G.proj).obj y) ⟶
        (Pseudofunctor.CoGrothendieck.forget Fx).obj ((map G.proj).obj yt) from f) φ).symm
  have hs : (Γₛ[E]).map φ.op (G.universal.1 (op yt)) = G.universal.1 (op y) := by
    apply hTinj a
    have h1 := hnatT φ hφcomp (G.universal.1 (op yt))
    rw [h1, hTat, ← Scheme.Modules.bigSectionsRestrict_comp]
    have harrow : ((Over.homMk φ.base (by rw [hφbase]; exact hfbase) :
          Over.mk a.base ⟶ Over.mk aT.base) ≫
        (Over.homMk isoF.hom.base (by rw [haT]; exact (categoryStruct_comp_base isoF.hom pull).symm) :
          Over.mk aT.base ⟶ Over.mk π)) =
        (Over.homMk c hcπ : Over.mk a.base ⟶ Over.mk π) := by
      apply Over.OverMorphism.ext
      show φ.base ≫ isoF.hom.base = c
      rw [hφbase]
      exact hfiso
    exact harrow.symm ▸ hrestr_c
  exact ⟨c, φ, hcπ, hrestr_c, hφcomp, by rw [hφbase]; exact hfiso₀, hs⟩

/-- For every object `x` of the big site of the base, the opposite of the comma category
`CostructuredArrow (map G.proj) x` — objects of the big site of the total stack equipped
with a morphism to `x` along the projection, with morphisms reversed — has an initial
object: the opposite of the total space scheme of the pulled-back bundle over the base
scheme of `x`, with its universal section and its structure morphism to `x`. That object
is terminal, not initial, in the non-opposite comma category. This is the fibre product
of the projection with `x`, represented by a scheme. -/
@[blueprint "bundle_geometry_function_algebra_comma_initial"]
theorem bundleGeometry_functionAlgebra_comma_initial {X : StackInGroupoids.{u}}
    {hX : IsDeligneMumford X} {r : ℕ} {E : StackFiniteLocallyFreeModule X}
    (G : BundleTotalGeography X hX r E)
    (x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) :
    Limits.HasInitial (CostructuredArrow (map G.proj) x)ᵒᵖ := by
  have aux : ∃ (yt : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
      (aT : (map G.proj).obj yt ⟶ x),
      ∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
        (a : (map G.proj).obj y ⟶ x),
        ∃! β : y ⟶ yt, (map G.proj).map β ≫ aT = a := by
    obtain ⟨yt, isoF, isob, aT, _haTdef, hisob, haTbase', hTat, hnatT, hTinj⟩ := commaInitialData G x
    obtain ⟨hsec, hunit⟩ := commaSectionAux G x yt isoF isob aT _haTdef hisob haTbase' hTat hnatT hTinj
    let S := x.base
    let Ex := E.pullback x
    let YObj := (MorphismProperty.Over.forget _ _ S).obj ((totalSpaceScheme S).obj Ex)
    let Y := YObj.left
    let π := YObj.hom
    let tid : Over.mk π ⟶ YObj := Over.homMk (𝟙 Y) (Category.id_comp π)
    let taut := Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback π).obj Ex.obj)
      (totalSpaceHomEquiv Ex (Over.mk π) tid)
    let Fx := X.toSchPseudofunctor
    let xπ : Pseudofunctor.CoGrothendieck Fx :=
      ⟨Y, (Fx.map π.op.toLoc).toFunctor.obj x.fiber⟩
    let pull : xπ ⟶ x := ⟨π, 𝟙 _⟩
    let C : (Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)ᵒᵖ ⥤ (Γₛ[E]).Elements :=
      { obj := fun y => ⟨G.universal.1 y⟩
        map := fun f => ⟨(map G.proj).op.map f, G.universal.2 f⟩
        map_id := fun y => by
          apply Functor.Elements.Hom.ext
          simp
        map_comp := fun f g => by
          apply Functor.Elements.Hom.ext
          simp }
    haveI : C.IsEquivalence := by
      have h := G.represents
      rw [sectionElementsPrecomp_def] at h
      exact h
    have key : ∀ (y : Pseudofunctor.CoGrothendieck G.total.toSchPseudofunctor)
        (a : (map G.proj).obj y ⟶ x),
        ∃! β : y ⟶ yt, (map G.proj).map β ≫ aT = a := by
      intro y a
      obtain ⟨c, φ, hcπ, hrestr_c, hφcomp, hφbaseiso, hs⟩ :=
        hsec y a
      let f : y.base ⟶ yt.base := c ≫ isob.inv
      have hfiso₀ : f ≫ isob.hom = c :=
        (CategoryTheory.Category.assoc c isob.inv isob.hom).trans
          (by rw [Iso.inv_hom_id, CategoryTheory.Category.comp_id])
      let ψ : C.obj (op yt) ⟶ C.obj (op y) := Functor.Elements.homMk φ.op hs
      let β : y ⟶ yt := (C.preimage ψ).unop
      have hβmap : (map G.proj).map β = φ :=
        Quiver.Hom.op_inj (congrArg Functor.Elements.Hom.hom (C.map_preimage ψ))
      refine ⟨β, ?_, ?_⟩
      · show (map G.proj).map β ≫ aT = a
        rw [hβmap]
        exact hφcomp
      intro β' hβ'
      have hRinj : ∀ {g₁ g₂ : y.base ⟶ Y} (hg₁ : g₁ ≫ π = a.base) (hg₂ : g₂ ≫ π = a.base),
          Scheme.Modules.bigSectionsRestrict Ex.obj
              (Over.homMk g₁ hg₁ : Over.mk a.base ⟶ Over.mk π) taut =
            Scheme.Modules.bigSectionsRestrict Ex.obj
              (Over.homMk g₂ hg₂ : Over.mk a.base ⟶ Over.mk π) taut → g₁ = g₂ := by
        intro g₁ g₂ hg₁ hg₂ heq
        have e1 := hunit (Over.homMk g₁ hg₁ : Over.mk a.base ⟶ Over.mk π) tid
        have e2 := hunit (Over.homMk g₂ hg₂ : Over.mk a.base ⟶ Over.mk π) tid
        have heq2 := e1.trans (heq.trans e2.symm)
        have hOver : (Over.homMk g₁ hg₁ : Over.mk a.base ⟶ Over.mk π) ≫ tid =
            (Over.homMk g₂ hg₂ : Over.mk a.base ⟶ Over.mk π) ≫ tid :=
          (totalSpaceHomEquiv Ex _).injective
            ((Scheme.Modules.unitHomEquivTop _).injective heq2)
        have hl := congrArg Over.Hom.left hOver
        change g₁ ≫ 𝟙 Y = g₂ ≫ 𝟙 Y at hl
        rw [Category.comp_id, Category.comp_id] at hl
        exact hl
      have huniv' : (Γₛ[E]).map ((map G.proj).map β').op (G.universal.1 (op yt)) =
          G.universal.1 (op y) := G.universal.2 β'.op
      have e2 : β'.base ≫ aT.base = a.base := by
        have e := congrArg Pseudofunctor.CoGrothendieck.Hom.base hβ'
        rw [categoryStruct_comp_base, map_map_base] at e
        exact e
      have hgβ : (β'.base ≫ isob.hom) ≫ π = a.base := by
        have e1 : (β'.base ≫ isob.hom) ≫ π = β'.base ≫ aT.base :=
          ((CategoryTheory.Category.assoc β'.base isob.hom π).trans
            (congrArg (β'.base ≫ ·) haTbase'.symm)).trans
            (congrArg (β'.base ≫ ·)
              (show eqToHom (map_obj_base G.proj yt).symm ≫ aT.base = aT.base from
                CategoryTheory.Category.id_comp aT.base))
        exact e1.trans e2
      have hβ'base : β'.base ≫ isob.hom = c := by
        apply hRinj hgβ hcπ
        have h1 := hnatT ((map G.proj).map β') hβ' (G.universal.1 (op yt))
        have hrestr_c' : Scheme.Modules.bigSectionsRestrict Ex.obj (Over.homMk c hcπ) taut =
            ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (G.universal.1 (op y)) := hrestr_c
        have step1 : Scheme.Modules.bigSectionsRestrict Ex.obj
                (Over.homMk (β'.base ≫ isob.hom) hgβ : Over.mk a.base ⟶ Over.mk π) taut =
            Scheme.Modules.bigSectionsRestrict Ex.obj
              (Over.homMk ((map G.proj).map β').base e2)
              (((E.pullbackIso x).hom.app (op (Over.mk aT))).hom
                (G.universal.1 (op yt))) := by
          rw [hTat, ← Scheme.Modules.bigSectionsRestrict_comp]
          have harrow : (Over.homMk (β'.base ≫ isob.hom) hgβ :
                Over.mk a.base ⟶ Over.mk π) =
              (Over.homMk ((map G.proj).map β').base e2 :
                Over.mk a.base ⟶ Over.mk aT.base) ≫
              (Over.homMk isoF.hom.base
                (by rw [_haTdef]; exact (categoryStruct_comp_base isoF.hom pull).symm) :
                Over.mk aT.base ⟶ Over.mk π) := by
            apply Over.OverMorphism.ext
            show β'.base ≫ isob.hom =
              ((map G.proj).map β').base ≫ isoF.hom.base
            rw [hisob]
            rfl
          exact congrArg (fun g => Scheme.Modules.bigSectionsRestrict Ex.obj g taut) harrow
        have step2 : Scheme.Modules.bigSectionsRestrict Ex.obj
              (Over.homMk ((map G.proj).map β').base e2)
              (((E.pullbackIso x).hom.app (op (Over.mk aT))).hom
                (G.universal.1 (op yt))) =
            ((E.pullbackIso x).hom.app (op (Over.mk a))).hom (G.universal.1 (op y)) := by
          rw [← h1, huniv']
        exact step1.trans (step2.trans hrestr_c'.symm)
      have hβ'basef : β'.base = f := by
        have e1 : β'.base = (f ≫ isob.hom) ≫ isob.inv :=
          (Iso.eq_comp_inv isob).mpr (hβ'base.trans hfiso₀.symm)
        have e2 : (f ≫ isob.hom) ≫ isob.inv = f :=
          (CategoryTheory.Category.assoc f isob.hom isob.inv).trans
            ((congrArg (f ≫ ·) (Iso.hom_inv_id isob)).trans (CategoryTheory.Category.comp_id f))
        exact e1.trans e2
      have hφ'base : ((map G.proj).map β').base = f := hβ'basef
      haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f ((map G.proj).map β') := by
        rw [← hφ'base]
        exact Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget Fx) ((map G.proj).map β')
      have hφbasef : φ.base = f := by
        have e1 : φ.base = (f ≫ isob.hom) ≫ isob.inv :=
          (Iso.eq_comp_inv isob).mpr (hφbaseiso.trans hfiso₀.symm)
        have e2 : (f ≫ isob.hom) ≫ isob.inv = f :=
          (CategoryTheory.Category.assoc f isob.hom isob.inv).trans
            ((congrArg (f ≫ ·) (Iso.hom_inv_id isob)).trans (CategoryTheory.Category.comp_id f))
        exact e1.trans e2
      haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f φ := by
        rw [← hφbasef]
        exact Functor.IsHomLift.map (p := Pseudofunctor.CoGrothendieck.forget Fx) φ
      haveI : (Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift aT.base aT :=
        Functor.IsHomLift.map aT
      have hφ'eq : (map G.proj).map β' = φ :=
        @Functor.IsStronglyCartesian.ext _ _ _ _ (Pseudofunctor.CoGrothendieck.forget Fx)
          _ _ _ _ aT.base aT _ _ _ f ((map G.proj).map β') φ
          (inferInstanceAs ((Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f
            ((map G.proj).map β')))
          (inferInstanceAs ((Pseudofunctor.CoGrothendieck.forget Fx).IsHomLift f φ))
          (by rw [hβ', hφcomp])
      have hCmap : C.map β'.op = C.map β.op := by
        apply Functor.Elements.Hom.ext
        show ((map G.proj).map β').op = ((map G.proj).map β).op
        rw [hφ'eq, hβmap]
      exact Quiver.Hom.op_inj (C.map_injective hCmap)
    exact ⟨yt, aT, key⟩
  obtain ⟨yt, aT, key⟩ := aux
  have ht : Limits.IsTerminal (CostructuredArrow.mk aT) :=
    Limits.IsTerminal.ofUniqueHom
      (fun c => CostructuredArrow.homMk (key c.left c.hom).exists.choose
        (key c.left c.hom).exists.choose_spec)
      (fun c m => CostructuredArrow.hom_ext _ _
        ((key c.left c.hom).unique (CostructuredArrow.w m)
          (key c.left c.hom).exists.choose_spec))
  haveI : Limits.HasTerminal (CostructuredArrow (map G.proj) x) := ht.hasTerminal
  exact Limits.hasInitial_op_of_hasTerminal


end HodgeAtoms.Stack
