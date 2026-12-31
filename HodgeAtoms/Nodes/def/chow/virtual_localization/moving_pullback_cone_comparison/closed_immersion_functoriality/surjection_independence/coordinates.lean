module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_public.bundleChartSection
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.AffineSpace
import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Module
import TauCeti.AlgebraicGeometry.VectorBundle.Free.Basic
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.pullback_free_coords

/-!
# Linear coordinates of a stack bundle over a chart
-/

public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

variable {X : StackInGroupoids.{u}}

/-- The coordinates of a map to the total space of a bundle with a trivialization. -/
theorem exists_totalSpace_coordinates {U : Scheme.{u}} (E : FiniteLocallyFreeSheaf U) {I : Type u}
    [Fintype I] (e : E ≅ FiniteLocallyFreeSheaf.free U I) :
    ∃ coord : ∀ {S : Scheme.{u}}, (S ⟶ ((MorphismProperty.Over.forget _ _ U).obj
        ((totalSpaceScheme U).obj E)).left) → I → Γ(S, ⊤),
      (∀ {S S' : Scheme.{u}} (f : S' ⟶ S) (g : S ⟶ _), coord (f ≫ g) = f.appTop ∘ coord g) ∧
      (∀ {S : Scheme.{u}} (s : S ⟶ U) (x : I → Γ(S, ⊤)),
        ∃! g : S ⟶ _, g ≫ ((MorphismProperty.Over.forget _ _ U).obj
          ((totalSpaceScheme U).obj E)).hom = s ∧ coord g = x) ∧
      ∀ (T : Over U) (φ : T ⟶ (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E)),
        coord φ.left = totalSpaceFreeHomEquiv I T
          (φ ≫ (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom)) := by
  classical
  have formula : ∀ {S : Scheme.{u}}
      (g : S ⟶ ((MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E)).left)
      (s : S ⟶ U)
      (hs : g ≫ ((MorphismProperty.Over.forget _ _ U).obj
        ((totalSpaceScheme U).obj E)).hom = s),
      totalSpaceFreeHomEquiv I
        (Over.mk (g ≫ ((MorphismProperty.Over.forget _ _ U).obj
          ((totalSpaceScheme U).obj E)).hom))
        (Over.homMk g rfl ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)) =
      totalSpaceFreeHomEquiv I (Over.mk s)
        (Over.homMk g hs ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)) := by
    intro S g s hs
    subst hs
    rfl
  refine ⟨fun {S} g => totalSpaceFreeHomEquiv I
      (Over.mk (g ≫ ((MorphismProperty.Over.forget _ _ U).obj
        ((totalSpaceScheme U).obj E)).hom))
      ((Over.homMk g rfl : Over.mk (g ≫ ((MorphismProperty.Over.forget _ _ U).obj
          ((totalSpaceScheme U).obj E)).hom) ⟶
        (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E)) ≫
        (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)), ?_, ?_, ?_⟩
  · intro S S' f g
    have hcomp : (Over.homMk (f ≫ g) rfl :
          Over.mk ((f ≫ g) ≫ ((MorphismProperty.Over.forget _ _ U).obj
            ((totalSpaceScheme U).obj E)).hom) ⟶
          (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E)) ≫
        (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom) =
        Over.homMk f (Category.assoc f g _).symm ≫
          ((Over.homMk g rfl : Over.mk (g ≫ ((MorphismProperty.Over.forget _ _ U).obj
              ((totalSpaceScheme U).obj E)).hom) ⟶
            (MorphismProperty.Over.forget _ _ U).obj ((totalSpaceScheme U).obj E)) ≫
            (MorphismProperty.Over.forget _ _ U).map
              ((totalSpaceScheme U).map e.hom)) := by
      rw [← Category.assoc]
      congr 1
    dsimp only
    rw [hcomp, totalSpaceFreeHomEquiv_comp]
    rfl
  · intro S s x
    let t0 := (totalSpaceFreeHomEquiv I (Over.mk s)).symm x
    let g0 := t0.left ≫ (((totalSpaceScheme U).map e.inv).left)
    have hg0proj : g0 ≫ ((MorphismProperty.Over.forget _ _ U).obj
        ((totalSpaceScheme U).obj E)).hom = s := by
      have hw := ((totalSpaceScheme U).map e.inv).w
      calc g0 ≫ ((MorphismProperty.Over.forget _ _ U).obj
              ((totalSpaceScheme U).obj E)).hom
          = t0.left ≫ (((totalSpaceScheme U).map e.inv).left ≫
              ((MorphismProperty.Over.forget _ _ U).obj
                ((totalSpaceScheme U).obj E)).hom) := Category.assoc _ _ _
        _ = t0.left ≫ ((MorphismProperty.Over.forget _ _ U).obj
              ((totalSpaceScheme U).obj (FiniteLocallyFreeSheaf.free U I))).hom :=
            congrArg (t0.left ≫ ·) hw
        _ = s := t0.w
    have hg0coord : totalSpaceFreeHomEquiv I
        (Over.mk (g0 ≫ ((MorphismProperty.Over.forget _ _ U).obj
          ((totalSpaceScheme U).obj E)).hom))
        (Over.homMk g0 rfl ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)) = x := by
      refine (formula g0 s hg0proj).trans ?_
      have hmapid : ((totalSpaceScheme U).map e.inv).left ≫
          ((totalSpaceScheme U).map e.hom).left = 𝟙 _ := by
        have h2 : (totalSpaceScheme U).map e.inv ≫ (totalSpaceScheme U).map e.hom = 𝟙 _ := by
          rw [← Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
        show ((totalSpaceScheme U).map e.inv ≫ (totalSpaceScheme U).map e.hom).left = 𝟙 _
        rw [h2]
        rfl
      have hψ : Over.homMk g0 hg0proj ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom) = t0 := by
        apply Over.OverMorphism.ext
        show g0 ≫ (((totalSpaceScheme U).map e.hom).left) = t0.left
        calc g0 ≫ (((totalSpaceScheme U).map e.hom).left)
            = t0.left ≫ (((totalSpaceScheme U).map e.inv).left ≫
                (((totalSpaceScheme U).map e.hom).left)) := Category.assoc _ _ _
          _ = t0.left := (congrArg (fun y => t0.left ≫ y) hmapid).trans (Category.comp_id _)
      exact (congrArg (totalSpaceFreeHomEquiv I (Over.mk s)) hψ).trans
        (Equiv.apply_symm_apply _ _)
    refine ⟨g0, ⟨hg0proj, hg0coord⟩, ?_⟩
    intro g hg
    have hψg : totalSpaceFreeHomEquiv I (Over.mk s)
        (Over.homMk g hg.1 ≫ (MorphismProperty.Over.forget _ _ U).map
          ((totalSpaceScheme U).map e.hom)) = x := (formula g s hg.1).symm.trans hg.2
    have hEq : Over.homMk g hg.1 ≫ (MorphismProperty.Over.forget _ _ U).map
        ((totalSpaceScheme U).map e.hom) = t0 := by
      apply (totalSpaceFreeHomEquiv I (Over.mk s)).injective
      rw [hψg]
      exact (Equiv.apply_symm_apply _ _).symm
    have hψ : Over.homMk g hg.1 = t0 ≫ (MorphismProperty.Over.forget _ _ U).map
        ((totalSpaceScheme U).map e.inv) := by
      calc Over.homMk g hg.1
          = (Over.homMk g hg.1 ≫ (MorphismProperty.Over.forget _ _ U).map
              ((totalSpaceScheme U).map e.hom)) ≫
            (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.inv) := by
            rw [Category.assoc, ← Functor.map_comp, ← Functor.map_comp, e.hom_inv_id,
              CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
        _ = t0 ≫ (MorphismProperty.Over.forget _ _ U).map
              ((totalSpaceScheme U).map e.inv) := congrArg (· ≫ _) hEq
    have hleft := congrArg Over.Hom.left hψ
    exact hleft
  · intro T φ
    have hf := formula φ.left T.hom φ.w
    exact hf.trans (congrArg (fun ψ => totalSpaceFreeHomEquiv I T
      (ψ ≫ (MorphismProperty.Over.forget _ _ U).map ((totalSpaceScheme U).map e.hom)))
      (Over.OverMorphism.ext rfl))

/-- **Linear coordinates.** Over a chart `u` on which the bundle `E` is trivialized, the sections of
`E` at a test point over `u` are families of functions, compatibly with addition, with multiplication by
functions, with restriction and with the maps to the total space. -/
theorem exists_section_coordinates (E : StackFiniteLocallyFreeModule X)
    (u : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor) {I : Type u} [Fintype I]
    (e : E.pullback u ≅ FiniteLocallyFreeSheaf.free u.base I) :
    ∃ κ : ∀ {x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (_ : x ⟶ u),
        E.carrier.val.presheaf.obj (op x) ≃+ (I → Γ(x.base, ⊤)),
      (∀ {x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u) (r : Γ(x.base, ⊤))
        (s : E.carrier.val.obj (op x)),
        κ a ((show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
          X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x) from r) • s) = r • κ a s) ∧
      (∀ {x' x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (f : x' ⟶ x) (a : x ⟶ u)
        (s : E.carrier.val.presheaf.obj (op x)),
        κ (f ≫ a) (E.carrier.val.presheaf.map f.op s) = (Scheme.Hom.appTop f.base) ∘ κ a s) ∧
      ∀ {x : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x ⟶ u)
        (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
          ((totalSpaceScheme u.base).obj (E.pullback u))),
        κ a (bundleChartSection E a φ) = totalSpaceFreeHomEquiv I (Over.mk a.base)
          (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map ((totalSpaceScheme u.base).map e.hom)) := by
  classical
  have hlast : ∀ {x0 : Pseudofunctor.CoGrothendieck X.toSchPseudofunctor} (a : x0 ⟶ u)
      (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ u.base).obj
        ((totalSpaceScheme u.base).obj (E.pullback u))),
      FiniteLocallyFreeSheaf.unitHomFreeEquiv x0.base I
        (((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
              (bundleChartSection E a φ))
          ≫ (Scheme.Modules.pullback a.base).map e.hom.hom)
          ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)
      = totalSpaceFreeHomEquiv I (Over.mk a.base)
          (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map
            ((totalSpaceScheme u.base).map e.hom)) := by
    intro x0 a φ
    have hφ : (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)).symm
        ((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
          (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
            (bundleChartSection E a φ))) = φ :=
      (bundleChartSection_eq_iff E a φ _).1 rfl
    have h2 : (Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
          (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
            (bundleChartSection E a φ))
        = totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ := by
      have h3 := congrArg (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)) hφ
      exact (Equiv.apply_symm_apply (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base))
        ((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
          (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
            (bundleChartSection E a φ)))).symm.trans h3
    rw [h2]
    have hcomp : totalSpaceHomEquiv (E.pullback u) (Over.mk a.base) φ ≫
        (Scheme.Modules.pullback a.base).map e.hom.hom =
      totalSpaceHomEquiv (FiniteLocallyFreeSheaf.free u.base I) (Over.mk a.base)
        (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map
          ((totalSpaceScheme u.base).map e.hom)) :=
      (totalSpaceHomEquiv_comp_map e.hom (Over.mk a.base) φ).symm
    rw [hcomp]
    have htr := congrFun (congrArg DFunLike.coe
      (totalSpaceHomEquiv_trans_pullbackFreeSectionsEquiv I (Over.mk a.base)))
      (φ ≫ (MorphismProperty.Over.forget _ _ u.base).map
        ((totalSpaceScheme u.base).map e.hom))
    rw [← htr]
    exact (pullbackFreeSectionsEquiv_eq_unitHomFreeEquiv (Over.mk a.base) _).symm
  refine ⟨fun {x0} a => {
    toFun := fun s => FiniteLocallyFreeSheaf.unitHomFreeEquiv x0.base I
      (((Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
          (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)
        ≫ (Scheme.Modules.pullback a.base).map e.hom.hom)
        ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)
    invFun := fun v => ((E.pullbackIso u).inv.app (op (Over.mk a))).hom
      ((Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj))
        (((FiniteLocallyFreeSheaf.unitHomFreeEquiv x0.base I).symm v
          ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).inv)
          ≫ (Scheme.Modules.pullback a.base).map e.inv.hom))
    left_inv := ?_
    right_inv := ?_
    map_add' := ?_ }, ?_, ?_, ?_⟩
  · intro s
    have hinv : (((E.pullbackIso u).inv.app (op (Over.mk a))).hom
        (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)) = s := by
      have h1 := congrArg (fun k => k.app (op (Over.mk a))) (E.pullbackIso u).hom_inv_id
      exact ConcreteCategory.congr_hom h1 s
    have hmapid : (Scheme.Modules.pullback a.base).map e.hom.hom ≫
        (Scheme.Modules.pullback a.base).map e.inv.hom = 𝟙 _ := by
      rw [← Functor.map_comp]
      have hh : e.hom.hom ≫ e.inv.hom = 𝟙 ((E.pullback u).obj) :=
        congrArg (fun φ : E.pullback u ⟶ E.pullback u => φ.hom) e.hom_inv_id
      rw [hh, CategoryTheory.Functor.map_id]
    dsimp only
    simp only [AddEquiv.symm_apply_apply, Category.assoc, Iso.hom_inv_id_assoc]
    rw [hmapid, Category.comp_id, Equiv.apply_symm_apply]
    exact hinv
  · intro v
    have hmapid : (Scheme.Modules.pullback a.base).map e.inv.hom ≫
        (Scheme.Modules.pullback a.base).map e.hom.hom = 𝟙 _ := by
      rw [← Functor.map_comp]
      have hh : e.inv.hom ≫ e.hom.hom = 𝟙 ((FiniteLocallyFreeSheaf.free u.base I).obj) :=
        congrArg (fun φ : FiniteLocallyFreeSheaf.free u.base I ⟶
          FiniteLocallyFreeSheaf.free u.base I => φ.hom) e.inv_hom_id
      rw [hh, CategoryTheory.Functor.map_id]
    have hinv : ∀ z, ((E.pullbackIso u).hom.app (op (Over.mk a))).hom
        (((E.pullbackIso u).inv.app (op (Over.mk a))).hom z) = z := by
      intro z
      have h1 := congrArg (fun k => k.app (op (Over.mk a))) (E.pullbackIso u).inv_hom_id
      exact ConcreteCategory.congr_hom h1 z
    have hmapidassoc : (Scheme.Modules.pullback a.base).map e.inv.hom ≫
        (Scheme.Modules.pullback a.base).map e.hom.hom ≫
          (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom =
        (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom := by
      rw [← Category.assoc, hmapid, Category.id_comp]
    dsimp only
    rw [hinv, Equiv.symm_apply_apply]
    simp only [Category.assoc, hmapidassoc, Iso.inv_hom_id]
    exact AddEquiv.apply_symm_apply _ _
  · intro s t
    have hA : ((E.pullbackIso u).hom.app (op (Over.mk a))).hom (s + t) =
        ((E.pullbackIso u).hom.app (op (Over.mk a))).hom s +
          ((E.pullbackIso u).hom.app (op (Over.mk a))).hom t :=
      map_add _ _ _
    have hUadd : ∀ (N : x0.base.Modules) (p q : Γ(N, ⊤)),
        (Scheme.Modules.unitHomEquivTop N).symm (p + q) =
          (Scheme.Modules.unitHomEquivTop N).symm p +
            (Scheme.Modules.unitHomEquivTop N).symm q := by
      intro N p q
      refine (Equiv.symm_apply_eq _).2 ?_
      refine Eq.trans ?_ (Scheme.Modules.unitHomEquivTop_apply N _).symm
      exact congrArg₂ (· + ·)
        (((Scheme.Modules.unitHomEquivTop N).apply_symm_apply p).symm.trans
          (Scheme.Modules.unitHomEquivTop_apply N _))
        (((Scheme.Modules.unitHomEquivTop N).apply_symm_apply q).symm.trans
          (Scheme.Modules.unitHomEquivTop_apply N _))
    rw [hA, hUadd, Preadditive.add_comp, Preadditive.add_comp]
    exact map_add _ _ _
  · intro x0 a r s
    have hAsmul : ((E.pullbackIso u).hom.app (op (Over.mk a))).hom
        ((show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
          X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x0) from r) • s)
      = r • (show Γ(((Scheme.Modules.pullback a.base).obj (E.pullback u).obj), ⊤)
          from ((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) :=
      map_smul _ _ _
    have hUsmul : ∀ (N : x0.base.Modules) (r' : Γ(x0.base, ⊤)) (t : Γ(N, ⊤)),
        (Scheme.Modules.unitHomEquivTop N).symm (r' • t) =
          (Scheme.Modules.unitHomEquivTop N).symm t ≫
            Scheme.Modules.globalSectionsSmul N r' := by
      intro N r' t
      apply (Scheme.Modules.unitHomEquivTop N).injective
      rw [Equiv.apply_symm_apply, Scheme.Modules.unitHomEquivTop_comp,
        Equiv.apply_symm_apply, Scheme.Modules.globalSectionsSmul_app_top_apply]
    show FiniteLocallyFreeSheaf.unitHomFreeEquiv x0.base I
        (((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom
              ((show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf
                X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x0) from r) • s))
          ≫ (Scheme.Modules.pullback a.base).map e.hom.hom)
          ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom) =
      r • FiniteLocallyFreeSheaf.unitHomFreeEquiv x0.base I
        (((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)
          ≫ (Scheme.Modules.pullback a.base).map e.hom.hom)
          ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)
    rw [hAsmul, hUsmul,
      ← FiniteLocallyFreeSheaf.unitHomFreeEquiv_globalSectionsSmul_comp]
    congr 1
    calc (((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          Scheme.Modules.globalSectionsSmul
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj) r) ≫
        (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
        (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom
        = ((((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
          Scheme.Modules.globalSectionsSmul _ r) ≫
          (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom) :=
        congrArg (· ≫ _) ((Category.assoc _ _ _).trans
          ((congrArg _ (Scheme.Modules.globalSectionsSmul_naturality _ r)).trans
            (Category.assoc _ _ _).symm))
      _ = (((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
          (Scheme.Modules.globalSectionsSmul _ r ≫
            (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)) :=
        Category.assoc _ _ _
      _ = (((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
          ((SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom ≫
            Scheme.Modules.globalSectionsSmul _ r)) :=
        congrArg _ (Scheme.Modules.globalSectionsSmul_naturality _ r)
      _ = ((((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
          (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom) ≫
          Scheme.Modules.globalSectionsSmul _ r) :=
        (Category.assoc _ _ _).symm
      _ = Scheme.Modules.globalSectionsSmul (𝟙_ x0.base.Modules) r ≫
          ((((Scheme.Modules.unitHomEquivTop
              ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s) ≫
          (Scheme.Modules.pullback a.base).map e.hom.hom) ≫
          (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)) :=
        (Scheme.Modules.globalSectionsSmul_naturality _ r).symm
  · intro x' x f a s
    let φa := (totalSpaceHomEquiv (E.pullback u) (Over.mk a.base)).symm
      ((Scheme.Modules.unitHomEquivTop
          ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
        (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s))
    have hs_eq : s = bundleChartSection E a φa :=
      ((bundleChartSection_eq_iff E a φa s).2 rfl).symm
    have hmap : E.carrier.val.presheaf.map f.op (bundleChartSection E a φa) =
        bundleChartSection E (f ≫ a)
          ((Over.homMk f.base rfl : Over.mk (f ≫ a).base ⟶ Over.mk a.base) ≫ φa) :=
      map_bundleChartSection E f a φa
    show FiniteLocallyFreeSheaf.unitHomFreeEquiv x'.base I
        (((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback (f ≫ a).base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk (f ≫ a)))).hom
              (E.carrier.val.presheaf.map f.op s))
          ≫ (Scheme.Modules.pullback (f ≫ a).base).map e.hom.hom)
          ≫ (SheafOfModules.pullbackObjFreeIso (f ≫ a).base.toRingCatSheafHom I).hom) =
      (Scheme.Hom.appTop f.base) ∘ FiniteLocallyFreeSheaf.unitHomFreeEquiv x.base I
        (((Scheme.Modules.unitHomEquivTop
            ((Scheme.Modules.pullback a.base).obj (E.pullback u).obj)).symm
            (((E.pullbackIso u).hom.app (op (Over.mk a))).hom s)
          ≫ (Scheme.Modules.pullback a.base).map e.hom.hom)
          ≫ (SheafOfModules.pullbackObjFreeIso a.base.toRingCatSheafHom I).hom)
    rw [hs_eq, hmap, hlast, hlast a φa, Category.assoc]
    exact totalSpaceFreeHomEquiv_comp I _ _
  · intro x0 a φ
    exact hlast a φ

end HodgeAtoms.Stack
