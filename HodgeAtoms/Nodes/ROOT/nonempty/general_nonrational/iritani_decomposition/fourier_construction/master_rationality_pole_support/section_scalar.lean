module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section

/-!
# Global-function scalar action on sections of Cartesian finite locally free modules

For a `StackFiniteLocallyFreeModule L` on a stack `Z` and a test point `y`, we define the
global-function scalar action `gammaSmul'` on `L.carrier.val.obj (op y)` and the section
`sectionOfUnitHom' L y s` attached to a morphism `s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj`.
We prove that `sectionOfUnitHom'` intertwines `globalSectionsSmul` with `gammaSmul'`, produces
a nonzero section from a trivialization over a field, and transforms by `gammaSmul' L r` under
any vertical endomorphism `α : y ⟶ y` whose transition isomorphism is multiplication by `r`.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti TauCeti.AlgebraicGeometry
open scoped MonoidalCategory

namespace HodgeAtoms.Stack

universe u

/-- Scalar action by `Γ(a.base, ⊤)` on `L.carrier.val.obj (op a)`. -/
def gammaSmul' {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {a : Z.toSchPseudofunctor.CoGrothendieck}
    (r : Γ(a.base, ⊤)) (s : L.carrier.val.obj (op a)) : L.carrier.val.obj (op a) :=
  (show (TauCeti.SheafOfModules.ringCatSheaf
    (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op a) from r) • s

/-- Unfolding equation for `gammaSmul'`. -/
theorem gammaSmul'_def {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    {a : Z.toSchPseudofunctor.CoGrothendieck}
    (r : Γ(a.base, ⊤)) (s : L.carrier.val.obj (op a)) :
    gammaSmul' L r s =
      (show (TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op a)
        from r) • s := by
  rfl

/-- Section of `L` at `y` corresponding to a morphism
`s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj`. -/
def sectionOfUnitHom' {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    L.carrier.val.obj (op y) :=
  (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
    (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ s))

/-- Unfolding equation for `sectionOfUnitHom'`. -/
theorem sectionOfUnitHom'_def {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    sectionOfUnitHom' L y s =
      (L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
        (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
          (Scheme.Modules.unitHomEquivTop _ s)) := by
  rfl

/-- `sectionOfUnitHom'` sends `globalSectionsSmul r ≫ s` to
`gammaSmul' L r (sectionOfUnitHom' L y s)`. -/
theorem sectionOfUnitHom'_smul {Z : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule Z)
    (y : Z.toSchPseudofunctor.CoGrothendieck) (r : Γ(y.base, ⊤))
    (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    sectionOfUnitHom' L y (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s) =
      gammaSmul' L r (sectionOfUnitHom' L y s) := by
  have hunit_appTop :
      ((Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r).val.app (op ⊤))
        (1 : Γ(y.base, ⊤)) = r := by
    have h := ConcreteCategory.congr_hom
      (Scheme.Modules.globalSectionsSmul_app (𝟙_ y.base.Modules) r ⊤) (1 : Γ(y.base, ⊤))
    refine h.trans ?_
    have hle : (⊤ : y.base.Opens).leTop = 𝟙 (⊤ : y.base.Opens) := rfl
    have hmap : y.base.presheaf.map (⊤ : y.base.Opens).leTop.op r = r := by
      rw [hle, op_id, y.base.presheaf.map_id]
      rfl
    rw [hmap]
    exact mul_one r
  have hunit : Scheme.Modules.unitHomEquivTop (L.pullback y).obj
        (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s) =
      r • Scheme.Modules.unitHomEquivTop (L.pullback y).obj s := by
    have hL := Scheme.Modules.unitHomEquivTop_apply (L.pullback y).obj
      (Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s)
    have hR := Scheme.Modules.unitHomEquivTop_apply (L.pullback y).obj s
    have hcomp :
        ((Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s).val.app (op ⊤))
          (1 : Γ(y.base, ⊤)) =
        (s.val.app (op ⊤))
          (((Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r).val.app (op ⊤))
            (1 : Γ(y.base, ⊤))) := rfl
    have hm := (s.val.app (op ⊤)).hom.map_smul r (1 : Γ(y.base, ⊤))
    have hr1 : r • (show ((𝟙_ y.base.Modules).val.obj (op ⊤)) from (1 : Γ(y.base, ⊤))) = r :=
      mul_one r
    have hm' : (s.val.app (op ⊤)) r = r • (s.val.app (op ⊤)) (1 : Γ(y.base, ⊤)) :=
      (congrArg (s.val.app (op ⊤)) hr1.symm).trans hm
    exact hL.trans (hcomp.trans ((congrArg (s.val.app (op ⊤)) hunit_appTop).trans
      (hm'.trans (congrArg (r • ·) hR.symm))))
  have h1 := (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)).hom.map_smul
    r (Scheme.Modules.unitHomEquivTop (L.pullback y).obj s)
  have h2 := ((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))).hom.map_smul
    (show (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y) from r)
    (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop (L.pullback y).obj s))
  exact (congrArg ((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y))))
    ((congrArg (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤))
      hunit).trans h1)).trans h2

/-- `sectionOfUnitHom'` of an isomorphism over `Spec F` (field `F`) is nonzero. -/
theorem sectionOfUnitHom'_ne_zero_of_iso {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) {F : Type u} [Field F]
    (y : Z.toSchPseudofunctor.CoGrothendieck) (hy : y.base = Spec (CommRingCat.of F))
    (e : 𝟙_ y.base.Modules ≅ (L.pullback y).obj) :
    sectionOfUnitHom' L y e.hom ≠ 0 := by
  intro hzero
  have h0 : Scheme.Modules.unitHomEquivTop (L.pullback y).obj e.hom = 0 := by
    have h1 : ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) (sectionOfUnitHom' L y e.hom) = 0 :=
      (congrArg ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))) hzero).trans
        (map_zero ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y)))).hom)
    have hinv : ∀ x, ((L.pullbackIso y).hom.app (op (Over.mk (𝟙 y))))
        (((L.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))) x) = x :=
      fun x => congrArg (fun α => α.app (op (Over.mk (𝟙 y))) x) (L.pullbackIso y).inv_hom_id
    have h1' : (((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤))
        (Scheme.Modules.unitHomEquivTop (L.pullback y).obj e.hom) = 0 :=
      (hinv _).symm.trans h1
    have h2 : (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤))
        ((((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤))
          (Scheme.Modules.unitHomEquivTop (L.pullback y).obj e.hom)) = 0 :=
      (congrArg (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤)) h1').trans
        (map_zero (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤)).hom)
    have hinv2 : ∀ x, (((Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj).val.app (op ⊤))
        ((((Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj).val.app (op ⊤)) x) = x :=
      fun x => congrArg (fun α => α.val.app (op ⊤) x)
        ((Scheme.Modules.pullbackId y.base).inv_hom_id_app (L.pullback y).obj)
    exact (hinv2 _).symm.trans h2
  have he_zero : e.hom = 0 := by
    apply (Scheme.Modules.unitHomEquivTop (L.pullback y).obj).injective
    exact h0.trans (Scheme.Modules.unitHomEquivTop_zero (M := (L.pullback y).obj)).symm
  have hid_zero : (𝟙 (𝟙_ y.base.Modules) : 𝟙_ y.base.Modules ⟶ 𝟙_ y.base.Modules) = 0 := by
    rw [← e.hom_inv_id, he_zero, Limits.zero_comp]
  have h10 : (1 : Γ(y.base, ⊤)) = 0 :=
    congrArg
      (fun m : 𝟙_ y.base.Modules ⟶ 𝟙_ y.base.Modules => (m.val.app (op ⊤)) (1 : Γ(y.base, ⊤)))
      hid_zero
  have hnt : Nontrivial Γ(y.base, ⊤) := by
    rw [hy]
    exact (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  exact zero_ne_one h10.symm

/-- `L.carrier.val.map f.op` is semilinear with respect to `f.base.appTop.hom`. -/
theorem carrier_map_gammaSmul_id {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) {y' y : Z.toSchPseudofunctor.CoGrothendieck}
    (f : y' ⟶ y)
    (r : Γ(y.base, ⊤)) (r' : Γ(y'.base, ⊤)) (hr : f.base.appTop.hom r = r')
    (s : L.carrier.val.obj (op y)) :
    L.carrier.val.map f.op (gammaSmul' L r s) = gammaSmul' L r' (L.carrier.val.map f.op s) := by
  have hsmul := L.carrier.val.map_smul f.op
    (show (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf Z.toSchPseudofunctor Z.isGroupoid)).obj.obj (op y) from r) s
  refine hsmul.trans ?_
  change gammaSmul' L (f.base.appTop.hom r) (L.carrier.val.map f.op s) = _
  rw [hr]

/-- Action of a vertical morphism `α : y ⟶ y` with `α.base = 𝟙 y.base` on
`sectionOfUnitHom' L y s` when `stackFiniteLocallyFree_trans L α` is multiplication by `r`. -/
theorem carrier_map_sectionOfUnitHom_of_trans_smul {Z : StackInGroupoids.{u}}
    (L : StackFiniteLocallyFreeModule Z) {y : Z.toSchPseudofunctor.CoGrothendieck}
    (α : y ⟶ y) (hα : α.base = 𝟙 y.base) (r : Γ(y.base, ⊤))
    (htrans : eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.base (L.pullback y)).symm ≫
        (stackFiniteLocallyFree_trans L α).hom.hom =
      (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj ≫
        (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
        Scheme.Modules.globalSectionsSmul (L.pullback y).obj r)
    (s : 𝟙_ y.base.Modules ⟶ (L.pullback y).obj) :
    L.carrier.val.map α.op (sectionOfUnitHom' L y s) = gammaSmul' L r (sectionOfUnitHom' L y s) := by
  have hmap := stackFiniteLocallyFree_carrier_map_unitHom L α s
  change L.carrier.val.map α.op (sectionOfUnitHom' L y s) =
    sectionOfUnitHom' L y ((Scheme.Modules.pullbackObjUnitIso α.base).inv ≫
      (Scheme.Modules.pullback α.base).map s ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj α.base (L.pullback y)).symm ≫
      (stackFiniteLocallyFree_trans L α).hom.hom) at hmap
  rw [hmap, htrans]
  have hpb_unit : (Scheme.Modules.pullbackObjUnitIso α.base).inv =
      (Scheme.Modules.pullbackId y.base).inv.app (𝟙_ y.base.Modules) ≫
        (Scheme.Modules.pullbackCongr hα).inv.app (𝟙_ y.base.Modules) := by
    have hcongr : ∀ {X : Scheme.{u}} {f : X ⟶ X} (hf : f = 𝟙 X),
        (Scheme.Modules.pullbackObjUnitIso f).inv =
          (Scheme.Modules.pullbackId X).inv.app (𝟙_ X.Modules) ≫
            (Scheme.Modules.pullbackCongr hf).inv.app (𝟙_ X.Modules) := by
      intro X f hf
      subst hf
      have hc : Scheme.Modules.pullbackCongr (rfl : 𝟙 X = 𝟙 X) = Iso.refl _ := by
        apply Iso.ext; simp [Scheme.Modules.pullbackCongr]
      rw [hc, Iso.refl_inv, NatTrans.id_app, Category.comp_id]
      rw [← cancel_mono (Scheme.Modules.pullbackObjUnitIso (𝟙 X)).hom, Iso.inv_hom_id,
        Scheme.Modules.pullbackObjUnitIso_id]
      exact ((Scheme.Modules.pullbackId X).inv_hom_id_app (𝟙_ X.Modules)).symm
    exact hcongr hα
  have hnat_congr := (Scheme.Modules.pullbackCongr hα).inv.naturality s
  have hnat_id := (Scheme.Modules.pullbackId y.base).inv.naturality s
  have hsimp : (Scheme.Modules.pullbackObjUnitIso α.base).inv ≫
      (Scheme.Modules.pullback α.base).map s ≫
      (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj ≫
      (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
      Scheme.Modules.globalSectionsSmul (L.pullback y).obj r =
      Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s := by
    calc (Scheme.Modules.pullbackObjUnitIso α.base).inv ≫
          (Scheme.Modules.pullback α.base).map s ≫
          (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj ≫
          (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
          Scheme.Modules.globalSectionsSmul (L.pullback y).obj r
        = ((Scheme.Modules.pullbackId y.base).inv.app (𝟙_ y.base.Modules) ≫
            ((Scheme.Modules.pullbackCongr hα).inv.app (𝟙_ y.base.Modules) ≫
              (Scheme.Modules.pullback α.base).map s)) ≫
            (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj ≫
            (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
            Scheme.Modules.globalSectionsSmul (L.pullback y).obj r := by
          rw [hpb_unit]; simp only [Category.assoc]
      _ = ((Scheme.Modules.pullbackId y.base).inv.app (𝟙_ y.base.Modules) ≫
            (Scheme.Modules.pullback (𝟙 y.base)).map s) ≫
            ((Scheme.Modules.pullbackCongr hα).inv.app (L.pullback y).obj ≫
              (Scheme.Modules.pullbackCongr hα).hom.app (L.pullback y).obj) ≫
            (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
            Scheme.Modules.globalSectionsSmul (L.pullback y).obj r := by
          rw [← hnat_congr]; simp only [Category.assoc]
      _ = (s ≫ (Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj) ≫
            (Scheme.Modules.pullbackId y.base).hom.app (L.pullback y).obj ≫
            Scheme.Modules.globalSectionsSmul (L.pullback y).obj r := by
          rw [(Scheme.Modules.pullbackCongr hα).inv_hom_id_app, Category.id_comp]
          have hni : (Scheme.Modules.pullbackId y.base).inv.app (𝟙_ y.base.Modules) ≫
              (Scheme.Modules.pullback (𝟙 y.base)).map s =
              s ≫ (Scheme.Modules.pullbackId y.base).inv.app (L.pullback y).obj := by
            simpa only [Functor.id_map] using hnat_id.symm
          rw [hni]
      _ = s ≫ Scheme.Modules.globalSectionsSmul (L.pullback y).obj r := by
          rw [Category.assoc, ← Category.assoc ((Scheme.Modules.pullbackId y.base).inv.app _),
            (Scheme.Modules.pullbackId y.base).inv_hom_id_app, Category.id_comp]
      _ = Scheme.Modules.globalSectionsSmul (𝟙_ y.base.Modules) r ≫ s :=
          (Scheme.Modules.globalSectionsSmul_naturality s r).symm
  rw [hsimp]
  exact sectionOfUnitHom'_smul L y r s

end HodgeAtoms.Stack
