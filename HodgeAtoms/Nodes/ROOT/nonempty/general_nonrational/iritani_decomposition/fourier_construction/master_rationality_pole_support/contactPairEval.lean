module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contactPairPull
public import TauCeti.AlgebraicGeometry.LineBundle.Dual
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.CategoryTheory.Monoidal.Closed.Functor

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open Scheme.Modules MonoidalCategory Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped MonoidalCategory

namespace HodgeAtoms

universe u v u' v'
section
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type u'} [Category.{v'} D] [MonoidalCategory D] {A B : C}

theorem contactPairPull_hom (F : C ⥤ D) [F.Monoidal] (e : 𝟙_ C ≅ A ⊗ B) :
    (contactPairPull F e).hom = ε F ≫ F.map e.hom ≫ δ F A B := by
  simpa only [CategoryTheory.Functor.map_id, tensorHom_id, id_whiskerRight, Category.comp_id] using
    contactPairPull_map F e (𝟙 A) (𝟙 B)

theorem contactPairPull_inv (F : C ⥤ D) [F.Monoidal] (e : 𝟙_ C ≅ A ⊗ B) :
    (contactPairPull F e).inv = μ F A B ≫ F.map e.inv ≫ η F := by
  rw [← cancel_epi (contactPairPull F e).hom, Iso.hom_inv_id, contactPairPull_hom]
  simp only [Category.assoc, δ_μ_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, ε_η]
end

variable {X Y : Scheme.{u}}

def contactPairEval (L : InvertibleSheaf X) : 𝟙_ X.Modules ≅ L.dual.obj ⊗ L.obj :=
  ((β_ L.dual.obj L.obj) ≪≫ L.evaluationDualIso).symm

set_option backward.isDefEq.respectTransparency false in
theorem contactPairEval_map (L : InvertibleSheaf X) (f : Y ⟶ X) :
    let F := pullback f
    let d := F.map (eqToHom L.dual_obj) ≫
      (F.ihomComparison L.obj).app (𝟙_ X.Modules) ≫
      (ihom (F.obj L.obj)).map (pullbackObjUnitIso f).hom
    (contactPairPull F (contactPairEval L)).inv =
      (β_ (F.obj L.dual.obj) (F.obj L.obj)).hom ≫
        F.obj L.obj ◁ d ≫ (ihom.ev (F.obj L.obj)).app (𝟙_ Y.Modules) := by
  intro F d
  have he : L.evaluationDualIso.hom =
      L.obj ◁ (eqToHom L.dual_obj) ≫ (ihom.ev L.obj).app (𝟙_ X.Modules) := by
    rw [InvertibleSheaf.evaluationDualIso_hom, InvertibleSheaf.evaluationDualIsoSheaf_hom,
      whiskerLeft_eqToHom]
    rfl
  rw [contactPairPull_inv]
  simp only [contactPairEval, Iso.symm_inv, Iso.trans_hom, he, Functor.map_comp, Category.assoc]
  rw [Functor.LaxBraided.braided_assoc]
  have hn := (ihom.ev (F.obj L.obj)).naturality (pullbackObjUnitIso f).hom
  change F.obj L.obj ◁ (ihom (F.obj L.obj)).map (pullbackObjUnitIso f).hom ≫
    (ihom.ev (F.obj L.obj)).app (𝟙_ Y.Modules) =
    (ihom.ev (F.obj L.obj)).app (F.obj (𝟙_ X.Modules)) ≫ (pullbackObjUnitIso f).hom at hn
  simp only [d, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hn, Functor.ihomComparison_ev_assoc, ← μ_natural_right_assoc]
  erw [pullback_η f]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem contactPairEval_dual (L : InvertibleSheaf X) (a q : Y ⟶ X)
    (i : (pullback a).obj L.obj ≅ (pullback q).obj L.obj)
    (j : (pullback a).obj L.dual.obj ≅ (pullback q).obj L.dual.obj)
    (h :
      let d (f : Y ⟶ X) := (pullback f).map (eqToHom L.dual_obj) ≫
        ((pullback f).ihomComparison L.obj).app (𝟙_ X.Modules) ≫
        (ihom ((pullback f).obj L.obj)).map (pullbackObjUnitIso f).hom
      d a ≫ (MonoidalClosed.pre i.inv).app (𝟙_ Y.Modules) = j.hom ≫ d q) :
    (contactPairPull (pullback a) (contactPairEval L)).hom ≫ (j.hom ⊗ₘ i.hom) =
      (contactPairPull (pullback q) (contactPairEval L)).hom := by
  apply (cancel_mono (contactPairPull (pullback q) (contactPairEval L)).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, ← Iso.eq_inv_comp, Category.comp_id]
  rw [contactPairEval_map, contactPairEval_map, BraidedCategory.braiding_naturality_assoc]
  let d (f : Y ⟶ X) := (pullback f).map (eqToHom L.dual_obj) ≫
    ((pullback f).ihomComparison L.obj).app (𝟙_ X.Modules) ≫
    (ihom ((pullback f).obj L.obj)).map (pullbackObjUnitIso f).hom
  change d a ≫ _ = j.hom ≫ d q at h
  rw [tensorHom_def_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h,
    MonoidalCategory.whiskerLeft_comp_assoc, MonoidalClosed.id_tensor_pre_app_comp_ev,
    ← whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id,
    id_whiskerRight, Category.id_comp]

end HodgeAtoms
