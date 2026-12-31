module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardUnitSection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.small_triangles_model
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cg_hom_comp_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.iota_map_comp_cg_hom

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck (map ι)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack
namespace CotangentLocal

universe u

variable {Base : Scheme.{u}} {Y W X : StackInGroupoids.{u}}
  {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
  {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}
  (B : HodgeAtoms.Cones.PointedContractingA1Action Y W ρ pY)
  {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{1}}
  {Pm : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
  (Lm : StructureSheafLinearPicardStack J O Pm)
  (V₁ V₂ : W.toSchPseudofunctor.CoGrothendieck ⥤ Pm.CoGrothendieck)
  (α : V₁ ≅ V₂)
  (r₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₁.obj w).base))
  (r₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, Γ(w.base, ⊤) →
    O.obj.obj (op (V₂.obj w).base))
  (hResα : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    r₁ w t = O.obj.map (α.hom.app w).base.op (r₂ w t))
  (d₂ : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    let y := V₂.obj w
    V₂.obj ⟨w.base, (B.m w.base t).obj w.fiber⟩ ≅
      ⟨y.base, (Lm.scalar y.base (r₂ w t)).obj y.fiber⟩)
  (d0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    let y := V₂.obj w
    letI := Lm.monoidal y.base
    V₂.obj ((map B.zeroSection).obj ((map ρ).obj w)) ≅ ⟨y.base, 𝟙_ (Pm.obj ⟨op y.base⟩)⟩)
  (h0₁ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, r₁ w 0 = 0)
  (h0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck, r₂ w 0 = 0)


variable (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
  (E : X.toSchPseudofunctor.CoGrothendieck ⥤ C)
  (R_D : C ⥤ Pm.CoGrothendieck)
  (δ₂ : map B.zeroSection ⋙ V₂ ≅ map u ⋙ E ⋙ R_D)
  (b₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (V₂.obj w).base ≅ E.obj ((map u).obj ((map ρ).obj w)))
  (hb₂ : ∀ (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)),
    (d₂ w t).hom.base ≫ (b₂ w).hom =
      (b₂ ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))))
  (hb0₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    (d0₂ w).hom.base ≫ (b₂ w).hom =
      (b₂ ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (((B.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.app ((map ρ).obj w).fiber)))))


set_option backward.isDefEq.respectTransparency false in
theorem conjugateZeroCmp_hom (w : W.toSchPseudofunctor.CoGrothendieck) :
    letI := Lm.monoidal
    letI := (Lm.restrictionMonoidal : ∀ {a b : LocallyDiscrete Cᵒᵖ} (g : a ⟶ b),
      (Pm.map g).toFunctor.Monoidal)
    (conjugateZeroCmp B Lm V₁ V₂ α r₁ d0₂ h0₁ w).hom =
      α.hom.app ((map B.zeroSection).obj ((map ρ).obj w)) ≫ (d0₂ w).hom ≫
      (⟨(α.inv.app w).base, Functor.LaxMonoidal.ε (Pm.map (α.inv.app w).base.op.toLoc).toFunctor⟩ :
        (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj w).base).obj (𝟙_ (Pm.obj ⟨op (V₂.obj w).base⟩)) ⟶
        (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj w).base).obj (𝟙_ (Pm.obj ⟨op (V₁.obj w).base⟩))) := by
  let f := (α.app w).symm.hom
  have h0 := (map_zero (O.obj.map f.base.op).hom).symm
  have h := scaledFrom_congr Lm f (h0₁ w) (rfl : (0 : O.obj.obj (op (V₂.obj w).base)) = 0)
    (h0.trans (congrArg (fun s => O.obj.map f.base.op s) (h0₁ w).symm)) h0
  simp only [conjugateZeroCmp, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, eqToIso.hom]
  erw [h]
  simp only [Category.assoc, eqToHom_refl, Category.id_comp]
  erw [← Category.assoc (eqToHom _) (eqToHom _), eqToHom_trans, eqToHom_refl, Category.id_comp]
  erw [normalPicardScaledArrowFrom_zero Lm f, ← Category.assoc
    ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj w).base).map _), ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]
  rfl

include hb₂ in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation preserves the projection base equation. -/
theorem conjugate_base (w : W.toSchPseudofunctor.CoGrothendieck) (t : Γ(w.base, ⊤)) :
    ((conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ w t).hom).base ≫
        (conjugateBaseIso V₁ V₂ α u E b₂ w).hom =
      (conjugateBaseIso V₁ V₂ α u E b₂
        ⟨w.base, (B.m w.base t).obj w.fiber⟩).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (HodgeAtoms.Cones.scalarOverAt ρ pY B.action B.action_over w.base t w.fiber))) := by
  let f := normalPicardScaledArrowFrom Lm (α.hom.app w) (r₂ w t) (r₁ w t) (hResα w t)
  let : IsIso f := normalPicardScaledArrowFrom_isIso Lm (α.app w) _ _ (hResα w t)
  have hf : f.base = (α.hom.app w).base := by unfold f; rw [normalPicardScaledArrowFrom_eq]
  have hi : (inv f).base ≫ (α.hom.app w).base = 𝟙 _ := by
    rw [← hf]
    exact congrArg (fun g => g.base) (IsIso.inv_hom_id f)
  change ((α.hom.app _).base ≫ (d₂ w t).hom.base ≫ (inv f).base) ≫
    (α.hom.app w).base ≫ (b₂ w).hom = (_ ≫ _) ≫ _
  simp only [Category.assoc]
  erw [← Category.assoc (inv f).base, hi, Category.id_comp, hb₂]
  rfl

include hb0₂ in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugation preserves the zero base equation. -/
theorem conjugate_base_zero (w : W.toSchPseudofunctor.CoGrothendieck) :
    ((conjugateZeroCmp B Lm V₁ V₂ α r₁ d0₂ h0₁ w).hom).base ≫
        (conjugateBaseIso V₁ V₂ α u E b₂ w).hom =
      (conjugateBaseIso V₁ V₂ α u E b₂
        ((map B.zeroSection).obj ((map ρ).obj w))).hom ≫
        E.map ((Pseudofunctor.CoGrothendieck.ι X.toSchPseudofunctor w.base).map
          (((u.app ⟨op w.base⟩).toFunctor).map
            (((B.zeroSection_over.hom.as.app ⟨op w.base⟩).toNatTrans.app ((map ρ).obj w).fiber)))) := by
  rw [conjugateZeroCmp_hom]
  have hi : (α.inv.app w).base ≫ (α.hom.app w).base = 𝟙 _ :=
    congrArg (fun g => g.base) (α.app w).inv_hom_id
  simp only [conjugateBaseIso, Iso.trans_hom, Functor.mapIso_hom]
  change ((α.hom.app _).base ≫ (d0₂ w).hom.base ≫ (α.inv.app w).base) ≫
    (α.hom.app w).base ≫ (b₂ w).hom = (_ ≫ _) ≫ _
  simp only [Category.assoc]
  erw [← Category.assoc (α.inv.app w).base, hi, Category.id_comp, hb0₂]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation preserves the zero comparison equation against δ. -/
theorem conjugate_heq (hR : IsPicardUnitSection Lm R_D) (heq₂ : ∀ w : W.toSchPseudofunctor.CoGrothendieck,
    HEq (d0₂ w).hom (δ₂.hom.app ((map ρ).obj w) ≫ R_D.map (b₂ w).inv))
    (w : W.toSchPseudofunctor.CoGrothendieck) :
    HEq (conjugateZeroCmp B Lm V₁ V₂ α r₁ d0₂ h0₁ w).hom
      ((conjugateδ B V₁ V₂ α u E R_D δ₂).hom.app ((map ρ).obj w) ≫
        R_D.map (conjugateBaseIso V₁ V₂ α u E b₂ w).inv) := by
  have post : ∀ {a b c c' d d' : Pm.CoGrothendieck} (i : a ⟶ b)
      {j : b ⟶ c} {j' : b ⟶ c'} {k : c ⟶ d} {k' : c' ⟶ d'},
      c = c' → d = d' → HEq j j' → HEq k k' → HEq (i ≫ j ≫ k) (i ≫ j' ≫ k') := by
    intro a b c c' d d' i j j' k k' hc hd hj hk
    subst c' d'
    rw [eq_of_heq hj, eq_of_heq hk]
  rw [conjugateZeroCmp_hom]
  simp only [conjugateδ, conjugateBaseIso, Iso.trans_inv, Functor.mapIso_inv, Iso.trans_hom,
    NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.map_comp, Category.assoc]
  erw [← Category.assoc (δ₂.hom.app _)]
  exact post _ (hR.obj (V₂.obj w).base).symm (hR.obj (V₁.obj w).base).symm (heq₂ w) (hR.map (α.inv.app w).base).symm

end CotangentLocal
end HodgeAtoms.Stack
