module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardSourceConjugate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_transport.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.global_unit_mul.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scaled_mul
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

set_option backward.isDefEq.respectTransparency false in
/-- Conjugation preserves the unit and multiplication coherence. -/
theorem conjugate_unitMul
    (hum₂ : normalGlobalScalarUnitMulCoherence B Lm V₂ r₂ d₂) :
    normalGlobalScalarUnitMulCoherence B Lm V₁ r₁
      (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂) := by
  rw [normalGlobalScalarUnitMulCoherence_iff]
  have hum₂' := (normalGlobalScalarUnitMulCoherence_iff B Lm V₂ r₂ d₂).mp hum₂
  refine And.intro (fun z => ?_) (fun z s t => ?_)
  · obtain ⟨h1₂, heq₂⟩ := hum₂'.1 z
    have h1₁ : r₁ z 1 = 1 := by
      rw [hResα z 1, h1₂]
      exact map_one (O.obj.map (α.hom.app z).base.op).hom
    refine ⟨h1₁, ?_⟩
    have hg1 : (1 : O.obj.obj (op (V₁.obj z).base)) =
        O.obj.map (α.hom.app z).base.op 1 :=
      (map_one (O.obj.map (α.hom.app z).base.op).hom).symm
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z 1) (r₁ z 1) (hResα z 1)) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z 1) (r₁ z 1) (hResα z 1)
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) 1 1 hg1
    have key1 : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z 1) (r₁ z 1) (hResα z 1)) ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₁) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) =
        eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
            (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₂) ≫
          inv (normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) := by
      rw [IsIso.inv_comp_eq, scaledFrom_congr Lm (α.hom.app z) h1₂ h1₁ (hResα z 1) hg1]
      simp [CategoryTheory.Category.assoc]
    have hso := normalPicardScaledArrowFrom_one Lm (α.hom.app z)
    have hSI1 : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) =
        (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
            ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
          inv (α.hom.app z) := by
      have htmp : (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) =
          normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1 ≫
            ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
              inv (α.hom.app z)) := by
        calc (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber)
            = (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) ≫
              ((α.hom.app z) ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarOne (V₂.obj z).base).inv.app (V₂.obj z).fiber)) ≫
              ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                inv (α.hom.app z)) := by
              simp only [CategoryTheory.Category.assoc]
              rw [← CategoryTheory.Category.assoc
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarOne (V₂.obj z).base).inv.app (V₂.obj z).fiber))
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber)) (inv (α.hom.app z)),
                ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id_app,
                CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp, IsIso.hom_inv_id,
                CategoryTheory.Category.comp_id]
          _ = (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber) ≫
              (((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                    ((Lm.scalarOne (V₁.obj z).base).inv.app (V₁.obj z).fiber) ≫
                  normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1) ≫
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                    ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                  inv (α.hom.app z))) := by
              rw [hso]
          _ = normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1 ≫
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                    ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                  inv (α.hom.app z)) := by
              rw [CategoryTheory.Category.assoc
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarOne (V₁.obj z).base).inv.app (V₁.obj z).fiber))
                (normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1)
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                    ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                  inv (α.hom.app z))]
              rw [← CategoryTheory.Category.assoc
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber))
                ((Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarOne (V₁.obj z).base).inv.app (V₁.obj z).fiber))
                (normalPicardScaledArrowFrom Lm (α.hom.app z) 1 1 hg1 ≫
                  (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                    ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber) ≫
                  inv (α.hom.app z)),
                ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app,
                CategoryTheory.Functor.map_id, CategoryTheory.Category.id_comp]
      rw [IsIso.inv_comp_eq]
      exact htmp
    have : IsIso (α.hom.app z) := (α.app z).isIso_hom
    calc V₁.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
            ((B.unitIso z.base).hom.app z.fiber)) ≫
          (conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z 1).hom ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₁) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber)
        = (α.hom.app z) ≫
            ((V₂.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.unitIso z.base).hom.app z.fiber))) ≫
              (((d₂ z 1).hom ≫
                eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
                  (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₂) ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                  ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber)) ≫
                inv (α.hom.app z))) := by
          simp only [conjugateCmp, Iso.trans_hom, Iso.symm_hom, CategoryTheory.Category.assoc,
            Functor.comp_obj]
          erw [← CategoryTheory.Category.assoc
              (V₁.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.unitIso z.base).hom.app z.fiber)))
              (α.hom.app ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).obj
                ((B.action.app ⟨op z.base⟩).toFunctor.obj
                  ((HodgeAtoms.Cones.scalarSectionOnTest ρ pY z.base 1).obj z.fiber))))
              ((d₂ z 1).hom ≫
                inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z 1) (r₁ z 1) (hResα z 1)) ≫
                eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
                  (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₁) ≫
                (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
                  ((Lm.scalarOne (V₁.obj z).base).hom.app (V₁.obj z).fiber)),
            ← CategoryTheory.Category.assoc (α.hom.app z) _ _,
            ← α.hom.naturality ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
              ((B.unitIso z.base).hom.app z.fiber)), key1, hSI1]
          simp only [CategoryTheory.Category.assoc]
          rfl
      _ = (α.hom.app z) ≫
            (((V₂.map ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
                ((B.unitIso z.base).hom.app z.fiber)) ≫
              (d₂ z 1).hom ≫
              eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
                (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) h1₂) ≫
              (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
                ((Lm.scalarOne (V₂.obj z).base).hom.app (V₂.obj z).fiber)) ≫
                inv (α.hom.app z))) :=
          congrArg₂ (· ≫ ·) rfl (CategoryTheory.Category.assoc _ _ _).symm
      _ = (α.hom.app z) ≫ (𝟙 _ ≫ inv (α.hom.app z)) :=
          congrArg₂ (· ≫ ·) rfl (congrArg₂ (· ≫ ·) heq₂ rfl)
      _ = (α.hom.app z) ≫ inv (α.hom.app z) :=
          congrArg₂ (· ≫ ·) rfl (CategoryTheory.Category.id_comp _)
      _ = 𝟙 (V₁.obj z) := by
          rw [IsIso.hom_inv_id]
  · obtain ⟨hm₂, hRes₂, heq₂⟩ := hum₂'.2 z s t
    have hm₁ : r₁ z (s * t) = r₁ z s * r₁ z t := by
      rw [hResα z (s * t), hResα z s, hResα z t, hm₂]
      exact map_mul (O.obj.map (α.hom.app z).base.op).hom (r₂ z s) (r₂ z t)
    have hgMul : r₁ z s * r₁ z t =
        O.obj.map (α.hom.app z).base.op (r₂ z s * r₂ z t) := by
      rw [map_mul, ← hResα z s, ← hResα z t]
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t)) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z t) (r₁ z t) (hResα z t)
    have h2 : (α.inv.app z).base ≫ (α.hom.app z).base = 𝟙 (V₂.obj z).base :=
      congrArg (fun φ => φ.base) (α.app z).inv_hom_id
    have h3s : O.obj.map (α.inv.app z).base.op (r₁ z s) = r₂ z s := by
      rw [hResα z s]
      simp only [← O.obj.map_comp_apply]
      show O.obj.map ((α.inv.app z).base ≫ (α.hom.app z).base).op (r₂ z s) = r₂ z s
      rw [h2]
      exact O.obj.map_id_apply _ _
    have hFbase : (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
          (hResα z t)).base = (α.hom.app z).base := by
      rw [normalPicardScaledArrowFrom_eq]
    have hinvbase : (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
          (hResα z t))).base = (α.inv.app z).base := by
      have h1 : (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
              (hResα z t))).base ≫ (α.hom.app z).base = 𝟙 (V₂.obj z).base :=
        (congrArg (fun b => (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
            (hResα z t))).base ≫ b) hFbase).symm.trans
          (congrArg (fun φ => φ.base)
            (IsIso.inv_hom_id (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
              (hResα z t))))
      have : IsIso (α.hom.app z).base :=
        (Pseudofunctor.CoGrothendieck.forget Pm).mapIso (α.app z) |>.isIso_hom
      exact (cancel_mono (α.hom.app z).base).mp (h1.trans h2.symm)
    have hg'F : r₁ z s = O.obj.map (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t)
        (r₁ z t) (hResα z t)).base.op (r₂ z s) := by
      rw [hFbase]
      exact hResα z s
    have hg : r₂ z s = O.obj.map
        (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t))).base.op
        (r₁ z s) := by
      rw [hinvbase]
      exact h3s.symm
    have hbase1 : ((conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z t).hom).base =
        (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base ≫ (d₂ z t).hom.base ≫
          (inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t)
            (hResα z t))).base := by
      simp [conjugateCmp, normalPicardScaledArrowFrom_eq]
    have hRes₁ : r₁ ⟨z.base, (B.m z.base t).obj z.fiber⟩ s =
        O.obj.map ((conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z t).hom).base.op (r₁ z s) :=
      calc r₁ ⟨z.base, (B.m z.base t).obj z.fiber⟩ s
          = O.obj.map (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base.op
              (r₂ ⟨z.base, (B.m z.base t).obj z.fiber⟩ s) := hResα ⟨z.base, (B.m z.base t).obj z.fiber⟩ s
        _ = O.obj.map (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base.op
              (O.obj.map (d₂ z t).hom.base.op (r₂ z s)) := by rw [hRes₂]
        _ = O.obj.map (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base.op
              (O.obj.map (d₂ z t).hom.base.op
                (O.obj.map (α.inv.app z).base.op (r₁ z s))) := by rw [h3s]
        _ = O.obj.map ((conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂ z t).hom).base.op (r₁ z s) := by
            rw [hbase1, hinvbase]
            exact ((O.obj.map_comp_apply
              ((α.inv.app z).base.op ≫ (d₂ z t).hom.base.op)
              (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base.op (r₁ z s)).trans
                (congrArg (fun u => O.obj.map
                    (α.hom.app ⟨z.base, (B.m z.base t).obj z.fiber⟩).base.op u)
                  (O.obj.map_comp_apply (α.inv.app z).base.op (d₂ z t).hom.base.op (r₁ z s)))).symm
    refine ⟨hm₁, hRes₁, ?_⟩
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (s * t)) (r₁ z (s * t))
        (hResα z (s * t))) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z (s * t)) (r₁ z (s * t)) (hResα z (s * t))
    let : IsIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z s * r₂ z t)
        (r₁ z s * r₁ z t) hgMul) :=
      normalPicardScaledArrowFrom_isIso Lm (α.app z) (r₂ z s * r₂ z t) (r₁ z s * r₁ z t) hgMul
    let : IsIso (normalPicardScaledArrowFrom Lm
        (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t))
        (r₂ z s) (r₁ z s) hg'F) :=
      normalPicardScaledArrowFrom_isIso Lm
        (asIso (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t)))
        (r₂ z s) (r₁ z s) hg'F
    have key : inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z (s * t)) (r₁ z (s * t))
          (hResα z (s * t))) ≫
          eqToHom (congrArg (fun a => (⟨(V₁.obj z).base, (Lm.scalar (V₁.obj z).base a).obj
            (V₁.obj z).fiber⟩ : Pm.CoGrothendieck)) hm₁) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarMul (V₁.obj z).base (r₁ z s) (r₁ z t)).hom.app (V₁.obj z).fiber) =
        eqToHom (congrArg (fun a => (⟨(V₂.obj z).base, (Lm.scalar (V₂.obj z).base a).obj
            (V₂.obj z).fiber⟩ : Pm.CoGrothendieck)) hm₂) ≫
          inv (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z s * r₂ z t)
            (r₁ z s * r₁ z t) hgMul) ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarMul (V₁.obj z).base (r₁ z s) (r₁ z t)).hom.app (V₁.obj z).fiber) := by
      rw [IsIso.inv_comp_eq, scaledFrom_congr Lm (α.hom.app z) hm₂ hm₁ (hResα z (s * t)) hgMul]
      simp [CategoryTheory.Category.assoc]
    have hcomm : (Pseudofunctor.CoGrothendieck.ι Pm (V₁.obj z).base).map
            ((Lm.scalarMul (V₁.obj z).base (r₁ z s) (r₁ z t)).hom.app (V₁.obj z).fiber) ≫
          normalPicardScaledArrowFrom Lm
            (normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t))
            (r₂ z s) (r₁ z s) hg'F =
        normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z s * r₂ z t) (r₁ z s * r₁ z t) hgMul ≫
          (Pseudofunctor.CoGrothendieck.ι Pm (V₂.obj z).base).map
            ((Lm.scalarMul (V₂.obj z).base (r₂ z s) (r₂ z t)).hom.app (V₂.obj z).fiber) := by
      obtain ⟨hm', hr', hmulα⟩ := normalPicardScaledArrowFrom_mul Lm (α.hom.app z)
        (r₂ z s) (r₂ z t) (r₁ z s) (r₁ z t) (hResα z s) (hResα z t)
      exact hmulα.symm
    let zt : W.toSchPseudofunctor.CoGrothendieck := ⟨z.base, (B.m z.base t).obj z.fiber⟩
    let ft := normalPicardScaledArrowFrom Lm (α.hom.app z) (r₂ z t) (r₁ z t) (hResα z t)
    let fst' := normalPicardScaledArrowFrom Lm ft (r₂ z s) (r₁ z s) hg'F
    let fs := normalPicardScaledArrowFrom Lm (α.hom.app zt) (r₂ zt s) (r₁ zt s) (hResα zt s)
    let d₁ := conjugateCmp B Lm V₁ V₂ α r₁ r₂ hResα d₂
    let : IsIso fs := normalPicardScaledArrowFrom_isIso Lm (α.app zt) _ _ (hResα zt s)
    have sq : (d₁ z t).hom ≫ ft = α.hom.app zt ≫ (d₂ z t).hom := by
      simp only [d₁, conjugateCmp, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
      erw [IsIso.inv_hom_id, Category.comp_id]
      rfl
    have hr : r₁ zt s = O.obj.map (α.hom.app zt ≫ (d₂ z t).hom).base.op (r₂ z s) :=
      (hResα zt s).trans ((congrArg (fun v => O.obj.map (α.hom.app zt).base.op v)
        hRes₂).trans (O.obj.map_comp_apply (d₂ z t).hom.base.op (α.hom.app zt).base.op _).symm)
    have hr' : r₁ zt s = O.obj.map ((d₁ z t).hom ≫ ft).base.op (r₂ z s) := by rw [sq]; exact hr
    have square : normalPicardScaledArrowFrom Lm (d₁ z t).hom (r₁ z s) (r₁ zt s) hRes₁ ≫ fst' =
        fs ≫ normalPicardScaledArrowFrom Lm (d₂ z t).hom (r₂ z s) (r₂ zt s) hRes₂ := by
      refine (normalPicardScaledArrowFrom_comp Lm _ _ _ _ _ hg'F hRes₁ hr').symm.trans
        (Eq.trans ?_ (normalPicardScaledArrowFrom_comp Lm _ _ _ _ _ hRes₂ (hResα zt s) hr))
      congr 1
    have hs : inv fs ≫ normalPicardScaledArrowFrom Lm (d₁ z t).hom (r₁ z s) (r₁ zt s) hRes₁ ≫ fst' =
        normalPicardScaledArrowFrom Lm (d₂ z t).hom (r₂ z s) (r₂ zt s) hRes₂ := by
      rw [square, IsIso.inv_hom_id_assoc]
    apply (cancel_mono fst').mp
    have hm := α.hom.naturality ((Pseudofunctor.CoGrothendieck.ι W.toSchPseudofunctor z.base).map
      ((B.assocIso z.base s t).hom.app z.fiber))
    simp only [conjugateCmp, Iso.trans_hom, Iso.symm_hom, asIso_inv, Category.assoc]
    erw [reassoc_of% key, hcomm, IsIso.inv_hom_id_assoc, heq₂, hs, reassoc_of% hm]
    rfl

end CotangentLocal
end HodgeAtoms.Stack
