module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.CoverLifting

public section

open CategoryTheory Opposite

namespace HodgeAtoms

universe u₁ u₂ v₁ v₂ w

set_option backward.isDefEq.respectTransparency false in
/-- For an equivalence of sites with an isomorphism of ring sheaves `φ`, the ring map in the
inverse direction built from the adjunction unit and `φ⁻¹` is an isomorphism satisfying the two
compatibilities needed to push modules back and forth. -/
@[blueprint "siteEquivInverseRingMap_spec"]
theorem siteEquivInverseRingMap_spec
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
    {R : Sheaf J RingCat.{w}} {S : Sheaf K RingCat.{w}}
    (e : D ≌ C)
    [e.functor.IsContinuous K J] [e.inverse.IsContinuous J K]
    (φ : S ⟶ (e.functor.sheafPushforwardContinuous RingCat.{w} K J).obj R)
    [IsIso φ]
    (ψ : R ⟶ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).obj S)
    (hψ : ψ = (e.toAdjunction.sheafPushforwardContinuous (E := RingCat.{w}) K J).unit.app R ≫
      (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).map (inv φ)) :
    Functor.whiskerRight (NatTrans.op e.counit) R.obj =
        ψ.hom ≫ e.inverse.op.whiskerLeft φ.hom ∧
      φ.hom ≫ e.functor.op.whiskerLeft ψ.hom ≫
          Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj ∧
      IsIso ψ := by
  subst hψ
  let adj := e.toAdjunction
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{w}) K J
  have H₁ : Functor.whiskerRight (NatTrans.op e.counit) R.obj =
      (shAdj.unit.app R ≫ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).map (inv φ)).hom ≫
        e.inverse.op.whiskerLeft φ.hom := by
    ext U : 2
    simp [shAdj, adj, Adjunction.sheafPushforwardContinuous_unit_app_hom_app]
  have H₂ : φ.hom ≫ e.functor.op.whiskerLeft
        (shAdj.unit.app R ≫ (e.inverse.sheafPushforwardContinuous RingCat.{w} J K).map (inv φ)).hom ≫
      Functor.whiskerRight (NatTrans.op e.unit) S.obj = 𝟙 S.obj := by
    ext U : 2
    have hn := (inv φ).hom.naturality
    simp only [ObjectProperty.hom_inv, NatIso.isIso_inv_app, IsIso.eq_inv_comp] at hn
    have htri : e.functor.map (e.unit.app (Opposite.unop U)) ≫
        adj.counit.app (e.functor.obj (Opposite.unop U)) = 𝟙 _ :=
      adj.left_triangle_components _
    simp [shAdj, ← hn, ← Functor.map_comp_assoc, ← op_comp, htri]
  refine ⟨H₁, H₂, ?_⟩
  have hunit : IsIso (shAdj.unit.app R) := by
    have : IsIso ((sheafToPresheaf J RingCat.{w}).map (shAdj.unit.app R)) := by
      refine (NatTrans.isIso_iff_isIso_app _).mpr fun W => ?_
      change IsIso (R.obj.map (e.counitIso.hom.app W.unop).op)
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf J RingCat.{w})
  infer_instance

end HodgeAtoms
