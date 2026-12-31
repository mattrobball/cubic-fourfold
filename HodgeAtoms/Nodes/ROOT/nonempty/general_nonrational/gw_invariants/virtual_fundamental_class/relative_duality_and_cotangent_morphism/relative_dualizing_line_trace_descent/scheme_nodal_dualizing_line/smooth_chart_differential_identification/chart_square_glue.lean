module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Pullback along `v`, composition with the identity and the two transports
along equal morphisms compose to the pullback of the identity isomorphism. -/
@[blueprint "HodgeAtoms.pullbackComp_id_transport"]
theorem pullbackComp_id_transport {Z W : Scheme.{u}} (v u' : Z ⟶ W) (M : W.Modules)
    (h₁ : u' = v ≫ 𝟙 W) (h₂ : v = u') :
    ((Scheme.Modules.pullbackComp v (𝟙 W)).app M).hom ≫
        ((Scheme.Modules.pullbackCongr h₁).app M).inv ≫
        ((Scheme.Modules.pullbackCongr h₂).app M).inv =
      (Scheme.Modules.pullback v).map ((Scheme.Modules.pullbackId W).hom.app M) := by
  subst h₂
  have hc : ∀ {a b : Z ⟶ W} (h : a = b),
      ((Scheme.Modules.pullbackCongr h).app M).inv = eqToHom (by rw [h]) := by
    intro a b h
    subst h
    simp [Scheme.Modules.pullbackCongr]
  have h := NatTrans.congr_app (Scheme.Modules.pseudofunctor_left_unitality v) M
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.leftUnitor_hom_app,
    Category.comp_id, eqToHom_app] at h
  refine (congrArg₂ (fun a b => ((Scheme.Modules.pullbackComp v (𝟙 W)).app M).hom ≫ a ≫ b)
    (hc h₁) (hc (rfl : v = v))).trans ?_
  have h' := (Iso.inv_comp_eq ((Scheme.Modules.pullbackComp v (𝟙 W)).app M)).1 h
  exact h'.symm

/-- Two determinant formulas with a common target compose to the third. -/
@[blueprint "HodgeAtoms.chart_square_glue"]
theorem chart_square_glue {C : Type*} [Category C] {X X1 X2 X3 Y Z W Q V : C}
    (θ : X ≅ Y) (b : X1 ≅ X) (a : X2 ≅ X1) (aff : X2 ≅ Y) (t : X3 ≅ X2)
    (lam : X3 ≅ Z) (d : Z ≅ W) (β : Y ≅ W) (c : X ⟶ X3)
    (sI : Y ⟶ Q) (sA : X3 ⟶ Q) (om : Q ≅ V) (kI : W ⟶ V) (kA : Z ⟶ V)
    (hθ : θ = b.symm ≪≫ a.symm ≪≫ aff)
    (haff : aff = (t.symm ≪≫ lam) ≪≫ d ≪≫ β.symm)
    (hI : sI ≫ om.hom = β.hom ≫ kI) (hd : d.hom ≫ kI = kA)
    (hc : b.inv ≫ a.inv ≫ t.inv = c) (hA : sA ≫ om.hom = lam.hom ≫ kA) :
    θ.hom ≫ sI = c ≫ sA := by
  have h1 := congrArg Iso.hom hθ
  have h2 := congrArg Iso.hom haff
  simp only [Iso.trans_hom, Iso.symm_hom] at h1 h2
  rw [← cancel_mono om.hom, Category.assoc, Category.assoc, hI, hA, h1, h2, ← hc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hd]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The determinant formula composition for two comparisons over one affine
presentation, with the pullback transports cancelled. -/
@[blueprint "HodgeAtoms.chart_square_glue_pullback"]
theorem chart_square_glue_pullback {Z W : Scheme.{u}} (v u' : Z ⟶ W) (M : W.Modules)
    (h₁ : u' = v ≫ 𝟙 W) (h₂ : v = u') {Y T R Q V : Z.Modules}
    (θ : (Scheme.Modules.pullback v).obj ((Scheme.Modules.pullback (𝟙 W)).obj M) ≅ Y)
    (aff : (Scheme.Modules.pullback u').obj M ≅ Y)
    (lam : (Scheme.Modules.pullback v).obj M ≅ T) (d : T ≅ R) (β : Y ≅ R)
    (sI : Y ⟶ Q) (sA : (Scheme.Modules.pullback v).obj M ⟶ Q) (om : Q ≅ V)
    (kI : R ⟶ V) (kA : T ⟶ V)
    (hθ : θ = ((Scheme.Modules.pullbackComp v (𝟙 W)).app M).symm.symm ≪≫
      ((Scheme.Modules.pullbackCongr h₁).app M).symm ≪≫ aff)
    (haff : aff = (((Scheme.Modules.pullbackCongr h₂).app M).symm ≪≫ lam) ≪≫ d ≪≫ β.symm)
    (hI : sI ≫ om.hom = β.hom ≫ kI) (hd : d.hom ≫ kI = kA)
    (hA : sA ≫ om.hom = lam.hom ≫ kA) :
    θ.hom ≫ sI =
      (Scheme.Modules.pullback v).map ((Scheme.Modules.pullbackId W).hom.app M) ≫ sA :=
  chart_square_glue θ ((Scheme.Modules.pullbackComp v (𝟙 W)).app M).symm
    ((Scheme.Modules.pullbackCongr h₁).app M) aff ((Scheme.Modules.pullbackCongr h₂).app M)
    lam d β _ sI sA om kI kA hθ haff hI hd (pullbackComp_id_transport v u' M h₁ h₂) hA

end HodgeAtoms
