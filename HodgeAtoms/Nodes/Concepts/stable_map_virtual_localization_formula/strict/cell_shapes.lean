module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.fixed_component_restricted_linearization.coherent_cells
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.bicategory_square_cells
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.fixing_cell_laws

/-!
# The unit law and the law of the third face in two arrangements

The laws of a pasted cell are written with all equality cells on one side, or with one equality cell
on each side.
-/

public section

open CategoryTheory
open scoped Bicategory

namespace HodgeAtoms

universe w v u

variable {𝔇 : Type u} [Bicategory.{w, v} 𝔇] {F F' X X' : 𝔇} {i : F ⟶ X} {h : F' ⟶ X'}
  {pr q : F' ⟶ F} {smul : F' ⟶ F} {prX actX : X' ⟶ X}
  (hpr : pr = q) (hsm : smul = q)
  (before₀ : q ≫ i ≅ h ≫ prX) (after₀ : q ≫ i ≅ h ≫ actX)

/-- The unit law for a cell and for its translate along equalities of the source maps. -/
theorem pasted_unit_shape {uF : F ⟶ F'} {uX : X ⟶ X'} (cu : uF ≫ h ≅ i ≫ uX) {s : X ⟶ X}
    (ηp : uX ≫ prX ≅ s) (ηa : uX ≫ actX ≅ s)
    (law : bicategoryPaste before₀ cu ≪≫ Bicategory.whiskerLeftIso i ηp =
      bicategoryPaste after₀ cu ≪≫ Bicategory.whiskerLeftIso i ηa)
    (e : (uF ≫ pr) ≫ i = (uF ≫ smul) ≫ i) :
    bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ before₀) cu ≪≫
        Bicategory.whiskerLeftIso i ηp =
      eqToIso e ≪≫ bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫ after₀) cu ≪≫
        Bicategory.whiskerLeftIso i ηa := by
  subst hpr hsm
  simp only [eqToIso_refl, Iso.refl_trans]
  exact law

/-- The law of the third face follows from the first two in one arrangement if it does in the
other. -/
theorem pasted_mul_shape {Q Q' : 𝔇} {mF bF rF : Q ⟶ F'} {mX bX rX : Q' ⟶ X'} {J : Q ⟶ Q'}
    (cm : mF ≫ h ≅ J ≫ mX) (cb : bF ≫ h ≅ J ≫ bX) (cr : rF ≫ h ≅ J ≫ rX)
    (ηmp : mX ≫ prX ≅ rX ≫ prX) (ηrb : rX ≫ actX ≅ bX ≫ prX) (ηbm : bX ≫ actX ≅ mX ≫ actX)
    (law : ∀ (h₁ : (rF ≫ q) ≫ i = (mF ≫ q) ≫ i) (h₂ : (rF ≫ q) ≫ i = (bF ≫ q) ≫ i)
      (h₃ : (bF ≫ q) ≫ i = (mF ≫ q) ≫ i),
      eqToIso h₁ ≪≫ bicategoryPaste before₀ cm ≪≫ Bicategory.whiskerLeftIso J ηmp =
        bicategoryPaste before₀ cr →
      eqToIso h₂ ≪≫ bicategoryPaste before₀ cb ≪≫ Bicategory.whiskerLeftIso J ηrb.symm =
        bicategoryPaste after₀ cr →
      eqToIso h₃ ≪≫ bicategoryPaste after₀ cm ≪≫ Bicategory.whiskerLeftIso J ηbm.symm =
        bicategoryPaste after₀ cb)
    (e₁ : (mF ≫ pr) ≫ i = (rF ≫ pr) ≫ i) (e₂ : (rF ≫ smul) ≫ i = (bF ≫ pr) ≫ i)
    (e₃ : (bF ≫ smul) ≫ i = (mF ≫ smul) ≫ i)
    (first : bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ before₀) cm ≪≫
        Bicategory.whiskerLeftIso J ηmp =
      eqToIso e₁ ≪≫ bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ before₀) cr)
    (second : bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫ after₀) cr ≪≫
        Bicategory.whiskerLeftIso J ηrb =
      eqToIso e₂ ≪≫ bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hpr) ≪≫ before₀) cb) :
    bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫ after₀) cb ≪≫
        Bicategory.whiskerLeftIso J ηbm =
      eqToIso e₃ ≪≫ bicategoryPaste (eqToIso (congrArg (fun k => k ≫ i) hsm) ≪≫ after₀) cm := by
  have move : ∀ {a b c d : Q ⟶ X} (A : a ≅ b) (W : b ≅ c) (E : a ≅ d) (D : d ≅ c),
      A ≪≫ W = E ≪≫ D → E.symm ≪≫ A ≪≫ W = D := by
    intro a b c d A W E D k
    rw [k, Iso.symm_self_id_assoc]
  subst hpr hsm
  simp only [eqToIso_refl, Iso.refl_trans] at first second ⊢
  have l₁ := move _ _ _ _ first
  have k := law e₁.symm e₂ e₃ l₁ ?_
  · rw [← k, Iso.trans_assoc, Iso.trans_assoc]
    refine congrArg (fun z => eqToIso e₃ ≪≫ z) ?_
    refine (congrArg (fun z => bicategoryPaste after₀ cm ≪≫ z)
      (Iso.symm_self_id (Bicategory.whiskerLeftIso J ηbm))).trans ?_
    exact Iso.trans_refl _
  · have hA : bicategoryPaste after₀ cr = (eqToIso e₂ ≪≫ bicategoryPaste before₀ cb) ≪≫
        (Bicategory.whiskerLeftIso J ηrb).symm := by
      rw [← second, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
    refine Eq.trans ?_ ((Iso.trans_assoc (eqToIso e₂) (bicategoryPaste before₀ cb)
      (Bicategory.whiskerLeftIso J ηrb).symm).symm.trans hA.symm)
    rfl

end HodgeAtoms
