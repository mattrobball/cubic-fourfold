module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

public import HodgeAtoms.Nodes.«def».stack_layer.cogrothendieck_map_iso
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_squares
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map

public noncomputable section
open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open CategoryTheory Bicategory Opposite Limits
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.CoGrothendieck (ι forget cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc w

variable {C : Type uc} [Category.{vc} C]
  {R : Cᵒᵖ ⥤ CommRingCat.{w}}
  {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
  {P Q : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
  {J : GrothendieckTopology X.CoGrothendieck}
  {hR : Presheaf.IsSheaf J ((forget X).op ⋙ R)}
  (LP : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ P)
  (LQ : StructureSheafLinearPicardStack J ⟨(forget X).op ⋙ R, hR⟩ Q)
  (F : PicardStackMorphism P Q
    (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
    (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
    (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f))

set_option quotPrecheck false

set_option hygiene false in
local notation "D(" P ")" =>
  TauCeti.Stack.twoFiberProduct.{w+1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "F₀(" c ")" => (F.toStrongTrans.app ⟨op c⟩).toFunctor
local notation "γ(" L ")" => nativeScalarAction L
local notation "z(" L ")" => scalarZeroSection L


variable (K : PicardStackScalarCompatibility LP LQ F)

set_option backward.isDefEq.respectTransparency false in
theorem normalPostMulFibre (U : C) (a : (D(P)).obj ⟨op U⟩) (s : R.obj (op U)) :
    let V := (⟨op U⟩ : LocallyDiscrete Cᵒᵖ)
    let S := (scalarDomainMorphism (R := R) F.toStrongTrans).app V
    let T := (totalStackMorphism F.toStrongTrans).app V
    let A := (nativeScalarAction LQ).app V
    let β := ((totalStackEquivariance LP LQ F K).hom.as.app V).toNatTrans
    let q :
      (TauCeti.Stack.twoFiberProduct.{w+1,w,vc,uc} (scalarProdSnd R X)
        (TauCeti.Stack.twoFiberProduct.snd.{w+1,w,vc,uc} (scalarProdSnd R X) (totalStackProj P) ≫
          totalStackProj P)).obj V := ⟨(Discrete.mk s, a.snd.base), a, Iso.refl _⟩
    let b := S.toFunctor.obj a
    let z := ((scalarIterate (nativeScalarAction LP)).app V).toFunctor.obj q
    let y := ((scalarMultiply (R := R) (P := P)).app V).toFunctor.obj q
    T.toFunctor.map (nativeScalarMulIsoApp LP V q).hom ≫ β.app z ≫
        A.toFunctor.map (scalarPointMap V s (β.app a)) =
      β.app y ≫ (nativeScalarMulIsoApp LQ V
        ⟨(Discrete.mk s, b.snd.base), b, Iso.refl _⟩).hom := by
  intro V S T A β q b z y
  let t := a.fst.1.as
  let e := a.snd
  let a₀ : (D(P)).obj V := ⟨(Discrete.mk t, e.base), e, Iso.refl _⟩
  let b₀ := T.toFunctor.obj e
  let f := ((nativeScalarAction LP).app V).toFunctor.obj a₀
  have h₁ : (nativeScalarMulIsoApp LP V q).hom =
      ((nativeScalarMul LP).hom.as.app V).toNatTrans.app
        ⟨(Discrete.mk s, e.base), a₀, Iso.refl _⟩ := rfl
  have h₂ : β.app z = β.app ⟨(Discrete.mk s, f.base), f, Iso.refl _⟩ := rfl
  have h₃ : β.app a = β.app a₀ := rfl
  have h₄ : β.app y = β.app ⟨(Discrete.mk (s*t), e.base), e, Iso.refl _⟩ := rfl
  have h₅ : (nativeScalarMulIsoApp LQ V
        ⟨(Discrete.mk s, b.snd.base), b, Iso.refl _⟩).hom =
      ((nativeScalarMul LQ).hom.as.app V).toNatTrans.app
        ⟨(Discrete.mk s, b₀.base), ⟨(Discrete.mk t, b₀.base), b₀, Iso.refl _⟩, Iso.refl _⟩ := rfl
  rw [h₁, h₂, h₃, h₄, h₅]
  have h₆ : A.toFunctor.map (scalarPointMap V s (β.app a₀)) =
      scalarActionOnArrow LQ V s (β.app a₀) := rfl
  rw [h₆]
  have H := (totalStackScalarComparison_mul LP LQ F K V s t e).symm
  with_reducible assumption

end HodgeAtoms.Stack
