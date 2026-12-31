module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf1.scalar_action_modification_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.scalar_action.composite_app
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.scalar_mul_comparison

/-! The natural multiplication comparison of the native scalar action. -/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans


namespace HodgeAtoms

universe vc uc w

variable {C : Type uc} [Category.{vc} C] {R : Cᵒᵖ ⥤ CommRingCat.{w}}
    {X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w, w + 1}}
    {P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{w, w + 1}}
    {J : GrothendieckTopology X.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((Pseudofunctor.CoGrothendieck.forget X).op ⋙ R)}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "NativeDomain" => 
  TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X) (totalStackProj P)

set_option hygiene false in
set_option quotPrecheck false in
local notation "DomainTwo" => (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P)).CoGrothendieck

set_option hygiene false in
set_option quotPrecheck false in
local notation "ACT" => Pseudofunctor.CoGrothendieck.map (nativeScalarAction L)

set_option hygiene false in
set_option quotPrecheck false in
local notation "MUL" => Pseudofunctor.CoGrothendieck.map
  (scalarMultiply (R := R) (P := P))

set_option hygiene false in
set_option quotPrecheck false in
local notation "ITER" => Pseudofunctor.CoGrothendieck.map (scalarIterate (nativeScalarAction L))

set_option hygiene false in
set_option quotPrecheck false in
local notation "triple(" d ", " r ")" => 
  (⟨(d).base, ⟨(Discrete.mk r, ((d).fiber.snd).base), (d).fiber, Iso.refl _⟩⟩ :
    (TauCeti.Stack.twoFiberProduct.{w + 1, w, vc, uc} (scalarProdSnd R X)
      (TauCeti.Stack.twoFiberProduct.snd.{w + 1, w, vc, uc} (scalarProdSnd R X)
        (totalStackProj P) ≫ totalStackProj P)).CoGrothendieck)

/-- The multiplication comparison, read at an inner point with an outer scalar, is natural. -/
theorem exists_nativeScalarMul_comparison :
    ∃ θ : MUL ⋙ ACT ≅ ITER ⋙ ACT,
      ∀ (d : (NativeDomain).CoGrothendieck) (r : R.obj (op d.base)),
        HEq (θ.hom.app triple(d, r))
          ((Pseudofunctor.CoGrothendieck.ι (totalStack P) d.base).map
            ((nativeScalarMulIsoApp L ⟨op d.base⟩
              ⟨(Discrete.mk r, d.fiber.snd.base), d.fiber, Iso.refl _⟩).hom)) := by
  obtain ⟨θ, hθ⟩ := exists_mapComp_comparison _ _ (nativeScalarAction L) (nativeScalarMul L)
  exact ⟨θ, fun d r => (hθ d.base ⟨(Discrete.mk r, d.fiber.snd.base), d.fiber, Iso.refl _⟩).trans
    (heq_of_eq (congrArg _ (nativeScalarMul_hom_app L _ _)))⟩

end HodgeAtoms
