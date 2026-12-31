module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_zero_modification_fibre
public import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf2.total_stack_scalar_comparison_components_public.totalStackZeroComparisonIso

@[expose] public noncomputable section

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
  (K : PicardStackScalarCompatibility LP LQ F)

local notation "Fₑ" => totalStackMorphism F.toStrongTrans
local notation "z(" L ")" => scalarZeroSection L

/-- The zero-section comparison satisfies its restriction modification equation. -/
@[blueprint "total_stack_scalar_comparison_zero_modification"]
theorem totalStackScalarComparison_zero_modification
    (h : TotalStackComparisonNaturality LP LQ F K) :
    ∀ {T U : LocallyDiscrete Cᵒᵖ} (f : T ⟶ U),
      X.map f ◁ (totalStackZeroComparisonIso LP LQ F K h U).hom ≫
          ((z(LQ)).naturality f).hom =
        ((z(LP) ≫ Fₑ).naturality f).hom ≫
          (totalStackZeroComparisonIso LP LQ F K h T).hom ▷ (totalStack Q).map f := by
  intro T U f
  ext : 2
  funext x
  rw [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.Hom₂.comp_app, Cat.whiskerRight_app]
  rw [Pseudofunctor.StrongTrans.comp_naturality_hom_app]
  change (totalStackZeroComparisonApp LP LQ F U ((X.map f).toFunctor.obj x)).hom ≫
      (scalarZeroRestrictionApp LQ f.as.unop x).hom =
    (((totalStackMorphism F.toStrongTrans).app U).toFunctor.map
      ((scalarZeroRestrictionApp LP f.as.unop x).hom) ≫
      (totalStackMorphismRestrictionApp F.toStrongTrans f.as.unop
        ((z(LP)).app T |>.toFunctor.obj x)).hom) ≫
      ((totalStack Q).map f).toFunctor.map
        ((totalStackZeroComparisonApp LP LQ F T x).hom)
  exact totalStackScalarComparison_zero_modification_fibre LP LQ F f x

end HodgeAtoms.Stack
