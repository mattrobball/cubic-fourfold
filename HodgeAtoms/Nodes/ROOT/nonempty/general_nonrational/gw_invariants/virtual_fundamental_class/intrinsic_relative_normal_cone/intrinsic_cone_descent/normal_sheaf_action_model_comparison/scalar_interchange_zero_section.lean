module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_laws
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_interchange_zero_unit.api

public noncomputable section

set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
/-- Fibrewise zero-scalar section formula for a linear Picard stack equipped with quotient scalar
laws on a single arrow of `O`-modules. -/
theorem scalarPushforwardInterchange_zero_section
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)} (f : M₀ ⟶ M₁)
    (L : StructureSheafLinearPicardStack J O
      (abelianQuotientStack J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map f)))
    (hL : QuotientScalarWitness O f L)
    (l : QuotientScalarLaws O f L hL)
    (U : C)
    (x : sliceQuotientObjects J
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
      ((SheafOfModules.toSheaf (ringCatSheaf O)).map f) U)
    (W : Over U) (p : x.torsor.sheaf.obj.obj (op W)) :
    ((L.scalarZero U).hom.app x).toIso.hom.hom.hom.app (op W)
      (((hL.chi U 0).inv.app x).toIso.hom.hom.hom.app (op W)
        ((x.torsor.toMap ((abelianSheafToGrpSheaf (J.over U)).map
          (_root_.SheafOfModules.sliceSMul M₀ U 0))).hom.app (op W) p)) =
      transportedQuotientUnitSection ((SheafOfModules.toSheaf (ringCatSheaf O)).map f) U
        (L.monoidal U) (hL.mon U) W := by
  rw [transportedQuotientUnitSection_def]
  exact quotientScalarCompat_zero_of_monEq O (ringCatSheaf O).property (M₀ := M₀) (M₁ := M₁) f U
    (L.monoidal U) (hL.mon U) (hL.comm U) (L.scalar U) (hL.chi U) (L.scalarZero U)
    (l.operations U).2.1 x W p

end HodgeAtoms.Stack
