module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.scalar_compatibility_public.QuotientScalarCompatibility
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.picard_stack_diagram_public.quotientPicardRestriction

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Bicategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Compatibility of a `StructureSheafLinearPicardStack` on the abelian quotient stack of a
morphism of sheaves of modules with the selected quotient Picard structure and the quotient
pushforward endofunctors induced by scalar multiplication on both modules. -/
@[blueprint "quotient_linear_scalar_compatibility"]
def QuotientLinearScalarCompatibility
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    {M₀ M₁ : SheafOfModules.{w} (ringCatSheaf O)}
    (d : M₀ ⟶ M₁)
    (L : StructureSheafLinearPicardStack J O
      (abelianQuotientStack J
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₀)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).obj M₁)
        ((SheafOfModules.toSheaf (ringCatSheaf O)).map d))) : Prop :=
  let ORing : Sheaf J RingCat.{w} := ringCatSheaf O
  let hORing : Presheaf.IsSheaf J (O.obj ⋙ forget₂ CommRingCat.{w} RingCat.{w}) := ORing.property
  let A := (SheafOfModules.toSheaf ORing).obj M₀
  let B := (SheafOfModules.toSheaf ORing).obj M₁
  let d' := (SheafOfModules.toSheaf ORing).map d
  let dA := Arrow.mk d'
  let pic := PicardStackDiagram.ofArrow J dA
  let hPic := quotientPicardRestriction J dA
  let P := abelianQuotientStack J A B d'
  ∃ hMon : ∀ U : C, L.monoidal U = pic.monoidal ⟨op U⟩,
    (∀ U : C, HEq (L.symmetric U) (pic.symmetric ⟨op U⟩)) ∧
    (∀ ⦃U V : LocallyDiscrete Cᵒᵖ⦄ (f : U ⟶ V),
      HEq (L.restrictionMonoidal f) (hPic f)) ∧
    let F (U : C) : P.obj ⟨op U⟩ ⥤ sliceQuotientObjects J A B d' U := 𝟭 _
    let m (U : C) :
        @Functor.Monoidal _ _ (L.monoidal U) _ _ (pic.monoidal ⟨op U⟩) (F U) :=
      cast (congrArg (fun m' =>
        @Functor.Monoidal _ _ m' _ _ (pic.monoidal ⟨op U⟩) (F U)) (hMon U).symm)
        (letI : MonoidalCategory (sliceQuotientObjects J A B d' U) := pic.monoidal ⟨op U⟩
         (inferInstance : (𝟭 (sliceQuotientObjects J A B d' U)).Monoidal))
    let restriction {U V : C} (f : V ⟶ U) :
        (P.map f.op.toLoc).toFunctor ⋙ F V ≅ F U ⋙ QuotientObject.pullbackFunctor J A B d' f :=
      Functor.rightUnitor _ ≪≫ (Functor.leftUnitor _).symm
    QuotientScalarCompatibility O hORing d L F m restriction

end HodgeAtoms.Stack
