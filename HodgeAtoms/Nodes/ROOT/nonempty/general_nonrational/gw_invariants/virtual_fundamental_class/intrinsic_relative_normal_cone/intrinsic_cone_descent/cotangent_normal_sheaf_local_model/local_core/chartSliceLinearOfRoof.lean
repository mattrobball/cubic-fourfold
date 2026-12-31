module
public import Mathlib.Combinatorics.Quiver.ReflQuiver

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardDerivedSlice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLinear
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.realizes_cone_chart_picard_comparison
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
open scoped Pseudofunctor.StrongTrans MonObj CartesianMonoidalCategory
namespace HodgeAtoms.Stack.CotangentLocal

attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max in
set_option cleanup.letToHave false in
set_option backward.isDefEq.respectTransparency false in
theorem chartSliceLinearOfRoof {C : Type 1} [SmallCategory C]
    {J : GrothendieckTopology C} (O : Sheaf J CommRingCat.{1}) (q : C)
    [J.HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [(J.over q).HasSheafCompose (forget₂ CommRingCat.{1} RingCat.{1})]
    [HasWeakSheafify J AddCommGrpCat.{1}] [J.WEqualsLocallyBijective AddCommGrpCat.{1}]
    [HasSheafify (J.over q) AddCommGrpCat.{1}] [(J.over q).WEqualsLocallyBijective AddCommGrpCat.{1}]
    [∀ W : Over q, HasWeakSheafify ((J.over q).over W) (Type 1)]
    [∀ W : Over q, ((J.over q).over W).WEqualsLocallyBijective (Type 1)]
    (trunc : Arrow (SheafOfModules.{1} (ringCatSheaf O)))
    {M G : SheafOfModules.{1} (ringCatSheaf (O.over q))} (dFl : M ⟶ G)
    (P : ∀ {K₀ : LocallyDiscrete (Over q)ᵒᵖ ⥤ᵖ Cat.{1, 2}}
      {P₀ : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1, 2}},
      (K₀ ⟶ (Over.forget q).op.toPseudofunctor.comp P₀) → Prop) :
    let Flq := SheafOfModules.{1} (ringCatSheaf (O.over q))
    let t := (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj trunc
    let dual := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map (@Quiver.Hom.op Flq (@ReflQuiver.toQuiver Flq (@catToReflQuiver Flq SheafOfModules.instCategory)) M G dFl))
    let ad := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual
    ∀ (s : abelianQuotientStack (J.over q) ad.left ad.right ad.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom)),
      IsLinearQuotientSlice O q trunc dual s →
      (∀ V, (s.app V).toFunctor.IsEquivalence) → P s →
    let dual' := Arrow.mk ((MonoidalClosed.internalHom.flip.obj (𝟙_ Flq)).map
      (@Quiver.Hom.op Flq (@CategoryStruct.toQuiver Flq (@Category.toCategoryStruct Flq
        SheafOfModules.instCategory)) M G dFl))
    let ad' := (SheafOfModules.toSheaf (ringCatSheaf (O.over q))).mapArrow.obj dual'
    ∃ s : abelianQuotientStack (J.over q) ad'.left ad'.right ad'.hom ⟶
        (Over.forget q).op.toPseudofunctor.comp (abelianQuotientStack J t.left t.right t.hom),
      IsLinearQuotientSlice O q trunc dual' s ∧
      (∀ V, (s.app V).toFunctor.IsEquivalence) ∧ P s := by
  exact fun s hlin hf hp => ⟨s, hlin, hf, hp⟩

end HodgeAtoms.Stack.CotangentLocal
