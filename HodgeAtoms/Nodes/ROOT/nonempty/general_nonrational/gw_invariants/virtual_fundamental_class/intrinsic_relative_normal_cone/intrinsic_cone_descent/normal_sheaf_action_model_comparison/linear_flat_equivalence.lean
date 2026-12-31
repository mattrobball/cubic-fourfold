module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_flat_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_quotient_derived_comparison_main
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.quotient_linear_scalar_compatibility.api

public noncomputable section


open CategoryTheory Opposite MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false in
/-- Compare linear stacks presented by the module quotients of two representatives
of isomorphic derived objects. The comparison preserves the specified scalars. -/
theorem linearFlatComparison
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]
    [HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf O))]
    {K L : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ}
    (α : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj L)
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))}
    (hd : d = (goodTruncationArrow _).obj K)
    (he : e = (goodTruncationArrow _).obj L)
    {P Q : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (LP : StructureSheafLinearPicardStack J O P)
    (LQ : StructureSheafLinearPicardStack J O Q) :
    let MD := (moduleQuotient_linearPicard O d.hom).choose
    let ME := (moduleQuotient_linearPicard O e.hom).choose
    ∀ (F : PicardStackMorphism P _
        (fun c => LP.monoidal c.as.unop) (fun c => MD.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => MD.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => MD.restrictionMonoidal f))
      (G : PicardStackMorphism Q _
        (fun c => LQ.monoidal c.as.unop) (fun c => ME.monoidal c.as.unop)
        (fun c => LQ.symmetric c.as.unop) (fun c => ME.symmetric c.as.unop)
        (fun f => LQ.restrictionMonoidal f) (fun f => ME.restrictionMonoidal f)),
      (∀ c : C, (F.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      (∀ c : C, (G.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility LP MD F →
      PicardStackScalarCompatibility LQ ME G →
      ∃ H : PicardStackMorphism P Q
        (fun c => LP.monoidal c.as.unop) (fun c => LQ.monoidal c.as.unop)
        (fun c => LP.symmetric c.as.unop) (fun c => LQ.symmetric c.as.unop)
        (fun f => LP.restrictionMonoidal f) (fun f => LQ.restrictionMonoidal f),
        (∀ c : C, (H.toStrongTrans.app ⟨op c⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility LP LQ H) := by
  exact linearFlatComparison_of_pushforwards O
    (fun {a b} m => exists_scalarCompatible_pushforward_of_moduleArrowHom O m
      (quotientPicardLinear O a.hom) (quotientPicardLinear O b.hom)
      (quotientPicardLinear_compatibility O a.hom) (quotientPicardLinear_compatibility O b.hom))
    α hd he LP LQ

end HodgeAtoms.Stack
