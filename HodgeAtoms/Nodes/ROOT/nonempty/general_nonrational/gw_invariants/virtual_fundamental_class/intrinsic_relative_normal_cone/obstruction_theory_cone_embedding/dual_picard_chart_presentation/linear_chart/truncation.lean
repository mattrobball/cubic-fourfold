module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.linear_flat_equivalence
public import Mathlib.Algebra.Homology.Double
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.good_truncation_two_term
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.derived_picard_scalar_extension.derived_picard_scalar_slice_equivalence.slice_chain_object

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Sheaf J CommRingCat.{w})
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    [∀ U : C, HasWeakSheafify (J.over U) (Type w)]
    [∀ U : C, (J.over U).WEqualsLocallyBijective (Type w)]

/-- An isomorphism of module arrows induces a scalar-compatible
equivalence between their chosen linear Picard quotients. -/
theorem moduleQuotientArrowIsoEquivalence
    {d e : Arrow (SheafOfModules.{w} (ringCatSheaf O))} (m : d ≅ e) :
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let Ld := (moduleQuotient_linearPicard O d.hom).choose
    let Le := (moduleQuotient_linearPicard O e.hom).choose
    ∃ F : PicardStackMorphism
        (abelianQuotientStack J (W.obj d.left) (W.obj d.right) (W.map d.hom))
        (abelianQuotientStack J (W.obj e.left) (W.obj e.right) (W.map e.hom))
        (fun c => Ld.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
        (fun c => Ld.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
        (fun f => Ld.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f),
      (∀ U : C, (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
      Nonempty (PicardStackScalarCompatibility Ld Le F) := by
  intro W Ld Le
  obtain ⟨F, he, hF, -⟩ := normalModulePushforward O m.hom
    (fun _ hg => isEquivalence_of_isAdditiveQuotientPushforward rfl (W.mapArrow.mapIso m)
      HEq.rfl hg)
  exact ⟨F, he, hF⟩

/-- A model of the restricted Picard stack by the restricted arrow,
together with a derived two-term realization, gives an equivalence from
the linear quotient of the realized differential, with all scalar laws. -/
theorem chartTruncationScalarEquivalence
    [HasSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf O))]
    {K : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ}
    {M N : SheafOfModules.{w} (ringCatSheaf O)} (d : M ⟶ N)
    {e : Arrow (SheafOfModules.{w} (ringCatSheaf O))}
    (α : DerivedCategory.Q.obj K ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide)))
    (m : e ≅ (goodTruncationArrow _).obj K)
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P) :
    let W := SheafOfModules.toSheaf (ringCatSheaf O)
    let Ld := (moduleQuotient_linearPicard O d).choose
    let Le := (moduleQuotient_linearPicard O e.hom).choose
    ∀ F : PicardStackMorphism P
        (abelianQuotientStack J (W.obj e.left) (W.obj e.right) (W.map e.hom))
        (fun c => L.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
        (fun c => L.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
        (fun f => L.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f),
      (∀ U : C, (F.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility L Le F →
      ∃ H : PicardStackMorphism
          (abelianQuotientStack J (W.obj M) (W.obj N) (W.map d)) P
          (fun c => Ld.monoidal c.as.unop) (fun c => L.monoidal c.as.unop)
          (fun c => Ld.symmetric c.as.unop) (fun c => L.symmetric c.as.unop)
          (fun f => Ld.restrictionMonoidal f) (fun f => L.restrictionMonoidal f),
        (∀ U : C, (H.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility Ld L H) := by
  intro W Ld Le F hF kF
  let T := goodTruncationArrow (SheafOfModules.{w} (ringCatSheaf O))
  suffices ∀ (B : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ),
      (DerivedCategory.Q.obj B ≅ DerivedCategory.Q.obj K) → (Arrow.mk d ≅ T.obj B) →
      ∃ H : PicardStackMorphism
          (abelianQuotientStack J (W.obj M) (W.obj N) (W.map d)) P
          (fun c => Ld.monoidal c.as.unop) (fun c => L.monoidal c.as.unop)
          (fun c => Ld.symmetric c.as.unop) (fun c => L.symmetric c.as.unop)
          (fun f => Ld.restrictionMonoidal f) (fun f => L.restrictionMonoidal f),
        (∀ U : C, (H.toStrongTrans.app ⟨op U⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility Ld L H) from
    this _ α.symm (goodTruncationArrow_double d).some.symm
  intro B a n
  obtain ⟨G, hG, ⟨kG⟩⟩ := moduleQuotientArrowIsoEquivalence O m
  obtain ⟨D, hD, ⟨kD⟩⟩ := moduleQuotientArrowIsoEquivalence O n
  let LT := (moduleQuotient_linearPicard O (T.obj K).hom).choose
  let r := PicardStackScalarCompatibility.comp L Le LT F G kF kG
  refine linearFlatComparison O (K := B) (L := K) a (d := T.obj B) (e := T.obj K)
    rfl rfl Ld L D (F.comp G) hD ?_ kD r
  intro U
  have := hF U
  have := hG U
  exact Functor.isEquivalence_trans (F.toStrongTrans.app ⟨op U⟩).toFunctor
    (G.toStrongTrans.app ⟨op U⟩).toFunctor

end HodgeAtoms.Stack
