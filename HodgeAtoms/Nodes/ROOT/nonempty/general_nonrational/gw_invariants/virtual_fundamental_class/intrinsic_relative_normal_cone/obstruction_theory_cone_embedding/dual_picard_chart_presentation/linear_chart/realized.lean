module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.slice.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.restrict.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.linear_chart.truncation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.goodTruncationArrowMapIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.scalar_compatibility_comp
import TauCeti.CategoryTheory.Sites.Descent.Over

public section

open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Arr(" O ", " d ")" => (SheafOfModules.toSheaf (ringCatSheaf O)).mapArrow.obj d
local notation "Sl(" O ", " U ", " d ")" => (SheafOfModules.overFunctor (ringCatSheaf O) U).mapArrow.obj d
local notation "Quot(" J ", " O ", " d ")" =>
  abelianQuotientStack J (Arr(O, d)).left (Arr(O, d)).right (Arr(O, d)).hom

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  (U : C)
  [∀ V : Over U, HasWeakSheafify ((J.over U).over V) (Type w)]
  [∀ V : Over U, ((J.over U).over V).WEqualsLocallyBijective (Type w)]
  [HasSheafify J AddCommGrpCat.{w}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify (J.over U) AddCommGrpCat.{w}]
  [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [(SheafOfModules.overFunctor.{w} (ringCatSheaf O) U).Additive]
  [Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf O) U)]
  [Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf O) U)]
  [hcat : HasDerivedCategory (SheafOfModules.{w} ((ringCatSheaf O).over U))]

/-- Restrict a linear good truncation presentation to a slice and
realize it there by a derived two-term model, retaining all scalar laws. -/
theorem chartSliceTruncationScalarEquivalence
    (K : CochainComplex (SheafOfModules.{w} (ringCatSheaf O)) ℤ)
    {M N : SheafOfModules.{w} (ringCatSheaf (O.over U))} (d : M ⟶ N)
    (α : DerivedCategory.Q.obj (((SheafOfModules.overFunctor.{w} (ringCatSheaf O) U).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) ≅ DerivedCategory.Q.obj
      (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := 0) (i₁ := 1) d (by decide)))
    {P : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P) :
    let e := (goodTruncationArrow _).obj K
    let Le := (moduleQuotient_linearPicard O e.hom).choose
    let Ld := (moduleQuotient_linearPicard (O.over U) d).choose
    let A := chartPicardRestrictedLinear U P L
    ∀ F : PicardStackMorphism P Quot(J, O, e)
        (fun c => L.monoidal c.as.unop) (fun c => Le.monoidal c.as.unop)
        (fun c => L.symmetric c.as.unop) (fun c => Le.symmetric c.as.unop)
        (fun f => L.restrictionMonoidal f) (fun f => Le.restrictionMonoidal f),
      (∀ V : C, (F.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) →
      PicardStackScalarCompatibility L Le F →
      ∃ H : PicardStackMorphism Quot(J.over U, O.over U, Arrow.mk d) (P.over U)
          (fun c => Ld.monoidal c.as.unop) (fun c => A.monoidal c.as.unop)
          (fun c => Ld.symmetric c.as.unop) (fun c => A.symmetric c.as.unop)
          (fun f => Ld.restrictionMonoidal f) (fun f => A.restrictionMonoidal f),
        (∀ V : Over U, (H.toStrongTrans.app ⟨op V⟩).toFunctor.IsEquivalence) ∧
        Nonempty (PicardStackScalarCompatibility Ld A H) := by
  intro e Le Ld A F hF kF
  obtain ⟨G, hG, ⟨kG⟩⟩ := chartPicardRestrictedLinear_scalarCompatibility U L Le F hF kF
  obtain ⟨D, hD, ⟨kD⟩⟩ := quotientPicard_sliceScalarCompatibility O U e
  let B := chartPicardRestrictedLinear U Quot(J, O, e) Le
  let R := (moduleQuotient_linearPicard (O.over U) (Sl(O, U, e)).hom).choose
  let r := PicardStackScalarCompatibility.comp A B R G D kG kD
  letI : HasDerivedCategory (SheafOfModules.{w} (ringCatSheaf (O.over U))) := hcat
  let m := goodTruncationArrowMapIso (SheafOfModules.overFunctor.{w} (ringCatSheaf O) U) K
  refine chartTruncationScalarEquivalence (O.over U) d α m A (G.comp D) ?_ r
  intro V
  have := hG V
  have := hD V
  exact Functor.isEquivalence_trans (G.toStrongTrans.app ⟨op V⟩).toFunctor
    (D.toStrongTrans.app ⟨op V⟩).toFunctor

end HodgeAtoms.Stack
