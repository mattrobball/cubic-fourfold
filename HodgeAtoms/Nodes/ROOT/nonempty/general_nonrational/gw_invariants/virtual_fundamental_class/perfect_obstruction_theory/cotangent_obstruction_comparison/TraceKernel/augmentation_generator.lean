module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.homologyToSingleAddEquiv.api
import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection

public noncomputable section

open CategoryTheory Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

set_option backward.isDefEq.respectTransparency false in
/-- On degree-zero homology the augmentation sends the cycle representing
the polynomial variable of a section to its universal differential. -/
theorem traceKernel_augmentation_generator
    {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    (V : C) (b : B.obj.obj (op V)) :
    let L := cotangentCochainComplexOfSheafMap φ
    let F := (DerivedCategory.homologyFunctorFactors _ 0).app L
    let Ω := (sheafDifferentialPair φ).1
    let α := (cotangentDegreeZeroAugmentation_existsUnique φ).choose
    ∀ (hL : (DerivedCategory.Q.obj L).IsLE 0) (z : (L.cycles 0).val.obj (op V)),
      (L.iCycles 0).val.app (op V) z =
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 0 V (MvPolynomial.X b)) →
      let a := homologyToSingleAddEquiv _ 0 hL Ω (DerivedCategory.Q.map α)
      (a.val.app (op V)).hom ((F.inv.val.app (op V)).hom (((L.homologyπ 0).val.app (op V)).hom z)) =
        (sheafDifferentialPair φ).2.d b := by
  intro L F Ω α hL z hz a
  have ha : L.homologyπ 0 ≫ F.inv ≫ a =
      L.iCycles 0 ≫ α.f 0 ≫ (singleObjXSelf (ComplexShape.up ℤ) 0 Ω).hom := by
    dsimp only [a]
    rw [homologyToSingleAddEquiv_apply]
    erw [Stacks.TopSingleProjection.homologyMap_QToSingle α, Iso.inv_hom_id_app_assoc,
      homologyπ_naturality_assoc, homologyπ_singleObjHomologySelfIso_hom,
      singleObjCyclesSelfIso_hom, cyclesMap_i_assoc]
  have h := congrArg (fun f => (f.val.app (op V)).hom z) ha
  have hα := (cotangentDegreeZeroAugmentation_existsUnique φ).choose_spec.1 V b
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply] at h hα
  refine h.trans ?_
  erw [hz]
  exact hα

end HodgeAtoms.Stack
