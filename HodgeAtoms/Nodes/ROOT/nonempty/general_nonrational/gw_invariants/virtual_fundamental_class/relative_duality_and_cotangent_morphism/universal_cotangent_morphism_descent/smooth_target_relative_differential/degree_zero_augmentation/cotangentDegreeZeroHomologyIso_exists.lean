module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIsoOfLocalSections

public section

open CategoryTheory Opposite HomologicalComplex HodgeAtoms
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace HodgeAtoms.Stack

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
variable [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]

/-- The degree-zero homology of the cotangent complex of `φ` is the sheaf of
relative differentials, and the generator cycle for `x` maps to `d x`. -/
theorem cotangentDegreeZeroHomologyIso_exists :
    ∃ e0 : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅ (sheafDifferentialPair φ).1,
      ∀ (V : C) (x : B.obj.obj (op V)),
        ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles 0).val.obj (op V),
          ((cotangentCochainComplexOfSheafMap φ).iCycles 0).val.app (op V) z =
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso
                ComplexShape.embeddingDownNat
                  (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 0 V (MvPolynomial.X x)) ∧
          (((cotangentCochainComplexOfSheafMap φ).homologyπ 0 ≫
            e0.hom).val.app (op V)) z =
            (sheafDifferentialPair φ).2.d x := by
  obtain ⟨eaug, heaug, hiso, -⟩ := cotangentDegreeZeroAugmentation_existsUnique φ
  haveI : IsIso (HomologicalComplex.homologyMap eaug 0) :=
    (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors _ 0) eaug).1 hiso
  let e0 : (cotangentCochainComplexOfSheafMap φ).homology 0 ≅ (sheafDifferentialPair φ).1 :=
    asIso (HomologicalComplex.homologyMap eaug 0) ≪≫
      HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 _
  have key0 : (cotangentCochainComplexOfSheafMap φ).homologyπ 0 ≫ e0.hom =
      HomologicalComplex.cyclesMap eaug 0 ≫
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0
          (sheafDifferentialPair φ).1).hom := by
    simp only [e0, Iso.trans_hom, asIso_hom]
    rw [HomologicalComplex.homologyπ_naturality_assoc,
      HomologicalComplex.homologyπ_singleObjHomologySelfIso_hom]
  refine ⟨e0, fun V x => ?_⟩
  have hX1 : Limits.IsZero ((cotangentCochainComplexOfSheafMap φ).X 1) := by
    apply HomologicalComplex.isZero_extend_X
    intro n hn
    rw [ComplexShape.embeddingDownNat_f] at hn
    omega
  have hd0 : ((cotangentCochainComplexOfSheafMap φ).d 0 1).val.app (op V)
      ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).extendXIso
          ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv.val.app (op V)
        (cotangentSheafGenerator φ 0 V (MvPolynomial.X x))) = 0 := by
    have h0 : (cotangentCochainComplexOfSheafMap φ).d 0 1 = 0 := hX1.eq_of_tgt _ _
    rw [h0]
    rfl
  obtain ⟨z, hz⟩ := _root_.Stacks.SheafOfModules.exists_iCycles_section
    (cotangentCochainComplexOfSheafMap φ) 0 1 (by norm_num) (op V) _ hd0
  refine ⟨z, hz, ?_⟩
  have h := congrArg (fun f : (cotangentCochainComplexOfSheafMap φ).cycles 0 ⟶
      (sheafDifferentialPair φ).1 => f.val.app (op V) z) key0
  refine h.trans ?_
  have h3 := congrArg (fun f : (cotangentCochainComplexOfSheafMap φ).cycles 0 ⟶
      (sheafDifferentialPair φ).1 => f.val.app (op V) z)
    (show HomologicalComplex.cyclesMap eaug 0 ≫
        (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) 0
          (sheafDifferentialPair φ).1).hom =
      (cotangentCochainComplexOfSheafMap φ).iCycles 0 ≫ eaug.f 0 ≫
        (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (sheafDifferentialPair φ).1).hom from by
      rw [HomologicalComplex.singleObjCyclesSelfIso_hom, ← Category.assoc,
        HomologicalComplex.cyclesMap_i, Category.assoc])
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
    ModuleCat.comp_apply] at h3
  rw [hz] at h3
  exact h3.trans (heaug V x)

end HodgeAtoms.Stack
