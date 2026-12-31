module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentConormalCycleValue
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation_steps.generators
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.QuasiIsoOfLocalSections
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.DifferentialGradedAlgebraFunctoriality
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.HomComplexFunctoriality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PullbackSectionsBaseChange
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.NoncommBaseChange
import StacksFrontier.Algebra.Category.ModuleCat.NoncommExtendScalars
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_cotangent_cochain_complex_public.augmentedModule
import StacksFrontier.Cotangent.SheavesOfRings.SectionwiseCotangentSheafification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.polynomial_resolution_map_standardTower
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_map_simplicial
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_simplicial
import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import StacksFrontier.CategoryTheory.Sites.Modules.DifferentialsSheafification
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalInverseImage
import StacksFrontier.Deformation.ToposThickening.CanonicalObstructionBaseNaturality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RestrictScalarsFullyFaithful
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SheafHomSlice

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

/-- For `a` in the kernel of `φ` over `V`, the displayed difference of degree-one
generators is a degree `-1` cycle of the cotangent complex. -/
private theorem cotangentConormalCycle_exists (V : C) (a : A.obj.obj (op V))
    (ha : φ.hom.app (op V) a = 0) :
    ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles (-1)).val.obj (op V),
      ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V) z =
        ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso
            ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv).val.app (op V)
          (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
            cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) := by
  have hgenC : ∀ b : A.obj.obj (op V),
      cotangentSheafGenerator φ 0 V (MvPolynomial.C b) = 0 := by
    intro b
    rw [cotangentSheafGenerator_eq φ 0 V (MvPolynomial.C b)]
    have e : (MvPolynomial.C b :
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
          (op (SimplexCategory.mk 0))).left.right.obj (op V))) =
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
          (op (SimplexCategory.mk 0))).left.hom.app (op V) b) := rfl
    erw [e, PresheafCotangent.generator_algebraMap, map_zero]
    rfl
  have haug : ∀ b : A.obj.obj (op V),
      (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
        (op (SimplexCategory.mk 0))).hom.right.app (op V) (MvPolynomial.C b)) =
        φ.hom.app (op V) b := by
    intro b
    have hw := congrArg (fun m : A.obj ⟶ B.obj => m.app (op V) b)
      (Under.w (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
        (op (SimplexCategory.mk 0))).hom))
    have e : (MvPolynomial.C b :
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
          (op (SimplexCategory.mk 0))).left.right.obj (op V))) =
        (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
          (op (SimplexCategory.mk 0))).left.hom.app (op V) b) := rfl
    rw [e]
    exact hw
  have hδ0 : ∀ p : (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
        (op (SimplexCategory.mk 0))).left.right.obj (op V)),
      ((cotangentSimplicialModuleOfSheafMap φ).δ (0 : Fin 2)).val.app (op V)
          (cotangentSheafGenerator φ 1 V (MvPolynomial.X p)) =
        cotangentSheafGenerator φ 0 V p := by
    intro p
    have h := cotangentSheafGenerator_map φ (SimplexCategory.δ (0 : Fin 2)).op V
      (MvPolynomial.X p)
    rw [presheafCotangentAugmentedStages_δ_zero_X] at h
    exact h
  have hδ1 : ∀ p : (((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
        (op (SimplexCategory.mk 0))).left.right.obj (op V)),
      ((cotangentSimplicialModuleOfSheafMap φ).δ (1 : Fin 2)).val.app (op V)
          (cotangentSheafGenerator φ 1 V (MvPolynomial.X p)) =
        cotangentSheafGenerator φ 0 V
          (MvPolynomial.X ((((presheafCotangentAugmentedStages (Sheaf.homEquiv φ)).obj
            (op (SimplexCategory.mk 0))).hom.right.app (op V) p))) := by
    intro p
    have h := cotangentSheafGenerator_map φ (SimplexCategory.δ (1 : Fin 2)).op V
      (MvPolynomial.X p)
    rw [presheafCotangentAugmentedStages_δ_one_X] at h
    exact h
  have hd : (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).d 1 0).val.app (op V)
      (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
        cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) = 0 := by
    have hd10 : (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d 1 0) =
        ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) •
          (cotangentSimplicialModuleOfSheafMap φ).δ i :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ 0
    rw [hd10, Fin.sum_univ_two,
      Stacks.SheafOfModules.add_val_app, Stacks.SheafOfModules.zsmul_val_app, Stacks.SheafOfModules.zsmul_val_app,
      map_sub, map_sub]
    erw [hδ0, hδ0, hδ1, hδ1, haug, haug, ha, hgenC, hgenC]
    simp
  have hd_ext : (cotangentCochainComplexOfSheafMap φ).d (-1) 0 =
      ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).hom ≫
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d 1 0) ≫
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv) :=
    HomologicalComplex.extend_d_eq _ _ _ _
  have hmor : ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv ≫
        (cotangentCochainComplexOfSheafMap φ).d (-1) 0) =
      ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d 1 0) ≫
        (((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv) := by
    have h2 : ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv ≫
          ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).hom ≫
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).d 1 0) ≫
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv)) =
        (((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv ≫
          ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).hom)) ≫
          ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).d 1 0) ≫
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv)) := by
      simp only [Category.assoc]
    rw [hd_ext]
    erw [h2, Iso.inv_hom_id, Category.id_comp]
  have hdK : ((cotangentCochainComplexOfSheafMap φ).d (-1) 0).val.app (op V)
      (((((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
            (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv).val.app (op V)
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
          cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0)))) = 0 := by
    have hsec : ((((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv ≫
          (cotangentCochainComplexOfSheafMap φ).d (-1) 0).val.app (op V))
        (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
          cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0)))) = 0 := by
      rw [hmor]
      change ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
              (show ComplexShape.embeddingDownNat.f 0 = 0 by rfl)).inv).val.app (op V)
          ((((AlgebraicTopology.alternatingFaceMapComplex _).obj
            (cotangentSimplicialModuleOfSheafMap φ)).d 1 0).val.app (op V)
            (cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C a)) -
              cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0)))) = 0
      rw [hd, map_zero]
    exact hsec
  exact Stacks.SheafOfModules.exists_iCycles_section (cotangentCochainComplexOfSheafMap φ) (-1) 0
    (by norm_num) (op V) _ hdK

/-- The augmented module of differentials of an augmented algebra `P` is isomorphic to the
objectwise extension of scalars of the relative differentials of `P`, sending the generator
of `x` to the pure tensor `1 ⊗ dx`. -/
private theorem augmentedModuleExtendScalarsObjIso_exists :
    ∀ (P : Over (Under.mk φ.hom)),
      ∃ e : PresheafCotangent.augmentedModule P ≅
          Stacks.NoncommChangeOfRings.Presheaf.extendScalarsObj
            (Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}))
            (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
              P.left.hom),
        ∀ (U : Cᵒᵖ) (x : P.left.right.obj U),
          e.hom.app U (PresheafCotangent.generator P U x) =
            Stacks.NoncommChangeOfRings.objTmul _ 1
              ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
                P.left.hom).d x) := by
    intro P
    set α := Functor.whiskerRight P.hom.right (forget₂ CommRingCat RingCat.{w}) with hα
    set M0 := PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
      P.left.hom with hM0
    set E := Stacks.NoncommChangeOfRings.Presheaf.extendScalarsObj α M0 with hE
    let D' : PresheafOfModulesOfCommRing.Derivation'
        ((PresheafOfModules.pushforward (F := 𝟭 C) α).obj E) P.left.hom := by
      refine ⟨fun {U} => ?_, fun {U} x y => ?_, fun {U V} g x => ?_, fun {U} a => ?_⟩
      · exact AddMonoidHom.mk' (fun x => Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x)) (by
          intro x y
          rw [map_add]
          change Stacks.NoncommChangeOfRings.tmul _ 1 _ =
            Stacks.NoncommChangeOfRings.tmul _ 1 _ + Stacks.NoncommChangeOfRings.tmul _ 1 _
          rw [Stacks.NoncommChangeOfRings.tmul_add]
          rfl)
      · change Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d (x * y)) =
          (P.hom.right.app U x) • Stacks.NoncommChangeOfRings.objTmul (α.app U).hom 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d y) +
          (P.hom.right.app U y) • Stacks.NoncommChangeOfRings.objTmul (α.app U).hom 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x)
        rw [(PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          P.left.hom).d_mul x y]
        change Stacks.NoncommChangeOfRings.tmul _ 1 (x • _ + y • _) =
          (P.hom.right.app U x) • Stacks.NoncommChangeOfRings.tmul _ 1 _ +
            (P.hom.right.app U y) • Stacks.NoncommChangeOfRings.tmul _ 1 _
        rw [Stacks.NoncommChangeOfRings.tmul_add]
        congr 1
        · change Stacks.NoncommChangeOfRings.tmul _ 1 (x • _) =
            (P.hom.right.app U x) • Stacks.NoncommChangeOfRings.tmul _ 1 _
          rw [← Stacks.NoncommChangeOfRings.tmul_smul, one_mul,
            ← mul_one ((α.app U).hom x)]
          exact (Stacks.NoncommChangeOfRings.smul_tmul (f := (α.app U).hom) (b := (α.app U).hom x) (b' := (1 : ((Under.mk φ.hom).right.obj U))) (m := ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P.left.hom).d y))).symm
        · change Stacks.NoncommChangeOfRings.tmul _ 1 (y • _) =
            (P.hom.right.app U y) • Stacks.NoncommChangeOfRings.tmul _ 1 _
          rw [← Stacks.NoncommChangeOfRings.tmul_smul, one_mul,
            ← mul_one ((α.app U).hom y)]
          exact (Stacks.NoncommChangeOfRings.smul_tmul (f := (α.app U).hom) (b := (α.app U).hom y) (b' := (1 : ((Under.mk φ.hom).right.obj U))) (m := ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation' P.left.hom).d x))).symm
      · change Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d (P.left.right.map g x)) =
          E.map g (Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x))
        rw [show (PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d (P.left.right.map g x) =
            M0.map g ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x) from
          (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'_map_d
            P.left.hom g x).symm]
        exact (Stacks.NoncommChangeOfRings.Presheaf.extendScalarsObj_map_one_objTmul α M0 g _).symm
      · change Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d (P.left.hom.app U a)) = 0
        rw [PresheafOfModulesOfCommRing.Derivation'.d_app]
        change Stacks.NoncommChangeOfRings.tmul _ 1 (0 : M0.obj U) = 0
        exact Stacks.NoncommChangeOfRings.tmul_zero _ _
    let θ0 : M0 ⟶ (PresheafOfModules.restrictScalars α).obj
        (PresheafCotangent.augmentedModule P) :=
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
        P.left.hom).desc (PresheafCotangent.substitute (𝟙 P))
    let fwd : PresheafCotangent.augmentedModule P ⟶ E :=
      ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w}) α).homEquiv _ _).symm
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
          P.left.hom).desc D')
    let bwd : E ⟶ PresheafCotangent.augmentedModule P :=
      ((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction α).homEquiv _ _).symm θ0
    have hfwd_gen : ∀ (U : Cᵒᵖ) (x : P.left.right.obj U),
        fwd.app U (PresheafCotangent.generator P U x) =
          Stacks.NoncommChangeOfRings.objTmul _ 1
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x) := by
      intro U x
      have h := ((PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w}) α).homEquiv _ _).apply_symm_apply
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
          P.left.hom).desc D')
      change (PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
        (S := P.left.right ⋙ forget₂ CommRingCat RingCat.{w}) α).homEquiv _ _ fwd =
        (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
          P.left.hom).desc D' at h
      rw [Adjunction.homEquiv_unit] at h
      have h1 := congrArg (fun f => f.app U
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          P.left.hom).d x)) h
      have h2 := PresheafOfModulesOfCommRing.Derivation.congr_d
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
          P.left.hom).fac D') x
      exact h1.trans h2
    refine ⟨⟨fwd, bwd, ?_, ?_⟩, hfwd_gen⟩
    · apply PresheafCotangent.augmentedModule_hom_ext P
      intro U x
      change bwd.app U (fwd.app U (PresheafCotangent.generator P U x)) =
        PresheafCotangent.generator P U x
      rw [hfwd_gen]
      have hb : bwd.app U (Stacks.NoncommChangeOfRings.objTmul _ 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x)) =
          Stacks.NoncommChangeOfRings.ofRestrict (α.app U).hom (θ0.app U)
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x) := by
        rw [show bwd.app U = Stacks.NoncommChangeOfRings.Presheaf.transposeApp α θ0 U from
          Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction_homEquiv_symm_app α θ0 U]
        exact Stacks.NoncommChangeOfRings.Presheaf.transposeApp_objTmul α θ0 U _
      rw [hb]
      change θ0.app U ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          P.left.hom).d x) = PresheafCotangent.generator P U x
      have hfac := PresheafOfModulesOfCommRing.Derivation.congr_d
        ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
          P.left.hom).fac (PresheafCotangent.substitute (𝟙 P))) x
      change θ0.app U ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
          P.left.hom).d x) =
        (PresheafCotangent.substitute (𝟙 P)).d x at hfac
      rw [hfac]
      rfl
    · apply ((Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction α).homEquiv _ _).injective
      apply (PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
        P.left.hom).postcomp_injective
      ext U x
      have hgen : θ0.app U ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x) = PresheafCotangent.generator P U x := by
        have hfac := PresheafOfModulesOfCommRing.Derivation.congr_d
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.isUniversal'
            P.left.hom).fac (PresheafCotangent.substitute (𝟙 P))) x
        change θ0.app U ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x) = (PresheafCotangent.substitute (𝟙 P)).d x at hfac
        rw [hfac]
        rfl
      have hb2 : bwd.app U (Stacks.NoncommChangeOfRings.objTmul _ 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x)) =
          θ0.app U ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x) := by
        rw [show bwd.app U = Stacks.NoncommChangeOfRings.Presheaf.transposeApp α θ0 U from
          Stacks.NoncommChangeOfRings.Presheaf.extendScalarsAdjunction_homEquiv_symm_app α θ0 U]
        change (Stacks.NoncommChangeOfRings.Presheaf.transposeApp α θ0 U)
            (Stacks.NoncommChangeOfRings.objTmul _ 1
              ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
                P.left.hom).d x)) =
          Stacks.NoncommChangeOfRings.ofRestrict (α.app U).hom (θ0.app U)
            ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
              P.left.hom).d x)
        exact Stacks.NoncommChangeOfRings.Presheaf.transposeApp_objTmul α θ0 U _
      change fwd.app U (bwd.app U (Stacks.NoncommChangeOfRings.objTmul _ 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x))) =
        Stacks.NoncommChangeOfRings.objTmul _ 1
          ((PresheafOfModulesOfCommRing.DifferentialsConstruction.derivation'
            P.left.hom).d x)
      rw [hb2, hgen, hfwd_gen]

open Simplicial
open Stacks.CategoryTheory.Sheaf
open Stacks.CommAlgCat (standardTower standardTowerFace standardResolution_obj_eq_standardTower)
open TauCeti.PolynomialResolution (stage face)

/-- The stage identifications used for the varying-base maps intertwine the counit faces. -/
private theorem stageFaceTransport (R : Type w) [CommRing R] (T : CommAlgCat.{w} R)
    (h : ∀ n, stage R T n = standardTower.{w,w} R T n) (n : ℕ) (i : Fin (n+1)) :
    face T n i ≫ eqToHom (h n) =
      eqToHom (h (n+1)) ≫ standardTowerFace.{w,w} R T n i := by
  let G := Stacks.CommAlgCat.polynomialComonad.{w,w} R
  have hε : (CommAlgCat.polynomialComonad.{w,w} R).ε = G.ε :=
    by
      have aux {F F' : Comonad (CommAlgCat.{w} R)} (hF : F = F') : HEq F.ε F'.ε := by
        subst F'
        rfl
      exact eq_of_heq (aux (polynomialComonadTauCeti_eq R))
  have hz (k : ℕ) : face T k 0 ≫ eqToHom (h k) =
      eqToHom (h (k+1)) ≫ standardTowerFace.{w,w} R T k 0 := by
    rw [TauCeti.PolynomialResolution.face_zero, Stacks.CommAlgCat.standardTowerFace_zero, hε]
    exact (G.ε.naturality (eqToHom (h k))).symm.trans
      (congrArg (· ≫ G.ε.app _) (eqToHom_map G.toFunctor (h k)))
  induction n with
  | zero => rw [Fin.eq_zero i]; exact hz 0
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact hz _
    | succ i =>
      rw [TauCeti.PolynomialResolution.face_succ, Stacks.CommAlgCat.standardTowerFace_succ]
      have e := congrArg G.toFunctor.map (ih i)
      rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map] at e
      exact e

section
local notation "P" => presheafCotangentAugmentedStages φ.hom
local notation "S" => Stacks.CategoryTheory.Sheaf.standardResolution τ φ

omit [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The maps from the presheaf polynomial resolution to the sheaf resolution are locally
bijective in each degree, preserve base and augmentation, and commute with the faces. -/
private theorem cotangentResolutionComparison_exists :
    ∃ (h : ∀ (U : Cᵒᵖ) (n : ℕ), stage (A.obj.obj U) (sectionsAlgebra τ φ U) n =
        standardTower.{w,w} (A.obj.obj U) (sectionsAlgebra τ φ U) n)
      (q : ∀ n : ℕ, ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj),
      (∀ (n : ℕ) (U : Cᵒᵖ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U),
        (q n).app U x = (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U
          (eqToHom (standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) n).symm
            (eqToHom (h U (n+1)) (PresheafPolynomial.stageEquiv φ.hom U (n+1) x)))) ∧
      (∀ n, Presheaf.IsLocallyInjective τ (q n)) ∧
      (∀ n, Presheaf.IsLocallySurjective τ (q n)) ∧
      (∀ n, ((P).obj (op ⦋n⦌)).left.hom ≫ q n = (resolutionBase τ φ (op ⦋n⦌)).hom) ∧
      (∀ n, q n ≫ (resolutionAugmentation τ φ (op ⦋n⦌)).hom =
        ((P).obj (op ⦋n⦌)).hom.right) ∧
      (∀ (n : ℕ) (i : Fin (n+2)), ((P).δ i).left.right ≫ q n =
        q (n+1) ≫ ((S).left.δ i).right.hom) := by
  let T := sectionsAlgebra.{w,w,w} τ φ
  have h (U : Cᵒᵖ) (n : ℕ) : stage (A.obj.obj U) (T U) n =
      standardTower.{w,w} (A.obj.obj U) (T U) n := by
    obtain ⟨e, _⟩ := polynomialResolution_map_standardTower
      (Stacks.CommAlgCat.AlgebraSquare.id.{w,w} _ (T U)) n
    exact e
  let E (n : ℕ) (U : Cᵒᵖ) :
      ((P).obj (op ⦋n⦌)).left.right.obj U ≅ (towerPresheaf τ φ (n+1)).obj U :=
    (PresheafPolynomial.stageEquiv φ.hom U (n+1)).toCommRingCatIso ≪≫
      (forget₂ (CommAlgCat.{w} (A.obj.obj U)) CommRingCat.{w}).mapIso (eqToIso (h U (n+1)))
  have hn (n : ℕ) {U V : Cᵒᵖ} (g : U ⟶ V) :
      ((P).obj (op ⦋n⦌)).left.right.map g ≫ (E n V).hom =
        (E n U).hom ≫ (towerPresheaf τ φ (n+1)).map g := by
    refine CommRingCat.hom_ext (RingHom.ext fun x => ?_)
    obtain ⟨_, _, hm⟩ := polynomialResolution_map_standardTower
      (sectionsRestrictionSquare τ φ g) (n+1)
    have he := DFunLike.congr_fun (presheafPolynomialStageEquiv_restriction φ.hom g (n+1)) x
    exact (congrArg (fun z => eqToHom (h V (n+1)) z) he.symm).trans
      (hm (PresheafPolynomial.stageEquiv φ.hom U (n+1) x))
  let iso (n : ℕ) : ((P).obj (op ⦋n⦌)).left.right ≅ towerPresheaf τ φ (n+1) :=
    NatIso.ofComponents (E n) (hn n)
  let e (n : ℕ) : ((P).obj (op ⦋n⦌)).left.right ≅ sectionsResolutionPresheaf τ φ (op ⦋n⦌) :=
    iso n ≪≫ (asIso (sectionsResolutionTowerHom τ φ n)).symm
  let r (U : Cᵒᵖ) (n : ℕ) := standardResolution_obj_eq_standardTower.{w,w} _ (T U) n
  let t (U : Cᵒᵖ) (n : ℕ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U) :=
    eqToHom (h U (n+1)) (PresheafPolynomial.stageEquiv φ.hom U (n+1) x)
  have he (U : Cᵒᵖ) (n : ℕ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U) :
      (e n).hom.app U x = eqToHom (r U n).symm (t U n x) := by
    have he' : (e n).hom ≫ sectionsResolutionTowerHom τ φ n =
        (iso n).hom :=
      by
        change ((iso n).hom ≫ (asIso (sectionsResolutionTowerHom τ φ n)).inv) ≫
          (asIso (sectionsResolutionTowerHom τ φ n)).hom = _
        rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have ht : eqToHom (r U n) ((e n).hom.app U x) = t U n x :=
      congrArg (fun k => k.app U x) he'
    exact (Stacks.CommAlgCat.eqToHom_symm_eqToHom_apply (r U n) _).symm.trans
      (congrArg (fun z => eqToHom (r U n).symm z) ht)
  let q (n : ℕ) := (e n).hom ≫ sectionsResolutionComparison τ φ (op ⦋n⦌)
  have hb (n : ℕ) : ((P).obj (op ⦋n⦌)).left.hom ≫ q n =
      (resolutionBase τ φ (op ⦋n⦌)).hom := by
    rw [← sectionsResolutionBase_comp_comparison]
    refine NatTrans.ext (funext fun U => CommRingCat.hom_ext (RingHom.ext fun a => ?_))
    apply congrArg (fun z => (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U z)
    refine (he U n (((P).obj (op ⦋n⦌)).left.hom.app U a)).trans ?_
    have hc : t U n (((P).obj (op ⦋n⦌)).left.hom.app U a) =
        algebraMap (A.obj.obj U) (standardTower.{w,w} _ (T U) (n+1)) a :=
      (congrArg (fun z => eqToHom (h U (n+1)) z)
        (presheafPolynomialStageMapAuxC' φ.hom U.unop n a)).trans
          ((eqToHom (h U (n+1))).hom.commutes a)
    rw [hc]
    exact (eqToHom (r U n).symm).hom.commutes a
  have hf (n : ℕ) (i : Fin (n+2)) :
      ((P).δ i).left.right ≫ q n = q (n+1) ≫ ((S).left.δ i).right.hom := by
    refine NatTrans.ext (funext fun U => CommRingCat.hom_ext (RingHom.ext fun x => ?_))
    refine Eq.trans ?_ (resolutionSectionsComparison_naturality_apply τ φ U
      (SimplexCategory.δ i).op ((e (n+1)).hom.app U x))
    apply congrArg (fun z => ((resolutionSectionsComparison τ φ U).app (op ⦋n⦌)).hom z)
    refine (he U n _).trans ?_
    refine Eq.trans ?_ (Stacks.CommAlgCat.standardResolution_delta_apply _ (T U) n i
      ((e (n+1)).hom.app U x)).symm
    have htx : eqToHom (r U (n+1)) ((e (n+1)).hom.app U x) = t U (n+1) x :=
      (congrArg (fun z => eqToHom (r U (n+1)) z) (he U (n+1) x)).trans
        (Stacks.CommAlgCat.eqToHom_eqToHom_apply _ _ _)
    refine Eq.trans ?_ (congrArg (fun z => eqToHom (r U n).symm
      (standardTowerFace.{w,w} _ (T U) (n+1) i z)) htx.symm)
    apply congrArg (fun z => eqToHom (r U n).symm z)
    exact (congrArg (fun z => eqToHom (h U (n+1)) z)
      (presheafPolynomialStageEquiv_face φ.hom (V := U.unop) n i x)).trans
        (ConcreteCategory.congr_hom (stageFaceTransport _ (T U) (h U) (n+1) i)
          (PresheafPolynomial.stageEquiv φ.hom U (n+2) x))
  refine ⟨h, q, fun n U x => congrArg (fun z =>
    (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U z) (he U n x),
    fun n => by dsimp only [q]; infer_instance,
    fun n => by dsimp only [q]; infer_instance, hb, ?_, hf⟩
  intro n
  induction n with
  | zero =>
    refine NatTrans.ext (funext fun U => CommRingCat.hom_ext ?_)
    apply MvPolynomial.ringHom_ext (σ := B.obj.obj U) (R := A.obj.obj U)
    · intro a
      have ha := congrArg (fun k : A.obj ⟶ B.obj => k.app U a)
        (show ((P).obj (op ⦋0⦌)).left.hom ≫ q 0 ≫
            (resolutionAugmentation τ φ (op ⦋0⦌)).hom =
            ((P).obj (op ⦋0⦌)).left.hom ≫ ((P).obj (op ⦋0⦌)).hom.right by
          rw [← Category.assoc, hb, Under.w ((P).obj (op ⦋0⦌)).hom]
          exact congrArg (fun k : A ⟶ B => k.hom) (Under.w ((S).hom.app (op ⦋0⦌))))
      exact ha
    · intro b
      refine (resolutionAugmentation_resolutionSectionsComparison τ φ U (op ⦋0⦌)
        ((e 0).hom.app U (MvPolynomial.X b))).trans ?_
      have hx : t U 0 (MvPolynomial.X b) = MvPolynomial.X b := by
        change MvPolynomial.rename (id : B.obj.obj U → B.obj.obj U)
          (MvPolynomial.X b : MvPolynomial _ (A.obj.obj U)) = _
        exact MvPolynomial.rename_X _ _
      have hxb := (he U 0 (MvPolynomial.X b)).trans
        (congrArg (fun z => eqToHom (r U 0).symm z) hx)
      refine (congrArg (fun z => Stacks.CommAlgCat.standardResolutionAugmentationHom
        (A.obj.obj U) (T U) (op ⦋0⦌) z) hxb).trans ?_
      exact (Stacks.CommAlgCat.standardResolution_augmentation_X _ (T U) b).trans
        (presheafCotangentAugmentedStages_zero_hom_X φ.hom U b).symm
  | succ n ih =>
    let i : Fin (n+2) := 0
    have ha : ((S).left.δ i).right.hom ≫ (resolutionAugmentation τ φ (op ⦋n⦌)).hom =
        (resolutionAugmentation τ φ (op ⦋n+1⦌)).hom :=
      congrArg (fun k => k.right.hom) (((S).hom.naturality (SimplexCategory.δ i).op).trans
        (Category.comp_id _))
    rw [← ha, ← Category.assoc, ← hf, Category.assoc, ih]
    exact congrArg (fun k => k.right) (Over.w ((P).δ i))

end

section

local notation "P" => presheafCotangentAugmentedStages φ.hom
local notation "Ω" => cotangentSimplicialModule τ φ

open PresheafOfModulesOfCommRing.DifferentialsConstruction

/-- Agreement on the sheafified universal differentials suffices in any degree. -/
private theorem cotangentTerm_ext (n : ℕ) {M : SheafOfModules.{w} (ringCatSheaf B)}
    {f g : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ⟶ M}
    (h : ∀ (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
      f.val.app (op V) (cotangentSheafGenerator φ n V x) =
      g.val.app (op V) (cotangentSheafGenerator φ n V x)) : f = g := by
  let adj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (ringCatSheaf B).obj)
  let T := (P).obj (op ⦋n⦌)
  apply (adj.homEquiv (PresheafCotangent.augmentedModule T) M).injective
  apply PresheafCotangent.augmentedModule_hom_ext T
  intro U x
  have hx := cotangentSheafGenerator_eq φ n U.unop x
  exact (congrArg (fun z => f.val.app U z) hx.symm).trans
    ((h U.unop x).trans (congrArg (fun z => g.val.app U z) hx))

attribute [local instance] moduleOfSections

/-- A locally bijective comparison of augmented stages induces an isomorphism on the
sheafified base-changed differentials, characterized on every polynomial differential. -/
private theorem cotangentTermComparison_exists (n : ℕ)
    (q : ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj)
    [Presheaf.IsLocallyInjective τ q] [Presheaf.IsLocallySurjective τ q]
    (hb : ((P).obj (op ⦋n⦌)).left.hom ≫ q = (resolutionBase τ φ (op ⦋n⦌)).hom)
    (ha : q ≫ (resolutionAugmentation τ φ (op ⦋n⦌)).hom = ((P).obj (op ⦋n⦌)).hom.right) :
    ∃ e : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ≅ (Ω).object.obj (op ⦋n⦌),
      ∀ (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
      e.hom.val.app (op V) (cotangentSheafGenerator φ n V x) =
        ((Ω).universalDerivation (op ⦋n⦌)).d (q.app (op V) x) := by
  let T := (P).obj (op ⦋n⦌)
  let adj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 (ringCatSheaf B).obj)
  let β : T.left.right ⟶ B.obj := T.hom.right
  let α := Functor.whiskerRight β (forget₂ CommRingCat RingCat.{w})
  let adj' := PresheafOfModules.pullbackPushforwardAdjunction (F := 𝟭 C)
    (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w})
    (S := T.left.right ⋙ forget₂ CommRingCat RingCat.{w}) α
  have base (U : Cᵒᵖ) (a : A.obj.obj U) :
      q.app U (T.left.hom.app U a) = (resolutionBase τ φ (op ⦋n⦌)).hom.app U a :=
    congrArg (fun k => k.app U a) hb
  have aug (U : Cᵒᵖ) (x : T.left.right.obj U) :
      (resolutionAugmentation τ φ (op ⦋n⦌)).hom.app U (q.app U x) = β.app U x :=
    congrArg (fun k => k.app U x) ha
  let D := (Ω).universalDerivation (op ⦋n⦌)
  let M₀ : targetModules τ B := (Ω).object.obj (op ⦋n⦌)
  let d : PresheafOfModulesOfCommRing.Derivation'
      ((PresheafOfModules.pushforward.{w} (F := 𝟭 C)
        (R := B.obj ⋙ forget₂ CommRingCat RingCat.{w}) α).obj M₀.val) T.left.hom :=
    { d := fun {U} => (D.d (X := U)).comp (q.app U).hom.toAddMonoidHom
      d_mul := fun {U} x y => by
        change D.d (q.app U (x*y)) =
          β.app U x • (show M₀.val.obj U from D.d (q.app U y)) +
          β.app U y • (show M₀.val.obj U from D.d (q.app U x))
        rw [map_mul, ← aug, ← aug]
        exact D.d_mul _ _
      d_map := fun {U V} g x =>
        (congrArg D.d (NatTrans.naturality_apply q g x)).trans (D.d_map g _)
      d_app := fun {U} a => (congrArg D.d (base U a)).trans (D.d_app a) }
  -- Transpose the restricted derivation first along base change and then sheafification.
  let E₁ := adj'.homEquiv (relativeDifferentials' T.left.hom) M₀.val
  let E₂ := adj.homEquiv (PresheafCotangent.augmentedModule T) M₀
  let p := E₁.symm ((isUniversal' T.left.hom).desc d)
  let f : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ⟶ M₀ := E₂.symm p
  have hf (V : C) (x : T.left.right.obj (op V)) :
      f.val.app (op V) (cotangentSheafGenerator φ n V x) = D.d (q.app (op V) x) := by
    refine (congrArg (fun z => f.val.app (op V) z)
      (cotangentSheafGenerator_eq φ n V x)).trans ?_
    have h₁ : E₂ f = p := E₂.apply_symm_apply p
    have h₂ : E₁ p = (isUniversal' T.left.hom).desc d := E₁.apply_symm_apply _
    exact (congrArg (fun k => k.app (op V) (PresheafCotangent.generator T (op V) x)) h₁).trans
      ((congrArg (fun k => k.app (op V) ((derivation' T.left.hom).d x)) h₂).trans
        (PresheafOfModulesOfCommRing.Derivation.congr_d ((isUniversal' T.left.hom).fac d) x))
  -- In the reverse direction, local bijectivity gives a unique extension to the sheaf.
  have hu (M : targetModules τ B) (k : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ⟶ M) :
      ∃! L : resolutionDerivations τ φ (op ⦋n⦌) M,
        ∀ (U : Cᵒᵖ) (x : T.left.right.obj U),
          L.d (q.app U x) = k.val.app U (cotangentSheafGenerator φ n U.unop x) := by
    let d' := (derivation' T.left.hom).postcomp
      (adj'.homEquiv (relativeDifferentials' T.left.hom) M.val
        (adj.homEquiv (PresheafCotangent.augmentedModule T) M k))
    have hd (U : Cᵒᵖ) (x : T.left.right.obj U) :
        d'.d x = k.val.app U (cotangentSheafGenerator φ n U.unop x) := by
      exact congrArg (fun z => k.val.app U z) (cotangentSheafGenerator_eq φ n U.unop x).symm
    have : Presheaf.IsLocallySurjective τ (𝟙 A.obj) :=
      Presheaf.isLocallySurjective_of_surjective τ _ fun _ x => ⟨x, rfl⟩
    have hx : ∃! L : resolutionDerivations τ φ (op ⦋n⦌) M,
        ∀ (U : Cᵒᵖ) (x : T.left.right.obj U), L.d (q.app U x) = d'.d x := by
      refine Stacks.AlgebraicGeometry.SheafOfModules.existsUnique_derivation_extension.{w} τ
        q T.left.hom (resolutionBase τ φ (op ⦋n⦌)).hom (𝟙 A.obj) base
        (M := ((SheafOfModules.restrictScalars
          (resolutionAugmentationRing τ φ (op ⦋n⦌))).obj M).val)
        ((SheafOfModules.restrictScalars (resolutionAugmentationRing τ φ (op ⦋n⦌))).obj M).isSheaf
        (fun {_} => d'.d) ?_ (fun g x => d'.d_map g x) (fun a => d'.d_app a)
      intro U x y
      change d'.d (x*y) =
        (resolutionAugmentation τ φ (op ⦋n⦌)).hom.app U (q.app U x) •
          (show M.val.obj U from d'.d y) +
        (resolutionAugmentation τ φ (op ⦋n⦌)).hom.app U (q.app U y) •
          (show M.val.obj U from d'.d x)
      rw [aug, aug]
      exact d'.d_mul x y
    obtain ⟨L, hL, huniq⟩ := hx
    exact ⟨L, fun U x => (hL U x).trans (hd U x),
      fun L' hL' => huniq L' fun U x => (hL' U x).trans (hd U x).symm⟩
  let E := (Ω).derivationEquiv (op ⦋n⦌)
  obtain ⟨L, hL, _⟩ := hu ((cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌)) (𝟙 _)
  let g := (E _).symm L
  have hfg : f ≫ g = 𝟙 _ := by
    apply cotangentTerm_ext φ n
    intro V x
    change g.val.app (op V) (f.val.app (op V) (cotangentSheafGenerator φ n V x)) = _
    rw [hf]
    exact (derivationEquiv_val_app τ φ _ _ g _ _).symm.trans
      ((PresheafOfModulesOfCommRing.Derivation.congr_d ((E _).apply_symm_apply L) _).trans
        (hL (op V) x))
  refine ⟨⟨f, g, hfg, ?_⟩, hf⟩
  apply (E _).injective
  have test (b : M₀ ⟶ M₀) (hb' : f ≫ b = f) (U : Cᵒᵖ) (x : T.left.right.obj U) :
      (E _ b).d (q.app U x) = f.val.app U (cotangentSheafGenerator φ n U.unop x) := by
    refine (derivationEquiv_val_app τ φ _ _ b _ _).trans ?_
    exact (congrArg (fun z => b.val.app U z) (hf U.unop x).symm).trans
      (congrArg (fun k => k.val.app U (cotangentSheafGenerator φ n U.unop x)) hb')
  have hfgf : f ≫ g ≫ f = f :=
    (Category.assoc f g f).symm.trans
      ((congrArg (fun k => k ≫ f) hfg).trans (Category.id_comp f))
  exact (hu _ f).unique (test _ hfgf)
    (test _ (Category.comp_id _))

/-- The two cotangent complexes agree in every simplicial degree, compatibly
with the faces and with the sectionwise polynomial generators. -/
private theorem cotangentFaceComparison_exists :
    ∃ (h : ∀ (U : Cᵒᵖ) (n : ℕ), stage (A.obj.obj U) (sectionsAlgebra τ φ U) n =
        standardTower.{w,w} (A.obj.obj U) (sectionsAlgebra τ φ U) n)
      (q : ∀ n : ℕ, ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj)
      (e : ∀ n : ℕ, (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ≅
        (Ω).object.obj (op ⦋n⦌)),
      (∀ (n : ℕ) (U : Cᵒᵖ) (x : ((P).obj (op ⦋n⦌)).left.right.obj U),
        (q n).app U x = (sectionsResolutionComparison τ φ (op ⦋n⦌)).app U
          (eqToHom (standardResolution_obj_eq_standardTower.{w,w} _ (sectionsAlgebra τ φ U) n).symm
            (eqToHom (h U (n+1)) (PresheafPolynomial.stageEquiv φ.hom U (n+1) x)))) ∧
      (∀ n, ((P).obj (op ⦋n⦌)).left.hom ≫ q n = (resolutionBase τ φ (op ⦋n⦌)).hom) ∧
      (∀ (n : ℕ) (i : Fin (n+2)), ((P).δ i).left.right ≫ q n =
        q (n+1) ≫ ((standardResolution τ φ).left.δ i).right.hom) ∧
      (∀ (n : ℕ) (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
        (e n).hom.val.app (op V) (cotangentSheafGenerator φ n V x) =
          ((Ω).universalDerivation (op ⦋n⦌)).d ((q n).app (op V) x)) ∧
      (∀ (n : ℕ) (i : Fin (n+2)), (e (n+1)).hom ≫ (Ω).object.δ i =
        (cotangentSimplicialModuleOfSheafMap φ).δ i ≫ (e n).hom) := by
  obtain ⟨h, q, hq, hli, hls, hb, ha, hf⟩ := cotangentResolutionComparison_exists φ
  have he (n : ℕ) : ∃ e : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ≅
      (Ω).object.obj (op ⦋n⦌), ∀ (V : C) (x : ((P).obj (op ⦋n⦌)).left.right.obj (op V)),
      e.hom.val.app (op V) (cotangentSheafGenerator φ n V x) =
        ((Ω).universalDerivation (op ⦋n⦌)).d ((q n).app (op V) x) := by
    have := hli n
    have := hls n
    exact cotangentTermComparison_exists φ n (q n) (hb n) (ha n)
  choose e he using he
  have hface (n : ℕ) (i : Fin (n+2)) :
      (e (n+1)).hom ≫ (Ω).object.δ i =
        (cotangentSimplicialModuleOfSheafMap φ).δ i ≫ (e n).hom := by
    apply cotangentTerm_ext φ (n+1)
    intro V x
    let θ := (SimplexCategory.δ i).op
    let y := (q (n+1)).app (op V) x
    have hδ : ((Ω).object.δ i).val.app (op V)
          (((Ω).universalDerivation (op ⦋n+1⦌)).d y) =
        ((Ω).universalDerivation (op ⦋n⦌)).d
          (((standardResolution τ φ).left.δ i).right.hom.app (op V) y) := by
      have h := derivationEquiv_delta τ φ n ((Ω).object.obj (op ⦋n⦌)) i (𝟙 _) (op V) y
      rw [Category.comp_id, derivationEquiv_val_app] at h
      exact h
    refine (congrArg (fun z =>
      ((Ω).object.δ i).val.app (op V) z) (he (n+1) V x)).trans ?_
    refine hδ.trans ?_
    refine Eq.trans ?_ (congrArg (fun z => (e n).hom.val.app (op V) z)
      (cotangentSheafGenerator_map φ θ V x)).symm
    refine Eq.trans ?_ (he n V _).symm
    exact congrArg ((Ω).universalDerivation (op ⦋n⦌)).d
      (congrArg (fun k => k.app (op V) x) (hf n i)).symm
  exact ⟨h, q, e, hq, hb, hf, he, hface⟩

/-- The comparison in the three degrees around -1, including its effect on the
middle term. This suffices for comparison of cycles and homology. -/
private theorem cotangentShortComparison_exists :
    ∃ (q : ∀ n : ℕ, ((P).obj (op ⦋n⦌)).left.right ⟶ (resolutionTerm τ φ (op ⦋n⦌)).obj)
      (e : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋1⦌) ≅ (Ω).object.obj (op ⦋1⦌))
      (c : (cotangentCochainComplexOfSheafMap φ).sc (-1) ≅ (cotangentComplex τ φ).sc (-1)),
      ((P).obj (op ⦋0⦌)).left.hom ≫ q 0 = (resolutionBase τ φ (op ⦋0⦌)).hom ∧
      (∀ i : Fin 2, ((P).δ i).left.right ≫ q 0 =
        q 1 ≫ ((standardResolution τ φ).left.δ i).right.hom) ∧
      (∀ (V : C) (x : ((P).obj (op ⦋1⦌)).left.right.obj (op V)),
        e.hom.val.app (op V) (cotangentSheafGenerator φ 1 V x) =
          ((Ω).universalDerivation (op ⦋1⦌)).d ((q 1).app (op V) x)) ∧
      (((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
          (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv ≫
        c.hom.τ₂ ≫ (cotangentComplex_degreeIso τ φ 1).hom = e.hom := by
  obtain ⟨_, q, e, _, hb, hf, he, hface⟩ := cotangentFaceComparison_exists φ
  let K := cotangentCochainComplexOfSheafMap φ
  let L : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ := cotangentComplex τ φ
  let Y : SimplicialObject (SheafOfModules.{w} (ringCatSheaf B)) :=
    (Ω).object
  let a (n : ℕ) : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) ≅
      Y.obj (op ⦋n⦌) := e n
  let u (n : ℕ) : K.X (-(n : ℤ)) ≅ (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋n⦌) :=
    ((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f n = -(n : ℤ) by rfl)
  let v (n : ℕ) : L.X (-(n : ℤ)) ≅ Y.obj (op ⦋n⦌) := cotangentComplex_degreeIso τ φ n
  let t (n : ℕ) := u n ≪≫ a n ≪≫ (v n).symm
  have hd (n : ℕ) :
      (a (n+1)).hom ≫ AlgebraicTopology.AlternatingFaceMapComplex.objD Y n =
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n ≫ (a n).hom := by
    have hD : ((AlgebraicTopology.alternatingFaceMapComplex _).obj
        (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n =
        ∑ i : Fin (n+2), (-1 : ℤ) ^ (i : ℕ) • (cotangentSimplicialModuleOfSheafMap φ).δ i :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ n
    rw [hD, AlgebraicTopology.AlternatingFaceMapComplex.objD,
      Preadditive.comp_sum, Preadditive.sum_comp]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp]
    exact congrArg (fun z => (-1 : ℤ) ^ (i : ℕ) • z) (hface n i)
  have comm (n : ℕ) :
      (t (n+1)).hom ≫ L.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) =
        K.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) ≫ (t n).hom := by
    have hk : K.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) = (u (n+1)).hom ≫
        ((AlgebraicTopology.alternatingFaceMapComplex _).obj
          (cotangentSimplicialModuleOfSheafMap φ)).d (n+1) n ≫ (u n).inv :=
      HomologicalComplex.extend_d_eq _ _ _ _
    have hl : L.d (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) = (v (n+1)).hom ≫
        AlgebraicTopology.AlternatingFaceMapComplex.objD Y n ≫ (v n).inv :=
      cotangentComplex_d τ φ n
    rw [hk, hl]
    simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc (a (n+1)).hom, hd, Category.assoc]
  have hp : (ComplexShape.up ℤ).prev (-1) = -2 :=
    ComplexShape.prev_eq' _ (by rfl)
  have hn : (ComplexShape.up ℤ).next (-1) = 0 :=
    ComplexShape.next_eq' _ (by rfl)
  let c' : K.sc' (-2) (-1) 0 ≅ L.sc' (-2) (-1) 0 :=
    ShortComplex.isoMk (t 2) (t 1) (t 0) (comm 1) (comm 0)
  let c : K.sc (-1) ≅ L.sc (-1) :=
    K.isoSc' _ _ _ hp hn ≪≫ c' ≪≫ (L.isoSc' _ _ _ hp hn).symm
  refine ⟨q, e 1, c, hb 0, hf 0, he 1, ?_⟩
  change (u 1).inv ≫ (𝟙 _ ≫ (t 1).hom ≫ 𝟙 _) ≫ (v 1).hom = (a 1).hom
  rw [Category.id_comp, Category.comp_id]
  simp only [t, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

end

section
open Stacks.Sites.Conormal
open Stacks.Deformation.ToposThickening.CotangentObstruction

variable [Presheaf.IsLocallySurjective τ φ.hom]

omit [HasWeakSheafify τ AddCommGrpCat.{w}] in
/-- Identifying the kernel with the restriction of a target module identifies the conormal
sheaf with that module. Restriction of scalars is fully faithful for a local surjection. -/
private theorem conormalKernelIdentification
    (J : SheafOfModules.{w} (ringCatSheaf B))
    (m : (SheafOfModules.restrictScalars
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ)).obj J ⟶
        SheafOfModules.unit (ringCatSheaf A))
    (inj : ∀ V : C, Function.Injective (m.val.app (op V)))
    (ker : ∀ (V : C) (a : A.obj.obj (op V)),
      φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (m.val.app (op V))) :
    ∃ e : Stacks.Sites.Conormal.conormalSheaf.{w,w,w,w} τ A B φ ≅ J,
      ∀ (V : C) (s : J.val.obj (op V)) (x : kernelIdeal φ.hom (op V)),
        x.val = m.val.app (op V) s →
          e.hom.val.app (op V) (conormalClass.{w,w,w,w} τ A A B (𝟙 A) φ (op V) x) = s := by
  let α := presentationRingHom.{w,w,w} τ φ
  let F := SheafOfModules.restrictScalars.{w} α
  let p := presentationModuleHom.{w,w,w} τ α
  -- Since the kernel is a restricted B-module, it is already killed by the kernel ideal.
  let J' : targetModules τ B := J
  let m' : F.obj J' ⟶ SheafOfModules.unit (Stacks.SheafOfModules.Tensor.ringSheaf A) := m
  have hp : m' ≫ p = 0 := by
    refine SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
      ModuleCat.hom_ext (LinearMap.ext fun s => ?_))
    exact (ker U.unop _).mpr ⟨s, rfl⟩
  let k := Stacks.SheafOfModules.kerLift (g := p) m' hp
  have : HasSheafify τ AddCommGrpCat.{w} := hasSheafifyAddCommGrpCat.{w,w,w} τ
  have : IsIso k := by
    apply Stacks.SheafOfModules.isIso_of_bijective_app
    intro U
    constructor
    · intro s t h
      exact inj U.unop (congrArg Subtype.val h)
    · intro x
      obtain ⟨s, hs⟩ := (ker U.unop x.val).mp x.property
      exact ⟨s, Subtype.ext hs⟩
  let i : F.obj J' ≅ idealSheaf.{w,w,w} τ α := asIso k
  have : Sheaf.IsLocallySurjective α :=
    (Presheaf.isLocallySurjective_iff_whisker_forget τ α.hom).mpr
      ((Presheaf.isLocallySurjective_iff_whisker_forget τ φ.hom).mp inferInstance)
  obtain ⟨ff⟩ :=
    Stacks.SheafOfModules.ChangeOfRings.restrictScalars_fullyFaithful_of_isLocallySurjective.{w} α
  let N := Stacks.Sites.Conormal.conormalSheaf.{w,w,w,w} τ A B φ
  let E (M : targetModules τ B) := conormalHomEquiv.{w,w,w} τ φ M
  have nat (M L : targetModules τ B) (a : N ⟶ M) (b : M ⟶ L) :
      E L (a ≫ b) = E M a ≫ F.map b :=
    conormalHomEquivOf_comp.{w,w,w} τ φ α rfl M L a b
  let f : N ⟶ J' := (E J').symm i.inv
  let g : J' ⟶ N := ff.preimage (i.hom ≫ E N (𝟙 N))
  have hf : E J' f = i.inv := (E J').apply_symm_apply _
  have hg : F.map g = i.hom ≫ E N (𝟙 N) := ff.map_preimage _
  refine ⟨⟨f, g, ?_, ?_⟩, ?_⟩
  · apply (E N).injective
    refine (nat J' N f g).trans ?_
    rw [hf, hg, Iso.inv_hom_id_assoc]
  · apply ff.map_injective
    change F.map (g ≫ f) = F.map (𝟙 J')
    rw [Functor.map_comp, hg, Category.assoc, ← nat, Category.id_comp, hf,
      Iso.hom_inv_id]
    exact (F.map_id J').symm
  · intro V s x hx
    have hv : i.hom.val.app (op V) s = idealSection.{w,w,w} τ φ (op V) x :=
      Subtype.ext hx.symm
    have hi : i.hom ≫ E J' f = 𝟙 _ := by rw [hf, Iso.hom_inv_id]
    have hs : (E J' f).val.app (op V) (i.hom.val.app (op V) s) = s :=
      congrArg (fun l => l.val.app (op V) s) hi
    rw [hv] at hs
    exact hs

omit [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] in
/-- In the standard resolution, a cycle represented by a difference of differentials
with equal second faces and first faces differing by a base section has the conormal
class of that section. -/
private theorem conormalClass_of_faces [τ.WEqualsLocallyBijective CommRingCat.{w}]
    (U : Cᵒᵖ) (a : kernelIdeal φ.hom U)
    (x y : (resolutionTerm τ φ (op ⦋1⦌)).obj.obj U)
    (h₀ : faceSections τ φ 0 U x - faceSections τ φ 0 U y =
      (resolutionBase τ φ (op ⦋0⦌)).hom.app U a.val)
    (h₁ : faceSections τ φ 1 U x = faceSections τ φ 1 U y)
    (z : ((cotangentComplex τ φ).cycles (-1)).val.obj U)
    (hz : ((cotangentComplex τ φ).iCycles (-1) ≫
        (cotangentComplex_degreeIso τ φ 1).hom).val.app U z =
      (show ((cotangentSimplicialModule τ φ).object.obj (op ⦋1⦌)).val.obj U from
        ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d x) -
      (show ((cotangentSimplicialModule τ φ).object.obj (op ⦋1⦌)).val.obj U from
        ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d y)) :
    ((cotangentComplex τ φ).homologyπ (-1) ≫
      (cotangentComplexHomologyNegOneIsoConormal τ φ).hom).val.app U z =
        conormalClass.{w,w,w,w} τ A A B (𝟙 A) φ U a := by
  let b := resolutionBase τ φ (op ⦋0⦌)
  let p := resolutionAugmentation τ φ (op ⦋0⦌)
  let j := conormalSheafMapOfFac.{w,w,w,w} τ B A (resolutionTerm τ φ (op ⦋0⦌))
    φ p b (resolutionBase_comp_resolutionAugmentation φ)
  have : Mono j := mono_conormalSheafMapOfFac_resolutionBase φ
  apply Stacks.SheafOfModules.injective_app_of_mono j U
  have h := congrArg (fun k => k.val.app U z)
    (homologyπ_conormalIso_hom_conormalSheafMapOfFac φ)
  refine h.trans ?_
  change (naiveComparisonNegOne τ φ).val.app U
    (((cotangentComplex τ φ).iCycles (-1) ≫ (cotangentComplex_degreeIso τ φ 1).hom).val.app U z) = _
  rw [hz, map_sub, naiveComparisonNegOne_conormalClass, naiveComparisonNegOne_conormalClass,
    ← conormalClassSection_sub]
  refine Eq.trans ?_ (conormalSheafMapOfFac_conormalClass.{w,w,w,w} τ A B A
    (resolutionTerm τ φ (op ⦋0⦌)) (𝟙 A) b φ p b
    (resolutionBase_comp_resolutionAugmentation φ) U a).symm
  apply congrArg (conormalClassSection τ φ U)
  apply Subtype.ext
  change (faceDifference τ φ U x).val - (faceDifference τ φ U y).val = b.hom.app U a.val
  rw [faceDifference_coe, faceDifference_coe, h₁, sub_sub_sub_cancel_right]
  exact h₀

end

open Stacks.Sites.Conormal

/-- For a locally surjective map `φ : A → B` of ring sheaves whose kernel is identified,
by an injective `A`-linear map `m`, with a `B`-module `J` of square zero, the
degree `-1` cohomology of the polynomial-resolution cotangent complex is `J`. The
identification sends the class of the cycle `X(C(m s)) - X(C(0))` (degree-one generators,
reindexed to cohomological degree `-1`) to `s`, and is unique with this property. -/
@[blueprint "cotangent_conormal_homology"]
theorem cotangentConormalHomology_existsUnique
    (J : SheafOfModules.{w} (ringCatSheaf B))
    (m : (SheafOfModules.restrictScalars
      ((sheafCompose τ (forget₂ CommRingCat RingCat.{w})).map φ)).obj J ⟶
        SheafOfModules.unit (ringCatSheaf A))
    (_surj : Sheaf.IsLocallySurjective φ)
    (_inj : ∀ V : C, Function.Injective (m.val.app (op V)))
    (_ker : ∀ (V : C) (a : A.obj.obj (op V)),
      φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (m.val.app (op V)))
    (_sq : ∀ (V : C) (s t : J.val.obj (op V)),
      @Mul.mul (A.obj.obj (op V)) inferInstance
        (m.val.app (op V) s) (m.val.app (op V) t) = 0) :
    let K := cotangentCochainComplexOfSheafMap φ
    let e₁ := (((AlgebraicTopology.alternatingFaceMapComplex _).obj
      (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
        (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv
    ∃! e : K.homology (-1) ≅ J,
      ∀ (V : C) (s : J.val.obj (op V)),
        ∃ z : (K.cycles (-1)).val.obj (op V),
          (K.iCycles (-1)).val.app (op V) z =
            e₁.val.app (op V)
              (cotangentSheafGenerator φ 1 V
                  (MvPolynomial.X (MvPolynomial.C (m.val.app (op V) s))) -
                cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) ∧
          (K.homologyπ (-1) ≫ e.hom).val.app (op V) z = s := by
  have hex : ∃ e : (cotangentCochainComplexOfSheafMap φ).homology (-1) ≅ J,
      ∀ (V : C) (s : J.val.obj (op V)),
        ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles (-1)).val.obj (op V),
          ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V) z =
            (((AlgebraicTopology.alternatingFaceMapComplex _).obj
              (cotangentSimplicialModuleOfSheafMap φ)).extendXIso ComplexShape.embeddingDownNat
                (show ComplexShape.embeddingDownNat.f 1 = -1 by rfl)).inv.val.app (op V)
              (cotangentSheafGenerator φ 1 V
                  (MvPolynomial.X (MvPolynomial.C (m.val.app (op V) s))) -
                cotangentSheafGenerator φ 1 V (MvPolynomial.X (MvPolynomial.C 0))) ∧
          ((cotangentCochainComplexOfSheafMap φ).homologyπ (-1) ≫ e.hom).val.app (op V) z = s := by
    have : Presheaf.IsLocallySurjective τ φ.hom := _surj
    have : τ.WEqualsLocallyBijective CommRingCat.{w} :=
      wEqualsLocallyBijective_commRingCat.{w,w,w} τ
    obtain ⟨q, e, c, hb, hf, he, hc⟩ := cotangentShortComparison_exists φ
    obtain ⟨j, hj⟩ := conormalKernelIdentification φ J m _inj _ker
    let K := cotangentCochainComplexOfSheafMap φ
    let L : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ := cotangentComplex τ φ
    let c : K.sc (-1) ≅ L.sc (-1) := c
    let N : SheafOfModules.{w} (ringCatSheaf B) := Stacks.Sites.Conormal.conormalSheaf.{w,w,w,w} τ A B φ
    let u : L.homology (-1) ≅ N := cotangentComplexHomologyNegOneIsoConormal τ φ
    let j : N ≅ J := j
    let v : K.homology (-1) ≅ L.homology (-1) := ShortComplex.homologyMapIso c
    let r : K.cycles (-1) ⟶ L.cycles (-1) := ShortComplex.cyclesMap c.hom
    have hπ : K.homologyπ (-1) ≫ v.hom = r ≫ L.homologyπ (-1) :=
      ShortComplex.homologyπ_naturality c.hom
    have hi : r ≫ L.iCycles (-1) = K.iCycles (-1) ≫ c.hom.τ₂ :=
      ShortComplex.cyclesMap_i c.hom
    refine ⟨v ≪≫ u ≪≫ j, ?_⟩
    intro V s
    let U := op V
    let a : A.obj.obj U := m.val.app U s
    have ha : φ.hom.app U a = 0 := (_ker V a).mpr ⟨s, rfl⟩
    let b : kernelIdeal φ.hom U := ⟨a, RingHom.mem_ker.mpr ha⟩
    obtain ⟨z, hz⟩ := cotangentConormalCycle_exists φ V a ha
    refine ⟨z, hz, ?_⟩
    let X (t : A.obj.obj U) :
        ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋1⦌)).left.right.obj U :=
      MvPolynomial.X (MvPolynomial.C t)
    let x (t : A.obj.obj U) := (q 1).app U (X t)
    have hface (i : Fin 2) (t : A.obj.obj U) : faceSections τ φ i U (x t) =
        (q 0).app U (((presheafCotangentAugmentedStages φ.hom).map
          (SimplexCategory.δ i).op).left.right.app U (X t)) :=
      congrArg (fun k => k.app U (X t)) (hf i).symm
    have h₀ (t : A.obj.obj U) : faceSections τ φ 0 U (x t) =
        (resolutionBase τ φ (op ⦋0⦌)).hom.app U t := by
      refine (hface 0 t).trans ?_
      exact (congrArg (fun p => (q 0).app U p)
        (presheafCotangentAugmentedStages_δ_zero_X φ.hom U (MvPolynomial.C t))).trans
          (congrArg (fun k => k.app U t) hb)
    have h₁ (t : A.obj.obj U) : faceSections τ φ 1 U (x t) =
        (q 0).app U (MvPolynomial.X (φ.hom.app U t)) := by
      refine (hface 1 t).trans ?_
      have ht : ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom.right.app U
          (MvPolynomial.C t) = φ.hom.app U t :=
        congrArg (fun k : A.obj ⟶ B.obj => k.app U t)
          (Under.w ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom)
      exact congrArg (fun p => (q 0).app U p)
        ((presheafCotangentAugmentedStages_δ_one_X φ.hom U (MvPolynomial.C t)).trans
          (congrArg MvPolynomial.X ht))
    let z' := r.val.app U z
    let Y : SheafOfModules.{w} (ringCatSheaf B) :=
      (cotangentSimplicialModule τ φ).object.obj (op ⦋1⦌)
    let d : L.X (-1) ≅ Y := cotangentComplex_degreeIso τ φ 1
    have hz' : (L.iCycles (-1) ≫ d.hom).val.app U z' =
        (show Y.val.obj U from
          ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d (x a)) -
        (show Y.val.obj U from
          ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d (x 0)) := by
      have ht : r ≫ L.iCycles (-1) ≫ d.hom =
          K.iCycles (-1) ≫ c.hom.τ₂ ≫ d.hom := by rw [← Category.assoc, hi, Category.assoc]
      refine (congrArg (fun k => k.val.app U z) ht).trans ?_
      refine (congrArg (fun y => (c.hom.τ₂ ≫ d.hom).val.app U y) hz).trans ?_
      let w := cotangentSheafGenerator φ 1 V (X a) - cotangentSheafGenerator φ 1 V (X 0)
      refine (congrArg (fun k => k.val.app U w) hc).trans ?_
      let e' : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋1⦌) ≅ Y := e
      refine (map_sub (e'.hom.val.app U).hom
        (cotangentSheafGenerator φ 1 V (X a)) (cotangentSheafGenerator φ 1 V (X 0))).trans ?_
      exact congrArg₂ (fun x y : Y.val.obj U => x - y) (he V (X a)) (he V (X 0))
    have hclass := conormalClass_of_faces φ U b (x a) (x 0)
      (by rw [h₀, h₀, map_zero, sub_zero])
      (by rw [h₁, h₁, ha, map_zero]) z' hz'
    have hv : K.homologyπ (-1) ≫ (v ≪≫ u ≪≫ j).hom =
        r ≫ (L.homologyπ (-1) ≫ u.hom) ≫ j.hom := by
      rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, hπ]
      simp only [Category.assoc]
    exact (congrArg (fun k => k.val.app U z) hv).trans
      ((congrArg (fun y => j.hom.val.app U y) hclass).trans (hj V s b rfl))
  obtain ⟨e, he⟩ := hex
  refine ⟨e, he, ?_⟩
  intro e' he'
  apply Iso.ext
  apply (Iso.inv_eq_inv e' e).mp
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro s
  obtain ⟨z, hz, hze⟩ := he U.unop s
  obtain ⟨z', hz', hze'⟩ := he' U.unop s
  have hzz : z = z' := by
    apply Stacks.SheafOfModules.injective_app_of_mono
      ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)) U
    exact hz.trans hz'.symm
  subst z'
  change e.hom.val.app U
    (((cotangentCochainComplexOfSheafMap φ).homologyπ (-1)).val.app U z) = s at hze
  change e'.hom.val.app U
    (((cotangentCochainComplexOfSheafMap φ).homologyπ (-1)).val.app U z) = s at hze'
  have hid : ∀ x, e.inv.val.app U (e.hom.val.app U x) = x := by
    intro x
    have h := congrArg (fun f => f.val.app U x) e.hom_inv_id
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using h
  have hid' : ∀ x, e'.inv.val.app U (e'.hom.val.app U x) = x := by
    intro x
    have h := congrArg (fun f => f.val.app U x) e'.hom_inv_id
    simpa only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply,
      SheafOfModules.id_val, PresheafOfModules.id_app, ModuleCat.id_apply] using h
  calc
    e'.inv.val.app U s =
        ((cotangentCochainComplexOfSheafMap φ).homologyπ (-1)).val.app U z := by
      simpa only [hze'] using hid' (((cotangentCochainComplexOfSheafMap φ).homologyπ (-1)).val.app U z)
    _ = e.inv.val.app U s := by
      simpa only [hze] using (hid (((cotangentCochainComplexOfSheafMap φ).homologyπ (-1)).val.app U z)).symm

/-- For a locally surjective map of ring sheaves, the degree `-1` homology of
the polynomial-resolution cotangent complex is the conormal sheaf `I/I²`. The
identification sends the class of the cycle
`X(C(a)) - X(C(0))` for `a` in the kernel to the conormal class of `a`. -/
theorem cotangentConormalHomology_exists
    (_surj : Sheaf.IsLocallySurjective φ) :
    ∃ e : (cotangentCochainComplexOfSheafMap φ).homology (-1) ≅
        Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} τ A B φ,
      ∀ (V : C) (a : A.obj.obj (op V)) (ha : φ.hom.app (op V) a = 0),
        ∃ z : ((cotangentCochainComplexOfSheafMap φ).cycles (-1)).val.obj (op V),
          ((cotangentCochainComplexOfSheafMap φ).iCycles (-1)).val.app (op V) z =
            cotangentConormalCycleValue φ V a ∧
          (((cotangentCochainComplexOfSheafMap φ).homologyπ (-1) ≫
            e.hom).val.app (op V)) z =
            conormalClass.{w, w, w, w} τ A A B (𝟙 A) φ (op V)
              ⟨a, RingHom.mem_ker.mpr ha⟩ := by
  have : Presheaf.IsLocallySurjective τ φ.hom := _surj
  have : τ.WEqualsLocallyBijective CommRingCat.{w} :=
    wEqualsLocallyBijective_commRingCat.{w, w, w} τ
  obtain ⟨q, e, c, hb, hf, he, hc⟩ := cotangentShortComparison_exists φ
  let K := cotangentCochainComplexOfSheafMap φ
  let L : CochainComplex (SheafOfModules.{w} (ringCatSheaf B)) ℤ := cotangentComplex τ φ
  let c : K.sc (-1) ≅ L.sc (-1) := c
  let N : SheafOfModules.{w} (ringCatSheaf B) :=
    Stacks.Sites.Conormal.conormalSheaf.{w, w, w, w} τ A B φ
  let u : L.homology (-1) ≅ N := cotangentComplexHomologyNegOneIsoConormal τ φ
  let v : K.homology (-1) ≅ L.homology (-1) := ShortComplex.homologyMapIso c
  let r : K.cycles (-1) ⟶ L.cycles (-1) := ShortComplex.cyclesMap c.hom
  have hπ : K.homologyπ (-1) ≫ v.hom = r ≫ L.homologyπ (-1) :=
    ShortComplex.homologyπ_naturality c.hom
  have hi : r ≫ L.iCycles (-1) = K.iCycles (-1) ≫ c.hom.τ₂ :=
    ShortComplex.cyclesMap_i c.hom
  refine ⟨v ≪≫ u, ?_⟩
  intro V a ha
  let U := op V
  let b : kernelIdeal φ.hom U := ⟨a, RingHom.mem_ker.mpr ha⟩
  obtain ⟨z, hz⟩ := cotangentConormalCycle_exists φ V a ha
  refine ⟨z, hz.trans (cotangentConormalCycleValue_eq φ V a).symm, ?_⟩
  let X (t : A.obj.obj U) :
      ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋1⦌)).left.right.obj U :=
    MvPolynomial.X (MvPolynomial.C t)
  let x (t : A.obj.obj U) := (q 1).app U (X t)
  have hface (i : Fin 2) (t : A.obj.obj U) : faceSections τ φ i U (x t) =
      (q 0).app U (((presheafCotangentAugmentedStages φ.hom).map
        (SimplexCategory.δ i).op).left.right.app U (X t)) :=
    congrArg (fun k => k.app U (X t)) (hf i).symm
  have h₀ (t : A.obj.obj U) : faceSections τ φ 0 U (x t) =
      (resolutionBase τ φ (op ⦋0⦌)).hom.app U t := by
    refine (hface 0 t).trans ?_
    exact (congrArg (fun p => (q 0).app U p)
      (presheafCotangentAugmentedStages_δ_zero_X φ.hom U (MvPolynomial.C t))).trans
        (congrArg (fun k => k.app U t) hb)
  have h₁ (t : A.obj.obj U) : faceSections τ φ 1 U (x t) =
      (q 0).app U (MvPolynomial.X (φ.hom.app U t)) := by
    refine (hface 1 t).trans ?_
    have ht : ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom.right.app U
        (MvPolynomial.C t) = φ.hom.app U t :=
      congrArg (fun k : A.obj ⟶ B.obj => k.app U t)
        (Under.w ((presheafCotangentAugmentedStages φ.hom).obj (op ⦋0⦌)).hom)
    exact congrArg (fun p => (q 0).app U p)
      ((presheafCotangentAugmentedStages_δ_one_X φ.hom U (MvPolynomial.C t)).trans
        (congrArg MvPolynomial.X ht))
  let z' := r.val.app U z
  let Y : SheafOfModules.{w} (ringCatSheaf B) :=
    (cotangentSimplicialModule τ φ).object.obj (op ⦋1⦌)
  let d : L.X (-1) ≅ Y := cotangentComplex_degreeIso τ φ 1
  have hz' : (L.iCycles (-1) ≫ d.hom).val.app U z' =
      (show Y.val.obj U from
        ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d (x a)) -
      (show Y.val.obj U from
        ((cotangentSimplicialModule τ φ).universalDerivation (op ⦋1⦌)).d (x 0)) := by
    have ht : r ≫ L.iCycles (-1) ≫ d.hom =
        K.iCycles (-1) ≫ c.hom.τ₂ ≫ d.hom := by rw [← Category.assoc, hi, Category.assoc]
    refine (congrArg (fun k => k.val.app U z) ht).trans ?_
    refine (congrArg (fun y => (c.hom.τ₂ ≫ d.hom).val.app U y) hz).trans ?_
    let w := cotangentSheafGenerator φ 1 V (X a) - cotangentSheafGenerator φ 1 V (X 0)
    refine (congrArg (fun k => k.val.app U w) hc).trans ?_
    let e' : (cotangentSimplicialModuleOfSheafMap φ).obj (op ⦋1⦌) ≅ Y := e
    refine (map_sub (e'.hom.val.app U).hom
      (cotangentSheafGenerator φ 1 V (X a)) (cotangentSheafGenerator φ 1 V (X 0))).trans ?_
    exact congrArg₂ (fun x y : Y.val.obj U => x - y) (he V (X a)) (he V (X 0))
  have hclass := conormalClass_of_faces φ U b (x a) (x 0)
    (by rw [h₀, h₀, map_zero, sub_zero])
    (by rw [h₁, h₁, ha, map_zero]) z' hz'
  have hv : K.homologyπ (-1) ≫ (v ≪≫ u).hom =
      r ≫ (L.homologyπ (-1) ≫ u.hom) := by
    rw [Iso.trans_hom, ← Category.assoc, hπ]
    simp only [Category.assoc]
  exact (congrArg (fun k => k.val.app U z) hv).trans hclass

end HodgeAtoms.Stack
