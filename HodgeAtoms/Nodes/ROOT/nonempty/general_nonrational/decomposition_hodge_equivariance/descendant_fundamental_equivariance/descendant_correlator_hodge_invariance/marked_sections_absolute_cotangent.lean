module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.tautological_curve_point_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_family

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent invertibility conclusion, assuming the absolute marked sections and their
section identities have been constructed. -/
@[blueprint "marked_sections_absolute_cotangent"]
theorem markedSectionsAbsoluteCotangent
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) :
    let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let M := (stableMapDMRealization Y n β).X
    let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∀ (U : StackInGroupoids.{0}) (hU : IsDeligneMumford U)
        (π : StackInGroupoids.Hom U M)
        (iM : M₀ ⟶ abs.comp Mabs)
        (jM : M₀.comp lift ⟶ abs.comp (Mabs.comp lift))
        (iU : U₀.1 ⟶ abs.comp (sliceExtension U₀.1))
        (eU : sliceExtension U₀.1 ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      (let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
       have hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
       let πAbs := cast (congrArg (fun W => U.toSchPseudofunctor ⟶ W) hMabs.symm) π'
       let lifted := liftStrongTrans.{1} iM
       let jU := iU ≫ abs.whiskerLeft eU
       IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧ IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
       (∃ eM : ∀ T, jM.app T ≅ lifted.app T,
         ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
           (M₀.comp lift).map f ◁ (eM b).hom ≫ (lifted.naturality f).hom =
             (jM.naturality f).hom ≫ (eM a).hom ▷ (abs.comp (Mabs.comp lift)).map f) ∧
       (∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
       Nonempty (jU ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) ≅ U₀.2 ≫ jM)) →
      ∀ (σ : Fin n → StackInGroupoids.Hom M U),
        let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
        let σ' : Fin n → (M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) := σ
        have hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
        let σAbs := fun i =>
          cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs.symm) (σ' i)
        let lifted := liftStrongTrans.{1} iM
        let jU := iU ≫ abs.whiskerLeft eU
        (∀ i : Fin n,
          Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σAbs i)) ≅
            universalSections Y n β i ≫ jU) ∧
          Nonempty (σ' i ≫ π' ≅ 𝟙 M.toSchPseudofunctor)) →
        ∀ i : Fin n,
          TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
            (stackSectionCotangentModule hM hU π (σ i)) := by
  intro S M₀ Mabs M lift U₀ abs U hU π iM jM iU eU hmain σ π₁ σ₁ hMabs σAbs _ _ hσ i
  have := degreeStableMapProperty_isClosed Y n β
  have hG : M.toSchPseudofunctor = sliceExtension M₀ := hMabs.symm
  obtain ⟨π', hπ', ⟨sq⟩⟩ : ∃ π' : U.toSchPseudofunctor ⟶ sliceExtension M₀,
      HEq π' (show U.toSchPseudofunctor ⟶ M.toSchPseudofunctor from π) ∧
      Nonempty ((iU ≫ abs.whiskerLeft eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} π') ≅
        U₀.2 ≫ jM) :=
    ⟨_, cast_heq _ _, hmain.2.2.2.2⟩
  obtain ⟨σ', hσ', ⟨sqσ⟩⟩ : ∃ σ' : sliceExtension M₀ ⟶ U.toSchPseudofunctor,
      HEq σ' (show M.toSchPseudofunctor ⟶ U.toSchPseudofunctor from σ i) ∧
      Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} σ') ≅
        universalSections Y n β i ≫ (iU ≫ abs.whiskerLeft eU)) :=
    ⟨_, cast_heq _ _, (hσ i).1⟩
  have hsec := (hσ i).2
  -- morphisms of the tautological curve are detected by their images in the moduli family
  have hthin : ∀ (d : Over S) (x y : U₀.1.obj ⟨op d⟩) (χ χ' : x ⟶ y),
      ((U₀.2.app ⟨op d⟩).toFunctor.map χ).down = ((U₀.2.app ⟨op d⟩).toFunctor.map χ').down →
        χ = χ' := by
    intro d x y χ χ' h
    obtain ⟨_, _, _, _, _, thin, _⟩ := exists_tautologicalCurve_pointMap.{1} Y n β d.left d.hom
      (ULiftHom.objDown.{1, 1} x.fst)
    exact thin d.left d.hom x y χ χ' h
  refine stackSectionCotangent_isInvertible_of_sliceFamily S M₀ U M hM hU π (σ i) hsec hG π' hπ'
    σ' hσ' iM hmain.1 jM U₀.1 U₀.2 (universalSections Y n β i) iU hmain.2.1 eU hmain.2.2.2.1
    hmain.2.2.1 sq sqσ hthin (fun T c ξ => ?_)
  obtain ⟨lam, lam_base, lam_res, lam_inj, lam_hom, _, lam_surj, lam_mark⟩ :=
    exists_tautologicalCurve_pointMap.{1} Y n β T c ξ
  refine ⟨_, ξ.obj.of.obj.curve.toBase, inferInstance, lam, lam_base, ?_, lam_inj, lam_hom,
    lam_surj, ?_⟩
  · intro W a g ha x ψ V v ha'
    refine (congrArg (lam V (v ≫ a) (v ≫ g) ha' _) (Iso.ext ?_)).trans
      (lam_res W a g ha x ψ V v ha')
    exact Category.id_comp _
  · intro W a g ha x ψ m
    rw [lam_mark W a g ha x ψ i m]
    rintro _ ⟨y, rfl⟩
    exact ξ.obj.of.obj.curve.range_marking_subset_smoothLocus i ⟨g y, rfl⟩

end HodgeAtoms.Stack
