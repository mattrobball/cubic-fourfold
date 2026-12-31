module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_section_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute_cotangent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Child of `stableMapMarkedCotangentLines`: the absolute marked sections and cotangent
invertibility over a given base realization. -/
@[blueprint "marked_sections_absolute"]
theorem markedSectionsAbsolute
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
      ∃ (σ : Fin n → StackInGroupoids.Hom M U),
        let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
        let σ' : Fin n → (M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) := σ
        have hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
        let σAbs := fun i =>
          cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs.symm) (σ' i)
        let lifted := liftStrongTrans.{1} iM
        let jU := iU ≫ abs.whiskerLeft eU
        ∀ i : Fin n,
          Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σAbs i)) ≅
            universalSections Y n β i ≫ jU) ∧
          Nonempty (σ' i ≫ π' ≅ 𝟙 M.toSchPseudofunctor) ∧
      TauCeti.SheafOfModules.IsInvertible (stackSectionCotangentModule hM hU π (σ i)) := by
  intro S M₀ Mabs M lift U₀ abs U hU π iM jM iU eU hdata
  letI := degreeStableMapProperty_isClosed Y n β
  obtain ⟨σ, hσ⟩ :=
    markedSectionsAbsoluteSectionData (Spec (.of ℂ))
      ((degreeStableMapProperty Y n β).fullsubcategory)
      ((tautologicalCurve Y n β).1)
      ((tautologicalCurve Y n β).2)
      (Fin n) (universalSections Y n β) (fun i => ⟨eqToIso (universalSections_comp_proj Y n β i)⟩)
      (stableMapDMRealization Y n β).X U (congrArg sliceExtension rfl).symm
      π iM jM iU eU hdata
  refine ⟨σ, ?_⟩
  intro π' σ' hMabs σAbs _lifted jU i
  have _hLifted : _lifted = liftStrongTrans.{1} iM := rfl
  obtain ⟨hmark, hsection⟩ := hσ i
  refine ⟨hmark, hsection, ?_⟩
  exact markedSectionsAbsoluteCotangent Y n β hM U hU π iM jM iU eU hdata σ hσ i

end HodgeAtoms.Stack
