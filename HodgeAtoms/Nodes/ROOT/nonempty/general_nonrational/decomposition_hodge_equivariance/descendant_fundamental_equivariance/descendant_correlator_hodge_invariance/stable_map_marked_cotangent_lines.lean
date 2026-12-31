module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_cotangent_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.marked_sections_absolute
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_inclusion
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.universal_sections_public.universalSections
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The slice tautological curve and its markings admit a Deligne–Mumford realization
over the fixed-degree stable-map stack. Pulling back the relative differentials along each
realized marking gives an invertible module on the small étale site of the moduli stack. -/
@[blueprint "stable_map_marked_cotangent_lines"]
theorem stableMapMarkedCotangentLines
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
    ∃ (U : StackInGroupoids.{0}) (hU : IsDeligneMumford U)
        (π : StackInGroupoids.Hom U M) (σ : Fin n → StackInGroupoids.Hom M U)
        (iM : M₀ ⟶ abs.comp Mabs)
        (jM : M₀.comp lift ⟶ abs.comp (Mabs.comp lift))
        (iU : U₀.1 ⟶ abs.comp (sliceExtension U₀.1))
        (eU : sliceExtension U₀.1 ⟶ U.toSchPseudofunctor.comp catULift.{1}),
      let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
      let σ' : Fin n → (M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) := σ
      have hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
      let πAbs := cast (congrArg (fun W => U.toSchPseudofunctor ⟶ W) hMabs.symm) π'
      let σAbs := fun i =>
        cast (congrArg (fun W => W ⟶ U.toSchPseudofunctor) hMabs.symm) (σ' i)
      let lifted := liftStrongTrans.{1} iM
      let jU := iU ≫ abs.whiskerLeft eU
      IsSliceInclusion.{1, 0, 0, 1} M₀ iM ∧ IsSliceInclusion.{1, 0, 1, 1} U₀.1 iU ∧
      (∃ eM : ∀ T, jM.app T ≅ lifted.app T,
        ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
          (M₀.comp lift).map f ◁ (eM b).hom ≫ (lifted.naturality f).hom =
            (jM.naturality f).hom ≫ (eM a).hom ▷ (abs.comp (Mabs.comp lift)).map f) ∧
      (∀ T : Scheme.{0}, (eU.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
      Nonempty (jU ≫ abs.whiskerLeft (liftStrongTrans.{1} πAbs) ≅ U₀.2 ≫ jM) ∧
      ∀ i : Fin n,
        Nonempty (jM ≫ abs.whiskerLeft (liftStrongTrans.{1} (σAbs i)) ≅
          universalSections Y n β i ≫ jU) ∧
        Nonempty (σ' i ≫ π' ≅ 𝟙 M.toSchPseudofunctor) ∧
        TauCeti.SheafOfModules.IsInvertible (stackSectionCotangentModule hM hU π (σ i)) := by
  obtain ⟨U, hU, π, iM, jM, iU, eU, hbase⟩ := markedCotangentRealization Y n β hM
  obtain ⟨σ, hσ⟩ := markedSectionsAbsolute Y n β hM U hU π iM jM iU eU hbase
  obtain ⟨hA, hB, hC, hD, hE⟩ := hbase
  refine ⟨U, hU, π, σ, iM, jM, iU, eU, hA, hB, hC, hD, hE,
    fun i => hσ i⟩

end HodgeAtoms.Stack
