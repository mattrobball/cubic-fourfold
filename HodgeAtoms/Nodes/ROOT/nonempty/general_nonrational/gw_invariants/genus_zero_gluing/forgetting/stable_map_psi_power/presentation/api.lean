module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
  {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}

/-- The marked cotangent line is the restriction of scalars of the cotangent module along the
marked section. -/
theorem stableMapPsiPowerCotangentModule_def
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    stableMapPsiPowerCotangentModule Y n β hM p i =
      (SheafOfModules.restrictScalars.{1}
        (structureSheafComparison (stableMapDMRealization Y n β).X).inv).obj
        (stackSectionCotangentModule hM p.hU p.π (p.σ i)) := by
  rfl

namespace StableMapMarkedCotangentPresentation

variable (p : StableMapMarkedCotangentPresentation Y n β hM)

/-- The comparison map from the fixed-degree moduli pseudofunctor is a slice inclusion. -/
theorem isSliceInclusion_iM :
    letI := degreeStableMapProperty_isClosed Y n β
    IsSliceInclusion.{1, 0, 0, 1} (degreeStableMapProperty Y n β).fullsubcategory p.iM :=
  p.hcomp.1

/-- The comparison map from the tautological curve is a slice inclusion. -/
theorem isSliceInclusion_iU :
    IsSliceInclusion.{1, 0, 1, 1} (tautologicalCurve Y n β).1 p.iU :=
  p.hcomp.2.1

/-- The comparison map to the curve stack of a presentation is an equivalence on fibres. -/
theorem eU_isEquivalence (T : Scheme.{0}) : (p.eU.app ⟨op T⟩).toFunctor.IsEquivalence :=
  p.hcomp.2.2.2.1 T

/-- The lifted comparison map of the moduli stack is the universe lift of the slice inclusion. -/
theorem exists_jM_iso_liftStrongTrans :
    letI := degreeStableMapProperty_isClosed Y n β
    let S : Scheme.{0} := Spec (.of ℂ)
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    ∃ e : ∀ T, p.jM.app T ≅ (liftStrongTrans.{1} p.iM).app T,
      ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        (M₀.comp lift).map f ◁ (e b).hom ≫ ((liftStrongTrans.{1} p.iM).naturality f).hom =
          (p.jM.naturality f).hom ≫ (e a).hom ▷
            (abs.comp ((sliceExtension M₀).comp lift)).map f :=
  p.hcomp.2.2.1

/-- The projection of a presentation, read on the slice extension of the moduli
pseudofunctor, restricts to the projection of the tautological curve. -/
theorem exists_projection_iso :
    letI := degreeStableMapProperty_isClosed Y n β
    let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ π' : p.U.toSchPseudofunctor ⟶ sliceExtension M₀, HEq π' p.π ∧
      Nonempty ((p.iU ≫ abs.whiskerLeft p.eU) ≫ abs.whiskerLeft (liftStrongTrans.{1} π') ≅
        (tautologicalCurve Y n β).2 ≫ p.jM) :=
  ⟨_, cast_heq _ _, p.hcomp.2.2.2.2.1⟩

/-- A marked section of a presentation, read on the slice extension of the moduli
pseudofunctor, restricts to the marked section of the tautological curve. -/
theorem exists_section_iso (i : Fin n) :
    letI := degreeStableMapProperty_isClosed Y n β
    let abs := (Over.forget (Spec (.of ℂ))).op.toPseudofunctor
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    ∃ σ' : sliceExtension M₀ ⟶ p.U.toSchPseudofunctor, HEq σ' (p.σ i) ∧
      Nonempty (p.jM ≫ abs.whiskerLeft (liftStrongTrans.{1} σ') ≅
        universalSections Y n β i ≫ (p.iU ≫ abs.whiskerLeft p.eU)) :=
  ⟨_, cast_heq _ _, (p.hcomp.2.2.2.2.2 i).1⟩

end StableMapMarkedCotangentPresentation

end HodgeAtoms.Stack
