module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Constructor for the sealed comparison property of a presentation of the tautological
curve: the six clauses in the order of `stableMapMarkedCotangentComparison`. -/
theorem stableMapMarkedCotangentComparison_intro
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (U : StackInGroupoids.{0}) (hU : IsDeligneMumford U)
    (π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X)
    (σ : Fin n → StackInGroupoids.Hom (stableMapDMRealization Y n β).X U)
    (iM : let S : Scheme.{0} := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
      let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
        (Over.forget S).op.toPseudofunctor
      M₀ ⟶ abs.comp Mabs)
    (jM : let S : Scheme.{0} := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
      let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
      let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
        (Over.forget S).op.toPseudofunctor
      M₀.comp lift ⟶ abs.comp (Mabs.comp lift))
    (iU : let S : Scheme.{0} := Spec (.of ℂ)
      let U₀ := tautologicalCurve Y n β
      let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
        (Over.forget S).op.toPseudofunctor
      U₀.1 ⟶ abs.comp (sliceExtension U₀.1))
    (eU : sliceExtension (tautologicalCurve Y n β).1 ⟶
      U.toSchPseudofunctor.comp catULift.{1})
    (hcomp : let S : Scheme.{0} := Spec (.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
      let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
      let M := (stableMapDMRealization Y n β).X
      let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
      let U₀ := tautologicalCurve Y n β
      let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
        (Over.forget S).op.toPseudofunctor
      let π' : U.toSchPseudofunctor ⟶ M.toSchPseudofunctor := π
      let σ' : Fin n → (M.toSchPseudofunctor ⟶ U.toSchPseudofunctor) := σ
      let hMabs : Mabs = M.toSchPseudofunctor := congrArg sliceExtension rfl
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
        TauCeti.SheafOfModules.IsInvertible (stackSectionCotangentModule hM hU π (σ i))) :
    stableMapMarkedCotangentComparison Y n β hM U hU π σ iM jM iU eU := by
  exact hcomp

/-- The marked section of a presentation composed with its projection is the identity. -/
theorem StableMapMarkedCotangentPresentation.section_comp_proj_iso
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    Nonempty (p.σ i ≫ p.π ≅ 𝟙 (stableMapDMRealization Y n β).X.toSchPseudofunctor) :=
  (p.hcomp.2.2.2.2.2 i).2.1

/-- The marked cotangent module of a presentation is invertible. -/
theorem StableMapMarkedCotangentPresentation.isInvertible_cotangent
    {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    {hM : IsDeligneMumford (stableMapDMRealization Y n β).X}
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    TauCeti.SheafOfModules.IsInvertible.{1, 1, 1} (stackSectionCotangentModule hM p.hU p.π (p.σ i)) :=
  (p.hcomp.2.2.2.2.2 i).2.2

end HodgeAtoms.Stack
