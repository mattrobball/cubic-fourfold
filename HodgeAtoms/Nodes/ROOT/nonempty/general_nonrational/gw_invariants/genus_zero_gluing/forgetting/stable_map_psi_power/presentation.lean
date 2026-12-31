module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.descendant_fundamental_equivariance.descendant_correlator_hodge_invariance.stable_map_marked_cotangent_lines
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_restrict_scalars_of_is_iso

public noncomputable section

open CategoryTheory Opposite Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- The comparison property of a presentation of the tautological curve over the
fixed-degree stable-map stack: the same conjunction as in the conclusion of
`stableMapMarkedCotangentLines`, with its lets written out. Itemised as a
predicate so that a presentation can carry it as data. -/
def stableMapMarkedCotangentComparison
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
      U.toSchPseudofunctor.comp catULift.{1}) : Prop :=
  let S : Scheme.{0} := Spec (.of ℂ)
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
    TauCeti.SheafOfModules.IsInvertible (stackSectionCotangentModule hM hU π (σ i))

/-- A presentation of the tautological curve over the fixed-degree stable-map
stack `M_{0,n}(Y, β)`: a Deligne-Mumford stack `U` in universe 0, a projection
`π : U → M`, marked sections `σ_i : M → U`, the slice-comparison maps, and the
comparison property `stableMapMarkedCotangentComparison` tying `π` and the
`σ_i` to the canonical slice tautological curve and its markings. -/
structure StableMapMarkedCotangentPresentation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) where
  U : StackInGroupoids.{0}
  hU : IsDeligneMumford U
  π : StackInGroupoids.Hom U (stableMapDMRealization Y n β).X
  σ : Fin n → StackInGroupoids.Hom (stableMapDMRealization Y n β).X U
  iM : let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    M₀ ⟶ abs.comp Mabs
  jM : let S : Scheme.{0} := Spec (.of ℂ)
    letI := degreeStableMapProperty_isClosed Y n β
    let M₀ := (degreeStableMapProperty Y n β).fullsubcategory
    let Mabs : SchPseudofunctor.{0} := sliceExtension M₀
    let lift : Cat.{0, 1} ⥤ᵖ Cat.{1, 1} := catULift.{1}
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    M₀.comp lift ⟶ abs.comp (Mabs.comp lift)
  iU : let S : Scheme.{0} := Spec (.of ℂ)
    let U₀ := tautologicalCurve Y n β
    let abs : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ :=
      (Over.forget S).op.toPseudofunctor
    U₀.1 ⟶ abs.comp (sliceExtension U₀.1)
  eU : sliceExtension (tautologicalCurve Y n β).1 ⟶
    U.toSchPseudofunctor.comp catULift.{1}
  hcomp : stableMapMarkedCotangentComparison Y n β hM U hU π σ iM jM iU eU

/-- The chosen presentation of the tautological curve over `M_{0,n}(Y, β)`.
This is the one place where the existence theorem
`stableMapMarkedCotangentLines` is specialised by choice; every other file
uses this definition and its fields. -/
def chosenStableMapMarkedCotangentPresentation
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) :
    StableMapMarkedCotangentPresentation Y n β hM := by
  choose U hU π σ iM jM iU eU hcomparison using stableMapMarkedCotangentLines Y n β hM
  exact ⟨U, hU, π, σ, iM, jM, iU, eU, hcomparison⟩

/-- Specification of the chosen presentation: pulling the relative
differentials of its projection back along each marked section is invertible. -/
theorem stableMapMarkedCotangentPresentation_spec
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X) (i : Fin n) :
    TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (stackSectionCotangentModule hM (chosenStableMapMarkedCotangentPresentation Y n β hM).hU
        (chosenStableMapMarkedCotangentPresentation Y n β hM).π
        ((chosenStableMapMarkedCotangentPresentation Y n β hM).σ i)) :=
  (((chosenStableMapMarkedCotangentPresentation Y n β hM).hcomp).2.2.2.2.2 i).2.2

/-- The marked cotangent line of a presentation: the pullback of the relative
differentials of `π` along `σ_i`, restricted along the structure-sheaf
comparison to a module on the structure sheaf of `M`. -/
def stableMapPsiPowerCotangentModule
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    SheafOfModules (structureSheaf (stableMapDMRealization Y n β).X.toSchPseudofunctor) :=
  (SheafOfModules.restrictScalars.{1}
    (structureSheafComparison (stableMapDMRealization Y n β).X).inv).obj
    (stackSectionCotangentModule hM p.hU p.π (p.σ i))

/-- The marked cotangent line of any presentation is invertible: its
comparison property gives invertibility before restriction of scalars. -/
instance stableMapPsiPowerCotangentModule_isInvertible (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (hM : IsDeligneMumford (stableMapDMRealization Y n β).X)
    (p : StableMapMarkedCotangentPresentation Y n β hM) (i : Fin n) :
    TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (stableMapPsiPowerCotangentModule Y n β hM p i) :=
  haveI : TauCeti.SheafOfModules.IsInvertible.{1, 1, 1}
      (stackSectionCotangentModule hM p.hU p.π (p.σ i)) :=
    (p.hcomp.2.2.2.2.2 i).2.2
  isInvertible_restrictScalars_of_isIso
    (structureSheafComparison (stableMapDMRealization Y n β).X).inv
    (stackSectionCotangentModule hM p.hU p.π (p.σ i))

end HodgeAtoms.Stack
