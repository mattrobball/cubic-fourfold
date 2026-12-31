module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.splitTorus_derivedWeightDecomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands_public.SplitTorusWeightSummandsObjData

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v

set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 512
set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor




set_option quotPrecheck false in
local notation "Dsm" X:max => DerivedCategory (DifferentialStackModules X)

set_option quotPrecheck false in
local notation "Weights" r:max => TauCeti.SplitTorus.characterGroup (Fin r)




/-- Construct the object-level weight-summand decomposition data for `K ∈ D_qc(Y)` with
trivial-action descent data `desc`. -/
def mkSplitTorusWeightSummandsObjData {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    SplitTorusWeightSummandsObjData r Y hY K desc := by
  have hDecomp := private_decl% (splitTorus_derivedWeightDecomposition r Y hY)
  haveI : HasCoproducts.{u + 1}
      (DerivedCategory.{u + 1} (DifferentialStackModules
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)) :=
    dmSmallHasCoproducts (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  haveI : IsIdempotentComplete (DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)) :=
    dmSmallIsIdempotentComplete (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
  haveI (χ : Weights r) : HasEqualizer (𝟙 K) (derivedWeightProjector r Y hY K desc χ) :=
    (Idempotents.isIdempotentComplete_iff_hasEqualizer_of_id_and_idempotent _).mp inferInstance
      K (derivedWeightProjector r Y hY K desc χ) (hDecomp.1 K desc χ)
  let Kχ (χ : Weights r) : Dsm (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X :=
    equalizer (𝟙 K) (derivedWeightProjector r Y hY K desc χ)
  let incl (χ : Weights r) : Kχ χ ⟶ K :=
    equalizer.ι (𝟙 K) (derivedWeightProjector r Y hY K desc χ)
  let retract (χ : Weights r) : K ⟶ Kχ χ :=
    equalizer.lift (derivedWeightProjector r Y hY K desc χ)
      (by rw [hDecomp.1 K desc χ, Category.comp_id])
  have hInclRetract (χ : Weights r) : incl χ ≫ retract χ = 𝟙 (Kχ χ) := by
    apply equalizer.hom_ext
    simp only [incl, retract, Category.assoc, equalizer.lift_ι, Category.id_comp]
    rw [← equalizer.condition, Category.comp_id]
  have hRetractIncl (χ : Weights r) :
      retract χ ≫ incl χ = derivedWeightProjector r Y hY K desc χ :=
    equalizer.lift_ι _ _
  have hEndOrth : OrthogonalIdempotents
      (fun χ : Weights r => End.of (derivedWeightProjector r Y hY K desc χ)) :=
    { idem := fun χ => congrArg (End.of (X := K)) (hDecomp.1 K desc χ)
      ortho := fun χ χ' hne => congrArg (End.of (X := K)) (hDecomp.2.1 K desc χ' χ hne.symm) }
  have hSum := hDecomp.2.2.2.2.1 K desc Kχ incl retract hInclRetract hRetractIncl
  exact
    { projectors_orthogonal := hEndOrth
      summand := Kχ
      split := fun χ => { i := incl χ, r := retract χ, retract := hInclRetract χ }
      split_r_i := hRetractIncl
      summand_qcoh := hSum.1
      fixedSummand := Kχ 1
      fixedSummand_eq := rfl
      movingCoproduct := getColimitCocone (Discrete.functor
        fun χ : ULift.{u + 1} {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          Kχ χ.down.1)
      movingIncl := Limits.Sigma.desc
        (fun χ : ULift.{u + 1} {χ : TauCeti.SplitTorus.characterGroup (Fin r) // χ ≠ 1} =>
          incl χ.down.1)
      movingι_incl := fun χ => Limits.Sigma.ι_comp_desc _ χ
      movingSummand_qcoh := hSum.2.1
      directSum_isIso := hSum.2.2 }






end HodgeAtoms
