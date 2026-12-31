module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.ringedSiteDerivedSingleDual_isIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso.api

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option synthInstance.maxSize 512 in
/-- The trace pairing coevaluation is induced by ordinary bundle coevaluation
under the flat single-term tensor comparison. -/
theorem traceKernel_single_coevaluation {X : StackInGroupoids.{0}}
    (Ω : DifferentialStackModules X)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[X])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[X]))
      ((ihom Ω).obj (𝟙_ (DifferentialStackModules X)))) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules X))
    let S := DerivedCategory.singleFunctor (DifferentialStackModules X) 0
    letI := (traceKernel_single_pairing (X := X) Ω hΩ hTY).choose
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules X)) ∧
      ∀ hf : _root_.Flat.{1} (Ret[X]) TY,
        η_ (S.obj TY) (S.obj Ω) ≫
          (flatSingleTensorComparison (Ret[X]) TY hf 0).choose_spec.choose.hom.app Ω =
        (etaleDerivedTensorUnitIso X).hom ≫ S.map (@ExactPairing.coevaluation _ _ _ TY Ω p) := by
  intro TY S
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :=
    etaleSite_hasPullbacks X.toSchPseudofunctor
  have : ∀ V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      HasSheafify ((etaleTopology X.toSchPseudofunctor).over V) AddCommGrpCat.{1} :=
    fun _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (W : Over V),
      HasSheafify (((etaleTopology X.toSchPseudofunctor).over V).over W) AddCommGrpCat.{1} :=
    fun _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have ho := isFiniteLocallyFree_flat.{1} (Ret[X]) Ω hΩ
  have ht := isFiniteLocallyFree_flat.{1} (Ret[X]) TY hTY
  obtain ⟨p, hp, hc⟩ := (ringedSiteDerivedSingle_coevaluation (Ret[X]) Ω hΩ ho ht).2
  refine ⟨p, hp, fun hf => ?_⟩
  have h := hc (traceKernel_single_pairing (X := X) Ω hΩ hTY).choose
    (traceKernel_single_pairing (X := X) Ω hΩ hTY).choose_spec
  have H := (flatSingleTensorComparison (Ret[X]) TY hf 0).choose_spec.choose_spec Ω _
    (ringedSiteSingleIsFlatKFlat (Ret[X]) Ω 0 ho) (𝟙 _)
  let A := SheafOfModules.{1} (ringCatSheaf (Ret[X]))
  letI : MonoidalPreadditive A := TauCeti.SheafOfModules.monoidalPreadditive (Ret[X])
  letI : MonoidalCategory (CochainComplex A ℤ) :=
    HomologicalComplex.monoidalCategory A (ComplexShape.up ℤ)
  let K := CochainComplex.singleFunctor A 0
  have hid : K.obj TY ◁ 𝟙 (K.obj Ω) = 𝟙 (K.obj TY ⊗ K.obj Ω) :=
    MonoidalCategory.whiskerLeft_id _ _
  erw [hid, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    whiskerLeft_id, Category.id_comp, Category.id_comp] at H
  rw [H, etaleDerivedTensorUnitIso_eq]
  exact h

end HodgeAtoms.Stack
