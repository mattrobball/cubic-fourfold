module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_coevaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coevaluation_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.isFiniteLocallyFree_flat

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

set_option synthInstance.maxSize 512

/-- For the canonical trace pairing on a bundle and its dual, pulling coevaluation to a test stack and comparing each factor to a single yields the ordinary pulled coevaluation. The ordinary pairing has internal Hom evaluation. -/
theorem dmTraceKernel_test_single_coevaluation
    {Y D : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    (f : StackInGroupoids.Hom D Y)
    (Ω : DifferentialStackModules Y)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y]))
      ((ihom Ω).obj (𝟙_ (DifferentialStackModules Y)))) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let S := DerivedCategory.singleFunctor (DifferentialStackModules Y) 0
    let T := DerivedCategory.singleFunctor (DifferentialStackModules D) 0
    let g := inducedEtaleRingedToposMorphism f hY hD
    let F := modulePullback (Ret[Y]) (Ret[D]) g
    let L := dmStackDerivedPullback f hY hD
    let W := F.obj TY
    let N := F.obj Ω
    let m : L.obj (S.obj Ω) ⟶ T.obj N := ringedToposSinglePullbackComparison g 0 Ω
    let v : L.obj (S.obj TY) ⟶ T.obj W := ringedToposSinglePullbackComparison g 0 TY
    letI := modulePullbackMonoidal (Ret[Y]) (Ret[D]) g
    letI : L.Braided := pullback_symmetric_monoidal _ _ g
    letI := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    letI := L.mapExactPairing (S.obj TY) (S.obj Ω)
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y)) ∧
      ∀ hW : _root_.Flat.{1} (Ret[D]) W,
        η_ (L.obj (S.obj TY)) (L.obj (S.obj Ω)) ≫
          L.obj (S.obj TY) ◁ m ≫ v ▷ T.obj N ≫
          (flatSingleTensorComparison (Ret[D]) W hW 0).choose_spec.choose.hom.app N =
        (etaleDerivedTensorUnitIso D).hom ≫ T.map (Functor.LaxMonoidal.ε F ≫
          F.map (@ExactPairing.coevaluation _ _ _ TY Ω p) ≫ Functor.OplaxMonoidal.δ F TY Ω) := by
  intro TY S T g F L W N m v
  letI := modulePullbackMonoidal (Ret[Y]) (Ret[D]) g
  letI : L.Braided := pullback_symmetric_monoidal _ _ g
  letI := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
  letI := L.mapExactPairing (S.obj TY) (S.obj Ω)
  obtain ⟨p, hp, hc⟩ := traceKernel_single_coevaluation (X := Y) Ω hΩ hTY
  refine ⟨p, hp, fun hW => ?_⟩
  have : Limits.HasPullbacks (AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) :=
    etaleSite_hasPullbacks Y.toSchPseudofunctor
  have : ∀ V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor,
      HasSheafify ((etaleTopology Y.toSchPseudofunctor).over V) AddCommGrpCat.{1} :=
    fun _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have : ∀ (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (W : Over V),
      HasSheafify (((etaleTopology Y.toSchPseudofunctor).over V).over W) AddCommGrpCat.{1} :=
    fun _ _ => Stacks.AlgebraicGeometry.SheafOfModules.hasSheafify_of_locallyBijective
  have ht := isFiniteLocallyFree_flat.{1} (Ret[Y]) TY hTY
  have h := hc ht
  rw [etaleDerivedTensorUnitIso_eq] at h
  rw [etaleDerivedTensorUnitIso_eq, Functor.mapExactPairing_coevaluation,
    Category.assoc, Category.assoc, ← Category.assoc (L.obj (S.obj TY) ◁ m),
    ← tensorHom_def']
  exact dmTraceKernel_single_coevaluation_pullback (Ret[Y]) (Ret[D]) g (N := Ω) ht hW
    (η_ (S.obj TY) (S.obj Ω)) (@ExactPairing.coevaluation _ _ _ TY Ω p) h

end HodgeAtoms.Stack
