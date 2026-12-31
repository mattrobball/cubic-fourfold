module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.relative_class
public import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.normalized_sum
import HodgeAtoms.Nodes.«def».iritani_actual_extended_seidel_shift.child3.fixed_stable_limit
import all HodgeAtoms.Nodes.«def».iritani.master_equivariant_numerical_group_public.borelGeneratedCurveSubgroup
import TauCeti.Topology.Algebra.Projectivization

public noncomputable section
open AlgebraicGeometry CategoryTheory AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open scoped MonObj
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "U₀" => Over.mk (𝟙 S)

/-- Integral membership for stable maps follows by torus specialization in genus zero. -/
theorem seidelStableCurveBorelMem {k : ℤ} {Y : SmoothProjectiveComplexVariety}
    [MulAction ℂˣ (ComplexPoint Y.over)] [ContinuousSMul ℂˣ (ComplexPoint Y.over)]
    (E : SeidelVariety k Y)
    (φ : C(SeidelVector, (Units.nonZeroSubMul ℂ (Fin (2 + 1) → ℂ) : Type)))
    (hφ : ∀ (s : ℂˣ) (v : SeidelVector), (φ (s • v)).val = ((s ^ k : ℂˣ) : ℂ) • (φ v).val)
    {n : ℕ} {β : IntegralSingularHomology 2 (ComplexPoint E.variety.over)} :
    letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
    ∀ _ : Stack.GenusZeroStableMap E.variety.over n β U₀,
      homologyMap ℤ 2 (E.toBorel φ hφ) (IntegralKronecker.homologyComparison _ 2 β) ∈
        borelGeneratedCurveSubgroup Y.over := by
  letI : LocallyOfFiniteType (U₀).hom := inferInstanceAs (LocallyOfFiniteType (𝟙 S))
  intro F
  letI := E.action
  letI := E.pointsAction
  obtain ⟨G, hg⟩ := seidelFixedStableLimit E.variety
    (TargetPresheafAction.ofModObj (TauCeti.SplitTorus.groupScheme ℂ (ULift Bool))
      E.variety.over) n β F
  have h := seidelInvariantNormalizedSum E G hg
  clear hg G F
  induction h using AddSubmonoid.closure_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy
  | mem x hx =>
    obtain ⟨f,hf,rfl⟩ := hx
    rcases seidelProjectionFiniteOrVertical E f with hv | hfin
    · obtain ⟨b,hb,-⟩ := seidelVerticalRationalClass E φ hφ f hf hv
      exact hb ▸ b.property
    let a := fun x : ComplexPoint Pline => E.points.symm (Point.continuousMap f x)
    let D := Set.range a
    have ht : ∀ t : Bool → ℂˣ, ∀ z ∈ D, t • z ∈ D := by
      rintro t _ ⟨x,rfl⟩
      obtain ⟨y,hy⟩ := hf t x
      refine ⟨y,?_⟩
      unfold a
      rw [hy]
      change E.points.symm (E.points _) = _
      exact E.points.symm_apply_apply _
    have hc : IsConnected D := by
      letI : PathConnectedSpace (Projectivization ℂ (ComplexProjectiveSpace.CoordinateSpace 1)) :=
        Projectivization.instPathConnectedSpace (𝕜 := ℂ) (V := Fin 2 → ℂ)
      letI : ConnectedSpace (ComplexPoint Pline) :=
        (ComplexProjectiveSpace.surjective_projectivizationToComplexPoint (n := 1)).connectedSpace
          ComplexProjectiveSpace.continuous_projectivizationToComplexPoint
      exact isConnected_range (E.points.symm.continuous.comp (Point.continuousMap f).continuous)
    obtain ⟨w,hw,hsec⟩ := seidelConnectedFixedSection k _ D hc
      (seidelFiniteFibreLabels k _ D ht (by
        intro v
        apply ((hfin v).image a).subset
        rintro z ⟨⟨x,rfl⟩,hx⟩
        exact ⟨x,hx,rfl⟩))
    letI : MulAction ℂˣ PUnit.{1} := PUnit.mulAction
    have he := seidelFixedRationalBorelImage E φ hφ f w hw (fun x => hsec _ ⟨x,rfl⟩)
    apply AddSubgroup.subset_closure
    right
    exact ⟨w, hw, _, he.symm⟩

end HodgeAtoms
