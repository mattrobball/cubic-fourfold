module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.projective_space_span
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_class_bridge
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.unit
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveCompact
public import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_classes.pure_structure_public.pureHodgeStructureDegree.api
public import Mathlib.LinearAlgebra.DirectSum.Finite

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped ContDiff Manifold

namespace HodgeAtoms

/-- The subspaces `A_Y` and `V_Y` of total complex singular cohomology, with the even-degree
pieces of `A_Y`, a basis consisting of homogeneous rational Hodge classes, its nonzero unit,
when `Y` is isomorphic over ℂ to projective space, the equalities `A_Y = ⊤` and
`V_Y = ⊥`, and the equality of `V_Y` with the sum of the Hodge components `H^{p,q}` with
`p = q + 2`. -/
@[blueprint "ROOT.nonempty.general_nonrational.hodge_classes"]
noncomputable def hodgeClassSpaces (Y : SmoothProjectiveComplexVariety) :
    let d := TopologicalSpace.dim Y.scheme
    letI : SmoothOfRelativeDimension d Y.structureMap :=
      inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
    let T := TopCat.of Y.analyticPoint
    let HQ : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℚ (ULift.{0} ℚ)) ℚ
        (ModuleCat.of ℚ (ULift.{0} ℚ)) n).obj (Opposite.op T)
    let HC : ℕ → Type := fun n =>
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ (ULift.{0} ℂ)) ℂ
        (ModuleCat.of ℂ (ULift.{0} ℂ)) n).obj (Opposite.op T)
    letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
    let j : ∀ n, HQ n →ₗ[ℚ] HC n := fun n => (complexCoefficients Y.analyticPoint n).1.1
    let pure : ∀ p : ℕ, HodgeStructure.Pure (HQ (2 * p)) (2 * p) := fun p =>
      (pureHodgeStructureDegree Y p)
    let Hdg : ∀ p : ℕ, Submodule ℚ (HQ (2 * p)) := fun p =>
      HodgeStructure.Pure.hodgeClasses p (pure p)
    let generators := {z : DirectSum ℕ HC | ∃ (p : ℕ) (x : Hdg p),
      z = DirectSum.lof ℂ ℕ HC (2 * p) (j (2 * p) x)}
    let gradedA := fun p : ℕ => Submodule.span ℂ (Set.range fun x : Hdg p => j (2 * p) x)
    let unit := (((HomologicalComplex.homologyFunctor (ModuleCat ℂ) (ComplexShape.up ℕ) 0).mapIso
      (singularCochainULiftIso ℂ T).1).inv.hom) (TopCat.singularCohomologyZeroOne (k := ℂ) T)
    letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
      IsManifold.restrictScalars ℝ
        (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
    let component : ∀ p q : ℕ, Submodule ℂ (HC (p + q)) :=
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint
    { spaces : Submodule ℂ (DirectSum ℕ HC) × Submodule ℂ (DirectSum ℕ HC) //
      spaces.1 = ⨆ p : ℕ, (gradedA p).map (DirectSum.lof ℂ ℕ HC (2 * p)) ∧
      (∃ (ι : Type) (b : Module.Basis ι ℂ spaces.1),
        ∀ i, (b i : DirectSum ℕ HC) ∈ generators) ∧
      (∃ x : Hdg 0, j 0 x = unit) ∧ spaces.1 ≠ ⊥ ∧
      (∀ n : ℕ, Nonempty (Y.over ≅ Over.mk
          (ProjectiveSpace.toBase (Fin (n + 1)) (Spec (CommRingCat.of ℂ)))) →
        spaces.1 = ⊤ ∧ spaces.2 = ⊥) ∧
      spaces.2 = ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
        (component p q).map (DirectSum.lof ℂ ℕ HC (p + q)) } := by
  intro d T HQ HC j pure Hdg generators gradedA unit component
  letI : ∀ n, Module ℚ (HC n) := fun n => Module.compHom (HC n) (algebraMap ℚ ℂ)
  letI : SmoothOfRelativeDimension d Y.structureMap :=
    inferInstanceAs (SmoothOfRelativeDimension (TopologicalSpace.dim Y.scheme) Y.structureMap)
  let diagonal : ∀ p : ℕ, Submodule ℂ (HC (2 * p)) := fun p =>
    (two_mul p).symm ▸ component p p
  let A : Submodule ℂ (DirectSum ℕ HC) := complexifiedRationalHodgeClassSpace Y.analyticPoint diagonal
  let V := ⨆ (p : ℕ) (q : ℕ) (_ : p = q + 2),
    (component p q).map (DirectSum.lof ℂ ℕ HC (p + q))
  have hHdg (p : ℕ) : Hdg p =
      ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) := by
    apply pureHodgeClass_eq_inverseImage
    exact (pureHodgeStructureDegree_piece Y p)
  have hSpan : A = Submodule.span ℂ generators := by
    unfold A complexifiedRationalHodgeClassSpace
    apply congrArg (Submodule.span ℂ)
    apply Set.ext
    intro z
    constructor
    · rintro ⟨p, x, hx, rfl⟩
      have hxHdg : x ∈ Hdg p := by
        rw [hHdg p]
        exact hx
      exact ⟨p, ⟨x, hxHdg⟩, rfl⟩
    · rintro ⟨p, x, rfl⟩
      have hx : (x : HQ (2 * p)) ∈ ((diagonal p).restrictScalars ℚ).comap (j (2 * p)) := by
        rw [← hHdg p]
        exact x.property
      exact ⟨p, x, hx, rfl⟩
  letI : IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ Y.analyticPoint :=
    IsManifold.restrictScalars ℝ
      (inferInstance : IsManifold 𝓘(ℂ, Fin d → ℂ) ∞ Y.analyticPoint)
  obtain ⟨hCoefficient, hType, hNonzero⟩ :=
    singularHodgeUnitULift (E := Fin d → ℂ) Y.analyticPoint
  have hUnit : ∃ x : Hdg 0, j 0 x = unit := by
    refine ⟨⟨_, ?_⟩, hCoefficient⟩
    rw [hHdg 0]
    change (complexCoefficients Y.analyticPoint 0).1.1 _ ∈
      hodgeComponentULift (E := Fin d → ℂ) Y.analyticPoint 0 0
    exact hCoefficient.symm ▸ hType
  refine ⟨(A, V), ?_, ?_, hUnit, ?_, ?_, rfl⟩
  · rw [hSpan]
    simp only [gradedA, Submodule.map_span, ← Submodule.span_iUnion]
    congr 1
    ext z
    constructor
    · rintro ⟨p, x, rfl⟩
      exact Set.mem_iUnion.mpr ⟨p, j (2 * p) x, ⟨x, rfl⟩, rfl⟩
    · intro hz
      obtain ⟨p, _, ⟨x, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hz
      exact ⟨p, x, rfl⟩
  · obtain ⟨s, hs, hsp, hli⟩ := exists_linearIndependent ℂ generators
    let e := LinearEquiv.ofEq _ A
      ((congrArg (Submodule.span ℂ) (Subtype.range_coe (s := s))).trans
        (hsp.trans hSpan.symm))
    refine ⟨s, (Module.Basis.span hli).map e, fun i => ?_⟩
    simpa [e] using hs i.property
  · obtain ⟨x, hx⟩ := hUnit
    have hGenerator : DirectSum.lof ℂ ℕ HC 0 unit ∈ generators :=
      ⟨0, x, congrArg (DirectSum.lof ℂ ℕ HC 0) hx.symm⟩
    intro hBot
    change A = ⊥ at hBot
    have hMem : DirectSum.lof ℂ ℕ HC 0 unit ∈ A := hSpan.symm ▸ Submodule.subset_span hGenerator
    rw [hBot, Submodule.mem_bot] at hMem
    apply hNonzero
    change (unit : HC 0) = 0
    apply DirectSum.of_injective (β := HC) 0
    change DirectSum.lof ℂ ℕ HC 0 unit = DirectSum.lof ℂ ℕ HC 0 0
    exact hMem.trans (DirectSum.lof ℂ ℕ HC 0).map_zero.symm
  · rintro n ⟨e⟩
    exact projectiveSpaceSchemeHodgeSpan Y n ⟨(Over.forget _).mapIso e⟩

end HodgeAtoms
