module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».projective_variety
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Manifold
public import Mathlib.Geometry.Manifold.Immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.scheme_geometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.action_holomorphic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.finite_slice_basis.borel_stage_complex_geometry.stage_inclusion
import HodgeAtoms.Nodes.«def».iritani.closed_immersion_complex_points_smooth_embedding

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry MonObj Manifold ContDiff
namespace HodgeAtoms
set_option quotPrecheck false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "W[" X "," I "]" => masterBlowup X I
local notation "E[" X "," I "]" => (C[X,I]).exceptionalDivisor
local notation "D̂[" X "," I "]" => Over.mk ((E[X,I]).subschemeι ≫ (C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)

local notation "affineSection" => fun (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) (i : Fin (s + 1)) (p : (Fin s → ℂ) × Y) =>
  let v : Fin (s + 1) → ℂ := i.insertNth 1 p.1
  (TauCeti.BalancedProduct.mk ℂˣ (E := {v : Fin (s + 1) → ℂ // v ≠ 0})
    ⟨v, by
      change v ≠ 0
      intro h
      have hz := congrFun h i
      simp [v] at hz⟩ p.2 : borelApproximation Y s)

/-- The normalized homogeneous coordinates give the complex atlases of the actual finite Borel
models of the exceptional divisor and the deformation blowup. -/
@[blueprint "degeneration_borel_stage_complex_geometry"]
theorem degenerationBorelStageComplexGeometry
    (X : Over S) (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    ∃ n : ℕ, ∃ hd : SmoothOfRelativeDimension n (D̂[X,I]).hom,
    ∃ hw : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom,
    letI := hd
    letI := hw
    ∀ s : ℕ,
      let D := borelApproximation (ComplexPoint D̂[X,I]) s
      let W := borelApproximation (ComplexPoint W[X,I]) s
      ∃ (_ : T2Space D) (_ : CompactSpace D) (_ : T2Space W) (_ : CompactSpace W)
        (cD : ChartedSpace (Fin (n + s) → ℂ) D) (cW : ChartedSpace (Fin (n + s + 1) → ℂ) W),
        letI := cD
        letI := cW
        let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
        let jB := borelApproximationMap (Point.continuousMap j) h.analyticInclusion_equivariant s
        IsManifold 𝓘(ℂ, Fin (n + s) → ℂ) ω D ∧
          IsManifold 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω W ∧
          Topology.IsClosedEmbedding jB ∧
          Manifold.IsImmersion 𝓘(ℂ, Fin (n + s) → ℂ) 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω jB ∧
          ∀ i : Fin (s + 1),
            IsLocalDiffeomorph (N := D) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
              𝓘(ℂ, Fin (n + s) → ℂ) ω (affineSection (ComplexPoint D̂[X,I]) s i) ∧
            IsLocalDiffeomorph (N := W) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
              𝓘(ℂ, Fin (n + s + 1) → ℂ) ω (affineSection (ComplexPoint W[X,I]) s i) := by
  dsimp only
  let := g.exceptionalAction
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul D̂[X,I]
  let := g.action
  let : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  let : MulAction ℂˣ (ComplexPoint W[X,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  let := complexPoint_continuousSMul W[X,I]
  obtain ⟨n, hd, hw, hpD, hpW⟩ :=
    degenerationExceptionalAndBlowupProjectiveSmooth X _hX I r _hr _hcodim
  let := hd
  let := hw
  let := hpD
  let := hpW
  have hD := finiteBorelAtlasOfHolomorphicAction (ComplexPoint D̂[X,I]) n
    (rankOneTorusComplexPointActionHolomorphic D̂[X,I] n)
  have hW := finiteBorelAtlasOfHolomorphicAction (ComplexPoint W[X,I]) (n + 1)
    (rankOneTorusComplexPointActionHolomorphic W[X,I] (n + 1))
  refine ⟨n, hd, hw, fun s => ?_⟩
  obtain ⟨hT2D, hCompactD, cD, hmD, hchartsD⟩ := hD s
  have hwstage := hW s
  rw [Nat.add_right_comm n 1 s] at hwstage
  obtain ⟨hT2W, hCompactW, cW, hmW, hchartsW⟩ := hwstage
  let := hT2D
  let := hCompactD
  let := hT2W
  let := hCompactW
  let := cD
  let := cW
  let := hmD
  let := hmW
  let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
  let : IsClosedImmersion j.left := by
    rw [masterBlowupExceptionalι_left]
    infer_instance
  have hj := closedImmersion_complexPoint_isSmoothEmbedding j (n + 1) n
  obtain ⟨hclosed, himm⟩ := finiteBorelMapClosedImmersionInAffineCharts
    (Point.continuousMap j) h.analyticInclusion_equivariant hj.isEmbedding.injective
    hj.isImmersion s hchartsD hchartsW
  exact ⟨hT2D, hCompactD, hT2W, hCompactW, cD, cW, hmD, hmW, hclosed, himm,
    fun i => ⟨hchartsD i, hchartsW i⟩⟩

/-- The sealed finite Borel stage geometry data of the exceptional divisor and the
deformation blowup: the chosen dimension, smoothness data and per-stage compact
Hausdorff complex manifold structures of `degenerationBorelStageComplexGeometry`,
packaged once here as bundled Sigma data so that other files project these components
instead of choosing from the existence theorem. -/
@[no_expose] def degenerationBorelStageGeometryData
    (X : Over S) (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    Σ' (n : ℕ), Σ' (_ : SmoothOfRelativeDimension n (D̂[X,I]).hom),
    Σ' (_ : SmoothOfRelativeDimension (n + 1) (W[X,I]).hom), ∀ s : ℕ,
      let D := borelApproximation (ComplexPoint D̂[X,I]) s
      let W := borelApproximation (ComplexPoint W[X,I]) s
      Σ' (_ : T2Space D), Σ' (_ : CompactSpace D), Σ' (_ : T2Space W),
      Σ' (_ : CompactSpace W) (cD : ChartedSpace (Fin (n + s) → ℂ) D),
      Σ' (cW : ChartedSpace (Fin (n + s + 1) → ℂ) W),
        letI := cD
        letI := cW
        let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
        let jB := borelApproximationMap (Point.continuousMap j) h.analyticInclusion_equivariant s
        IsManifold 𝓘(ℂ, Fin (n + s) → ℂ) ω D ∧
          IsManifold 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω W ∧
          Topology.IsClosedEmbedding jB ∧
          Manifold.IsImmersion 𝓘(ℂ, Fin (n + s) → ℂ) 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω jB ∧
          ∀ i : Fin (s + 1),
            IsLocalDiffeomorph (N := D) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
              𝓘(ℂ, Fin (n + s) → ℂ) ω (affineSection (ComplexPoint D̂[X,I]) s i) ∧
            IsLocalDiffeomorph (N := W) (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
              𝓘(ℂ, Fin (n + s + 1) → ℂ) ω (affineSection (ComplexPoint W[X,I]) s i) :=
  let hex := degenerationBorelStageComplexGeometry X _hX I r _hr _hcodim g h
  ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
    fun s => ⟨(hex.choose_spec.choose_spec.choose_spec s).choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
      (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩⟩

/-- The sealed geometry data are the witnesses used by the original construction. -/
theorem degenerationBorelStageGeometryData_eq_choose
    (X : Over S) (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h = (by
      let hex := degenerationBorelStageComplexGeometry X _hX I r _hr _hcodim g h
      exact ⟨hex.choose, hex.choose_spec.choose, hex.choose_spec.choose_spec.choose,
        fun s => ⟨(hex.choose_spec.choose_spec.choose_spec s).choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose,
          (hex.choose_spec.choose_spec.choose_spec s).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec⟩⟩) := by
  rfl

/-- The sealed stage charts of `degenerationBorelStageGeometryData` are compact
Hausdorff complex manifold structures in which the Borel approximation of the
exceptional inclusion is a closed immersion and the homogeneous-coordinate
trivializations are local biholomorphisms, as in
`degenerationBorelStageComplexGeometry`. -/
theorem degenerationBorelStageGeometryData_spec
    (X : Over S) (_hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (I : X.left.IdealSheafData)
    [ConnectedSpace I.subscheme] [IsIntegral I.subscheme]
    [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (_hr : 2 ≤ r)
    (_hcodim : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g) :
    letI := g.exceptionalAction
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint D̂[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint D̂[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul D̂[X,I]
    letI := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (T).X) (ComplexPoint W[X,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI := complexPoint_continuousSMul W[X,I]
    let n := (degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h).1
    letI := (degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h).2.1
    letI := (degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h).2.2.1
    ∀ s : ℕ,
      let data := (degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h).2.2.2 s
      letI := data.1
      letI := data.2.1
      letI := data.2.2.1
      letI := data.2.2.2.1
      letI := data.2.2.2.2.1
      letI := data.2.2.2.2.2.1
      let j : D̂[X,I] ⟶ W[X,I] := masterBlowupExceptionalι X I
      let jB := borelApproximationMap (Point.continuousMap j) h.analyticInclusion_equivariant s
      IsManifold 𝓘(ℂ, Fin (n + s) → ℂ) ω (borelApproximation (ComplexPoint D̂[X,I]) s) ∧
        IsManifold 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω (borelApproximation (ComplexPoint W[X,I]) s) ∧
        Topology.IsClosedEmbedding jB ∧
        Manifold.IsImmersion 𝓘(ℂ, Fin (n + s) → ℂ) 𝓘(ℂ, Fin (n + s + 1) → ℂ) ω jB ∧
        ∀ i : Fin (s + 1),
          IsLocalDiffeomorph (N := borelApproximation (ComplexPoint D̂[X,I]) s)
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin n → ℂ))
            𝓘(ℂ, Fin (n + s) → ℂ) ω (affineSection (ComplexPoint D̂[X,I]) s i) ∧
          IsLocalDiffeomorph (N := borelApproximation (ComplexPoint W[X,I]) s)
            (𝓘(ℂ, Fin s → ℂ).prod 𝓘(ℂ, Fin (n + 1) → ℂ))
            𝓘(ℂ, Fin (n + s + 1) → ℂ) ω (affineSection (ComplexPoint W[X,I]) s i) :=
  fun s => ((degenerationBorelStageGeometryData X _hX I r _hr _hcodim g h).2.2.2 s).2.2.2.2.2.2

end HodgeAtoms
