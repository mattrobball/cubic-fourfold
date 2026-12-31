module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns
import HodgeAtoms.Nodes.«def».iritani.finite_slice_comparison_columns.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.restricted_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.reconstruction_uniqueness.chamber_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.finite_slice.restricted_isometry.child1.finite_slice_master_coordinate_degree
public noncomputable section

open AlgebraicGeometry AlgebraicTopology.Singular CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj DirectSum BigOperators Classical AlgebraicGeometry ContDiff Manifold TensorProduct
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)
local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "unitClass" => fun (B : TopCat) =>
  (B.singularCochainComplex (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
    (B.constSingularCocycle ℂ (𝟙 _))

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections


local notation "Idx(" a "," b "," r ")" => (Σ q, a q) ⊕ (Σ q, Fin (r - 1) × b q)

/-- All three comparison columns have the prescribed weight on the full master cone. -/
theorem IritaniFiniteSliceComparisonColumns.weight
    (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp)
    (h : DegenerationHyperplaneClasses g)
    {ιX ιZ : ℕ → Type}
    (bX : ∀ q, Module.Basis (ιX q) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) q))
    (bZ : ∀ q, Module.Basis (ιZ q) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) q))
    (hUnitX : ∃ i, bX 0 i = unitClass (TopCat.of (ComplexPoint X.over)))
    (hUnitZ : ∃ i, bZ 0 i = unitClass (TopCat.of (ComplexPoint Z[X.over,I])))
    {N : ℕ} (frame : MasterEquivariantFrame X I g N)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ)))
    [Fintype (Idx(ιX,ιZ,r))] [LinearOrder (Idx(ιX,ιZ,r))]
    (A : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ))
    (B : Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 → (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint X.over) ℂ))
    (C : Fin (r - 1) → Idx(ιX,ιZ,r) → (equivariantCurveLattice ℂ X.over I r hr codimension _ g).2.1.1 →
      (Idx(ιX,ιZ,r) →₀ ℕ) → ℤ →
      Polynomial (OrdinaryCohomologyRing (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) ℂ))
    (hcols : IritaniFiniteSliceComparisonColumns X I r hr codimension g ampleW h bX bZ
      hUnitX hUnitZ frame P A B C) :
    let K := Idx(ιX,ιZ,r)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let p : K → ZMod 2 := Sum.elim (fun i => i.1) (fun i => i.1)
    let deg : K → ℕ := Sum.elim (fun i => i.1) (fun i => 2 * i.2.1.val + i.1 + 2)
    let wt (d : lat.2.1.1) (m : K →₀ ℕ) (k : ℤ) (z q : ℕ) :=
      lat.1.2.2.2 d.val + k * (if Even (r : ℤ) then -2 else -1) +
        m.sum (fun i a => (a : ℤ) * (2 - (deg i : ℤ))) + 2 * (z : ℤ) + q
    ∀ i d m k z q,
      (((A i d m k).coeff z) q ≠ 0 → TauCeti.OddSquarefree p m ∧ wt d m k z q = deg i) ∧
      (((B i d m k).coeff z) q ≠ 0 → TauCeti.OddSquarefree p m ∧ wt d m k z q = deg i) ∧
      ∀ j, ((C j i d m k).coeff z) q ≠ 0 →
        TauCeti.OddSquarefree p m ∧ wt d m k z q = (deg i : ℤ) - r := by
  intro K lat p deg wt i d m k z q
  obtain ⟨maps, word, -, -, hcol⟩ := (iritaniFiniteSliceComparisonColumns_iff X I r hr codimension
    g ampleW h bX bZ hUnitX hUnitZ frame P A B C).mp hcols
  letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) :=
    complexPoint_continuousSMul W[X.over,I]
  let F := ComplexPoint W[X.over,I]
  let H := BorelCohomologyRing F ℂ
  letI : Module (Polynomial ℂ) H :=
    Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
  let Λ := N₁[X.over] × (Fin 3 → ℤ)
  let Z := Z[X.over,I]
  letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  letI : ConnectedSpace X.over.left := inferInstance
  letI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint Z) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
  let c := actualSliceFamily X.over ⟨X.isIntegral, X.projective⟩ I r hr codimension
    g h bX bZ hUnitX hUnitZ
  let cX (i : Σ d, ιX d) : H := DirectSum.of _ i.1 (c.1 i.1 i.2)
  let cZ (i : Σ d, Fin (r - 1) × ιZ d) : H :=
    DirectSum.of _ (2 * i.2.1.val + i.1 + 2) (c.2.1 i.1 i.2.1 i.2.2)
  let b := frame.basis
  let degree := frame.degree
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N b degree
  let coordinates := finiteSliceMasterCoordinates X I r hr codimension g h bX bZ
    (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
    (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm) N b
  let s : ℤ := HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index.ramificationIndex (r : ℤ) (by exact_mod_cast hr)
  let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
    TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let v (i : K) := Sum.elim cX cZ i
  let bulk (a : Fin N ×ₗ ℕ) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
  let bw (a : K) : ℤ := 2 - (deg a : ℤ)
  have hc (a : K) (j : Fin N ×ₗ ℕ) (hj : coordinates a j ≠ 0) : bulk j = bw a := by
    have hdeg :=
      finiteSliceMasterCoordinateDegree X I r hr codimension g h bX bZ
        (hUnitX.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        (hUnitZ.imp fun _ hi => hi.trans (TopCat.singularCohomologyZeroOne_def _).symm)
        N b degree frame.homogeneous a j hj
    dsimp only [bulk, bw]
    rw [show deg a = degree j.1 + 2 * j.2 by cases a <;> exact hdeg.symm]
    omega
  have hsupp (a : ℕ) (ha : a ∈ (v i).support) : a = deg i := by
    have hn := DFinsupp.mem_support_iff.mp ha
    by_contra hne
    apply hn
    cases i with
    | inl j => exact DirectSum.of_eq_of_ne _ _ _ hne
    | inr j => exact DirectSum.of_eq_of_ne _ _ _ hne
  let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
  let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
  let cw (l : Λ × ℤ) := lat.1.2.2.2 l.1
  let lw (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
  let u (a : ℕ) := embed a (word a (v i a))
  obtain ⟨hA, hB, hC⟩ := hcol i d m k
  refine ⟨?_, ?_, ?_⟩
  · intro hn
    rw [hA] at hn
    by_cases hk : (s : ℤ) ∣ k
    · rw [if_pos hk] at hn
      let l : Λ := (d.val.1, ![d.val.2 0, d.val.2 1 - k / s, k / s])
      have hmem (a : ℕ) (ha : a ∈ (v i).support) :
          (maps.blowup a (u a)).val ∈ fourierTargetPositivePiece (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) Λ (Fin N ×ₗ ℕ) chamber cw bulk (deg i) := by
        rw [← hsupp a ha]
        exact (maps.blowup a (u a)).property
      obtain ⟨ho, hw⟩ := restrictedProjection_weight p coordinates bw hc (v i).support
        (fun a => (maps.blowup a (u a)).val) hmem (l, 0) m z q hn
      have he : cw (l, 0) = lw (d.val, k) := ramifiedChamber_weight X I r hr codimension g d k hk
      rw [he] at hw
      exact ⟨ho, hw⟩
    · rw [if_neg hk] at hn
      have hz (z q : ℕ) : ((0 : Polynomial (OrdinaryCohomologyRing (ComplexPoint
          (smoothCenterBlowupVariety X I r hr codimension).over) ℂ)).coeff z) q = 0 := by
        rw [Polynomial.coeff_zero]; rfl
      exact (hn (hz z q)).elim
  · intro hn
    rw [hB] at hn
    have hmem (a : ℕ) (ha : a ∈ (v i).support) :
        (maps.base a (u a)).val ∈ fourierTargetPositivePiece (ComplexPoint X.over) Λ (Fin N ×ₗ ℕ) laurent lw bulk (deg i) := by
      rw [← hsupp a ha]
      exact (maps.base a (u a)).property
    exact restrictedProjection_weight p coordinates bw hc (v i).support
      (fun a => (maps.base a (u a)).val) hmem (d.val, k) m z q hn
  · intro j hn
    rw [hC j] at hn
    have hmem (a : ℕ) (ha : a ∈ (v i).support) :
        (maps.center j a (u a)).val ∈ fourierTargetPositivePiece (ComplexPoint (masterCenterNormalData X I r hr codimension).1.over) Λ (Fin N ×ₗ ℕ) laurent lw bulk
          ((deg i : ℤ) - r) := by
      rw [← hsupp a ha]
      exact (maps.center j a (u a)).property
    exact restrictedProjection_weight p coordinates bw hc (v i).support
      (fun a => (maps.center j a (u a)).val) hmem (d.val, k) m z q hn

end HodgeAtoms
