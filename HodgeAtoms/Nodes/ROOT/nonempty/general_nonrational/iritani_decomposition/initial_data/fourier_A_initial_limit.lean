module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation
import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections.api
import HodgeAtoms.Nodes.«def».iritani.fourier_coefficient_reindex.api
import HodgeAtoms.Nodes.«def».iritani.localized_rational_givental_space_public.masterOrdinaryCoordinateSubgroup.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.cone_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.homogeneous_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.slice_restrictions
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import TauCeti.LinearAlgebra.Basis.Basic
import Other.AlgebraicGeometry.ComplexPoint.ProjectiveConnected
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.iritani_columns_of_completed_projections.kirwan_kernel
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.«def».iritani.master_equivariant_frame
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.completed_fourier_projections
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_homogeneous_input
public import HodgeAtoms.Nodes.«def».iritani.master_borel_kirwan_evaluation_public.masterKirwanMapTotal
public import HodgeAtoms.Nodes.«def».iritani.master_borel_restriction_public.masterBorelRestriction
public import HodgeAtoms.Nodes.«def».iritani.master_fourier_parameter_space
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.hyperplane_class_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.novikov_ring.actual_novikov_grading
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient
public import Mathlib.Algebra.CharP.Synonym
public import Mathlib.Data.DFinsupp.FiniteInfinite
public import Mathlib.Data.DFinsupp.Interval
public import Mathlib.Order.CompleteLattice.PiLex

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj BigOperators Classical
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring (AmpleRealDivisorClass)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module

namespace HodgeAtoms

set_option quotPrecheck false
set_option cleanup.letToHave false

local notation "Hℂ" => fun (B : TopCat) (q : ℕ) =>
  B.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Torus" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "N₁[" X "]" => oneCycleGroup (X).left ⧸
  (⨅ L : InvertibleSheaf (X).left, (oneCyclePairing (X).hom L).ker)

attribute [local irreducible] masterFourierSourceFiltration CompletedFourierProjections

/-- The initial limit of the normalized blowup Fourier map `A`: for every
maps satisfying `CompletedFourierProjections`, every choice of homogeneous
dressed words, and every normalized trivial-action polynomial identification
`eZ` on `Z`, a class `c` in the equivariant cohomology of `W` whose center
restriction, read as a polynomial in `λ` through `eZ`, has degree at most
`r - 1`, has blowup component, evaluated on its homogeneous dressed word at
the zero bulk monomial while retaining `𝔮` (the `k • q` lattice
coefficient), equal to the constant polynomial `masterKirwanMapTotal … c`
when `k = 0` and `0` otherwise. In particular, at the unit class, the
retained-`𝔮` blowup value is `1` when `k = 0` and `0` otherwise. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.fourier_A_initial_limit"]
theorem fourierAInitialLimit (X : SmoothProjectiveComplexVariety) (I : X.scheme.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (codimension : ∀ z : I.subscheme, ∃ m : ℕ, (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : degenerationGeometry X.over I
      ⟨Torus, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (h : DegenerationHyperplaneClasses g)
    {N : ℕ} (frame : MasterEquivariantFrame X I g N) (one : Fin N)
    (hOne : frame.basis one = 1)
    (P : MasterFourierParameterSpace X I r hr codimension g
      (fun (a : Fin N ×ₗ ℕ) => 2 - (frame.degree a.1 : ℤ) - 2 * (a.2 : ℤ))) :
    letI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
    letI : ModObj (Torus).X W[X.over,I] := g.action
    letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
      CategoryTheory.Hom.mulAction (𝟙_ (Over S))
    letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
      MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
    letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
    let F := ComplexPoint W[X.over,I]
    let H := BorelCohomologyRing F ℂ
    letI : Module (Polynomial ℂ) H :=
      Module.compHom H (Polynomial.aeval (R := ℂ) (borelLambda F ℂ)).toRingHom
    let J := Fin N ×ₗ ℕ
    let weight (degree : Fin N → ℕ) (a : J) : ℤ := 2 - (degree a.1 : ℤ) - 2 * (a.2 : ℤ)
    let D := effectiveNumericalCurveClasses (W[X.over,I]).hom
    let Λ := N₁[X.over] × (Fin 3 → ℤ)
    let lat := equivariantCurveLattice ℂ X.over I r hr codimension _ g
    let q := qExponent N₁[X.over]
    let Xt := smoothCenterBlowupVariety X I r hr codimension
    let cn := masterCenterNormalData X I r hr codimension
    let Z := Z[X.over,I]
    let HT := OrdinaryCohomologyRing (ComplexPoint Xt.over) ℂ
    let HZ := OrdinaryCohomologyRing (ComplexPoint Z) ℂ
    letI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
    letI : ConnectedSpace X.over.left := inferInstance
    letI : Smooth X.over.hom := X.smooth
    letI : MulAction ℂˣ (ComplexPoint Z) :=
      Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z))
    letI : ContinuousSMul ℂˣ (ComplexPoint Z) := trivialTorusAction_continuousSMul (ComplexPoint Z)
    let chamber (l : Λ × ℤ) := l.1 ∈ lat.2.1.2.2 ∧ l.2 = 0
    let laurent (l : Λ × ℤ) := l.1 ∈ lat.2.1.1
    let chamberDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1
    let laurentDegree (l : Λ × ℤ) := lat.1.2.2.2 l.1 + l.2 * (if Even (r : ℤ) then -2 else -1)
    ∀ (ampleW : AmpleRealDivisorClass C[X.over,I].blowUp),
    let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
    ∀ (maps : FourierProjectionMaps G
        (fourierTargetPositivePiece (ComplexPoint Xt.over) Λ J chamber chamberDegree (weight frame.degree))
        (fourierTargetPositivePiece (ComplexPoint X.over) Λ J laurent laurentDegree (weight frame.degree))
        (fourierTargetPositivePiece (ComplexPoint cn.1.over) Λ J laurent laurentDegree (weight frame.degree)) r),
      CompletedFourierProjections X I r hr codimension g ampleW h N frame.basis frame.degree P maps →
      ∀ (word : ∀ d : ℕ, ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d) → G.1 d),
        (∀ (d : ℕ) (v : ↥(borelCohomology (ModuleCat.of ℂ ℂ) F d)),
          ∃ R : (J →₀ ℕ) → localizedRationalGiventalSpace X.over I r hr codimension g ampleW,
            let p (δ : D) (m : J →₀ ℕ) :=
              if δ = 0 ∧ m = 0 then
                Finsupp.mapDomain (fun i => (i, (0 : ℕ))) (frame.basis.repr (DirectSum.of _ d v))
              else 0
            MasterFourierHomogeneousInput X I r hr codimension g ampleW N frame.basis frame.degree d p R ∧
              (word d v).val = masterShiftedFourierWord X I r hr codimension g ampleW 0 0 R) →
        ∀ (eZ : Polynomial HZ ≃+* BorelCohomologyRing (ComplexPoint Z) ℂ),
          eZ Polynomial.X = borelLambda (ComplexPoint Z) ℂ →
          (∀ a, eZ (Polynomial.C a) =
            ordinaryToBorelCohomology (ComplexPoint Z) (fun _ _ => rfl) a) →
          let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
            TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
          let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
            TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
          let A₀ (v : H) (k : ℤ) : Polynomial HT :=
            ∑ d ∈ v.support, (maps.blowup d (embed d (word d (v d)))).val (k • q, 0) 0
          (∀ (c : H),
            (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g c).2.1)).natDegree ≤ r - 1 →
            ∀ k, A₀ c k = if k = 0 then Polynomial.C (masterKirwanMapTotal X.over I g h c) else 0) ∧
          (∀ k, A₀ 1 k = if k = 0 then 1 else 0) := by
  dsimp only
  classical
  intro ampleW maps hMaps word hWord eZ heZX heZC
  haveI : IsProjective (W[X.over,I]).hom := (masterBlowupStableMapTarget X I).2.2
  letI : ModObj (Torus).X W[X.over,I] := g.action
  letI : MulAction (𝟙_ (Over S) ⟶ (Torus).X) (ComplexPoint W[X.over,I]) :=
    CategoryTheory.Hom.mulAction (𝟙_ (Over S))
  letI : MulAction ℂˣ (ComplexPoint W[X.over,I]) :=
    MulAction.compHom _ ClosedPointAction.pointsEquiv.symm.toMonoidHom
  letI : ContinuousSMul ℂˣ (ComplexPoint W[X.over,I]) := complexPoint_continuousSMul W[X.over,I]
  haveI : AlgebraicGeometry.IsIntegral X.over.left := X.isIntegral
  haveI : ConnectedSpace X.over.left := inferInstance
  haveI : Smooth X.over.hom := X.smooth
  letI : MulAction ℂˣ (ComplexPoint X.over) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint X.over))
  letI : ContinuousSMul ℂˣ (ComplexPoint X.over) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Bl[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Bl[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Bl[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : MulAction ℂˣ (ComplexPoint Z[X.over,I]) :=
    Action.instMulAction (Action.trivial (V := Type) ℂˣ (ComplexPoint Z[X.over,I]))
  letI : ContinuousSMul ℂˣ (ComplexPoint Z[X.over,I]) := trivialTorusAction_continuousSMul _
  letI : Module (Polynomial ℂ) (BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) :=
    Module.compHom _ (Polynomial.aeval (R := ℂ) (borelLambda (ComplexPoint W[X.over,I]) ℂ)).toRingHom
  let G := masterFourierSourceFiltration X I r hr codimension g ampleW N frame.basis frame.degree
  let tower (w : ℤ) : TauCeti.ModuleTower ℂ :=
    TauCeti.ModuleTower.quotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let embed (w : ℤ) : (G.1 w) →ₗ[ℂ] (tower w).lim :=
    TauCeti.ModuleTower.toLimQuotients (R := ℂ) (M := G.1 w) (G.2.1 w) (G.2.2 w)
  let q := qExponent N₁[X.over]
  let A₀ (v : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ) (k : ℤ) :=
    ∑ d ∈ v.support, (maps.blowup d (embed d (word d (v d)))).val (k • q, 0) 0
  change (∀ (c : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g c).2.1)).natDegree ≤ r - 1 →
      ∀ k, A₀ c k = if k = 0 then Polynomial.C (masterKirwanMapTotal X.over I g h c) else 0) ∧
    (∀ k, A₀ 1 k = if k = 0 then 1 else 0)
  let NX0 := N₁[X.over]
  let readA (w : ℤ) (x : G.1 w) := (maps.blowup w (embed w x)).val
  have readA_congr {w w' : ℤ} (hw : w = w') (x : G.1 w) (y : G.1 w')
      (hxy : x.val = y.val) (k : ℤ) :
      readA w x (k • q, 0) 0 = readA w' y (k • q, 0) 0 := by
    subst w'
    exact congrArg (fun u : G.1 w => readA w u (k • q, 0) 0) (Subtype.ext hxy)
  have hBases : ∃ (ιX ιZ : ℕ → Type)
      (bX : ∀ d, Module.Basis (ιX d) ℂ (Hℂ (TopCat.of (ComplexPoint X.over)) d))
      (bZ : ∀ d, Module.Basis (ιZ d) ℂ (Hℂ (TopCat.of (ComplexPoint Z[X.over,I])) d)),
      (∃ i, bX 0 i = (TopCat.of (ComplexPoint X.over)).singularCohomologyZeroOne (k := ℂ)) ∧
      (∃ i, bZ 0 i = (TopCat.of (ComplexPoint Z[X.over,I])).singularCohomologyZeroOne (k := ℂ)) := by
    have basisWithUnit (T : TopCat) (x : T) :
        ∃ (idx : ℕ → Type) (b : ∀ d, Module.Basis (idx d) ℂ (Hℂ T d)),
          ∃ i, b 0 i = T.singularCohomologyZeroOne (k := ℂ) := by
      have hu : (show Hℂ T 0 from T.singularCohomologyZeroOne (k := ℂ)) ≠ 0 := by
        intro hzero
        have he : (TauCeti.singularCohomologyZeroEval (k := ℂ) x)
            (show Hℂ T 0 from T.singularCohomologyZeroOne (k := ℂ)) = 1 :=
          TauCeti.singularCohomologyZeroEval_singularCohomologyZeroOne (k := ℂ) x
        rw [hzero, map_zero] at he
        exact zero_ne_one he
      obtain ⟨ι0, b0, i0, hi0⟩ := Module.Basis.exists_apply_eq_of_ne_zero (K := ℂ) (V := Hℂ T 0) hu
      let idx (d : ℕ) : Type :=
        if d = 0 then ι0 else ↥(Module.Basis.ofVectorSpaceIndex ℂ (Hℂ T d))
      let b : ∀ d, Module.Basis (idx d) ℂ (Hℂ T d) := by
        intro d
        by_cases hd : d = 0
        · subst d
          simpa [idx] using b0
        · simpa [idx, hd] using Module.Basis.ofVectorSpace ℂ (Hℂ T d)
      let i : idx 0 := by simpa [idx] using i0
      refine ⟨idx, b, i, ?_⟩
      simpa [b, i, idx] using hi0
    haveI : AlgebraicGeometry.IsIntegral (Z[X.over,I]).left := by
      change AlgebraicGeometry.IsIntegral I.subscheme
      infer_instance
    haveI : LocallyOfFiniteType (Z[X.over,I]).hom := by
      change LocallyOfFiniteType (I.subschemeι ≫ X.over.hom)
      infer_instance
    obtain ⟨ιX, bX, iX, hiX⟩ := basisWithUnit (TopCat.of (ComplexPoint X.over))
      (Classical.choice (inferInstance : Nonempty (ComplexPoint X.over)))
    obtain ⟨ιZ, bZ, iZ, hiZ⟩ := basisWithUnit (TopCat.of (ComplexPoint Z[X.over,I]))
      (Classical.choice (inferInstance : Nonempty (ComplexPoint Z[X.over,I])))
    exact ⟨ιX, ιZ, bX, bZ, ⟨iX, hiX⟩, ⟨iZ, hiZ⟩⟩
  obtain ⟨ιX, ιZ, bX, bZ, hUnitX, hUnitZ⟩ := hBases
  obtain ⟨eZ', heZX', heZC', hAmb, hExc⟩ :=
    iritaniColumns_slice_restrictions X I r hr codimension g h bX bZ hUnitX hUnitZ
  have heZeq : eZ' = eZ := by
    apply RingEquiv.toRingHom_injective
    apply Polynomial.ringHom_ext
    · intro a
      exact (heZC' a).trans (heZC a).symm
    · exact heZX'.trans heZX.symm
  subst eZ'
  have hCone := iritaniColumns_cone_properties X I r hr codimension g ampleW
  have hA0 : ∀ (c : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ),
      (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g c).2.1)).natDegree ≤ r - 1 →
      ∀ k, A₀ c k = if k = 0 then Polynomial.C (masterKirwanMapTotal X.over I g h c) else 0 := by
    intro v hvDeg k
    let HT := OrdinaryCohomologyRing (ComplexPoint (smoothCenterBlowupVariety X I r hr codimension).over) ℂ
    let κT : BorelCohomologyRing (ComplexPoint W[X.over,I]) ℂ →ₗ[ℂ] HT :=
      masterKirwanMapTotal X.over I g h
    let Cₜ : HT →+* Polynomial HT := Polynomial.C
    have hterm : ∀ d ∈ v.support,
        (maps.blowup d (embed d (word d (v d)))).val (k • q, 0) 0 =
          if k = 0 then Cₜ (κT (DirectSum.of _ d (v d))) else 0 := by
      intro d _
      have hdDeg := iritaniColumns_homogeneous_deg_reduction X I r g eZ heZX heZC v hvDeg d
      obtain ⟨R, hR, hw_eq⟩ := hWord d (v d)
      obtain ⟨_, _, bx, bt, cz, _, vt, _, hImg, _, _, hvt_supp, _, hsol_vt, _, hReindex⟩ :=
        completedFourierProjections_input_data X I r hr codimension g ampleW h N
          frame.basis frame.degree P maps hMaps d _ R hR
      have hrec0 := hReindex 0 0
      obtain ⟨hv0, hReindex_blowup, _, _⟩ := hrec0
      have h0w : (0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup NX0) = 0 := zero_nsmul _
      have h0z : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) = 0 := by simp
      have hx_eq : masterShiftedFourierWord X I r hr codimension g ampleW
            ((0 : ℕ) • (⟨(0, ![0, 1, 0]), rfl⟩ : masterOrdinaryCoordinateSubgroup NX0))
            (((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ)) R =
          (word d (v d)).val := by
        rw [h0w, h0z]; exact hw_eq.symm
      have hw0_eq : (d : ℤ) +
          (HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.equivariantCurveLattice
            ℂ X.over I r hr codimension _ g).1.2.2.2
            (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])) = (d : ℤ) := by simp
      have hinj : Function.Injective (fun l : NX0 × (Fin 3 → ℤ) => (l + (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])), (0 : ℤ))) := by
        intro l₁ l₂ heq
        simpa using congrArg Prod.fst heq
      have hval := fourierCoefficientReindex_apply_of_injective hReindex_blowup hinj (k • q) 0
      have h0 : k • q + (0 • (0, ![0, 0, 1]) + 0 • (0, ![0, 1, -1])) = k • q := by
        simp
      rw [h0] at hval
      have hread := readA_congr hw0_eq ⟨_, hv0⟩ (word d (v d)) hx_eq k
      -- Match only the local column abbreviations, keeping the tower opaque.
      with_reducible refine hread.symm.trans (hval.trans ?_)
      have hbt_vanish := iritaniColumns_homogeneous_bt_vanish X I r hr codimension g ampleW h
        bX bZ hUnitX hUnitZ frame one hOne P eZ heZX heZC hAmb hExc hCone.2.1 d (v d) hdDeg
        R bx bt cz hR hImg
      exact hCone.2.2.2 _ P.blowup.primary vt bt
        (κT
          (DirectSum.of (fun n => (borelCohomology (ModuleCat.of ℂ ℂ) (ComplexPoint W[X.over,I]) n : Type)) d (v d)))
        (fun l m hl => (P.blowup.support l m (Or.inl hl)).1) hvt_supp hsol_vt hbt_vanish k
    change (∑ d ∈ v.support, (maps.blowup d (embed d (word d (v d)))).val (k • q, 0) 0) = _
    refine (Finset.sum_congr rfl hterm).trans ?_
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      exact (map_sum Cₜ (fun d => κT (DirectSum.of _ d (v d))) v.support).symm.trans
        (congrArg Cₜ ((map_sum κT _ v.support).symm.trans (congrArg κT (DirectSum.sum_support_of v))))
    · simp only [hk0, ↓reduceIte]
      exact Finset.sum_const_zero
  refine ⟨hA0, ?_⟩
  intro k
  have h1deg : (eZ.symm ((masterBorelRestriction (R := ℂ) X.over I g 1).2.1)).natDegree ≤ r - 1 := by
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.1 = 1 :=
      congrArg (fun x => x.2.1) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
    rw [h1, map_one, Polynomial.natDegree_one]
    exact Nat.zero_le _
  have hκ1 : masterKirwanMapTotal X.over I g h 1 = 1 := by
    haveI : IsProjective X.over.hom := X.projective
    obtain ⟨hD, eXt, _, _, heval⟩ := masterBorelKirwanEvaluation X.over I r hr codimension g h
    rw [heval 1]
    have h1 : (masterBorelRestriction (R := ℂ) X.over I g 1).2.2 = 1 :=
      congrArg (fun x => x.2.2) (map_one (masterBorelRestriction (R := ℂ) X.over I g))
    rw [h1, map_one, map_one]
  have hA1 := hA0 1 h1deg k
  rw [hκ1, map_one] at hA1
  exact hA1

end HodgeAtoms
