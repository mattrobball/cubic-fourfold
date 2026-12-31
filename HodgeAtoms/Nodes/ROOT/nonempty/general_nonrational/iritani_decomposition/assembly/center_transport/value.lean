module

public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.connection_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.parameter_laurent_support
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.homogeneity_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.degree_two_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.jacobian_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.xy_free_clause
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.reconstruction_link.is_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.assembly.center_iso_transport.quantum_poincare_basis_iso
public import HodgeAtoms.Nodes.def.iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
public import HodgeAtoms.Nodes.def.iritani.master_borel_support_restrictions.point_continuous_map_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.initial_clause.coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.curve_energy_and_cone_filtrations

public section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

set_option linter.unusedSectionVars false

namespace HodgeAtoms

open BlowupCoefficientRings CurveEnergyAndConeFiltrations
open Nodes.ROOT.nonempty.general_nonrational.quantum_d_module
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group

open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.fourier_initial_constants
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.bulk_coordinate_completion.bulk_coordinate_ideal_filtration

set_option quotPrecheck false

local notation "Base" => Spec (CommRingCat.of ℂ)
local notation "Ttor" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) Base)
local notation "DeformationCenter[" X "," I "]" => masterBlowupCentre X I
local notation "Zover[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "Bl[" X "," I "]" => Over.mk ((I).blowUpπ ≫ (X).hom)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "Hℂ[" Y "]" => ⨁ n : ℕ, Singular.Cohomology ℂ (TopCat.of (ComplexPoint (Y).over)) n


local notation "Center[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "HCat" => fun (U : TopCat) n =>
  U.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) n

section

attribute [local irreducible] blowupCoefficientRings actualZBulkSeriesRing
attribute [local irreducible] Scheme.IdealSheafData.blowUp
attribute [local irreducible] admissibleSubstitution quantumPoincareBasis
attribute [local irreducible] admissibleParameterPullback smoothCenterBlowupVariety
attribute [local irreducible] oneCycleGroup
attribute [local irreducible] equivariantCurveLattice laurentQuantumModules

variable (X Z : SmoothProjectiveComplexVariety)
  (I : X.scheme.IdealSheafData)
  [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
  (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
  (r : ℕ) (hr : 2 ≤ r)
  (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
    (m : ℕ∞) = Order.coheight z ∧
    ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
  (g : degenerationGeometry X.over I)
  (ω : AmpleRealDivisorClass DeformationCenter[X.over,I].blowUp)
  (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
  (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
    (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
  (ℓX : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.1, x ≠ 0 → 0 < ℓX x)
  (hiX : ℓX ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.1, 0 ≤ f c.val})
  (ℓXt : ((oneCycleGroup X.over.left ⧸
    (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
      (Fin 3 → ℤ)) →+ ℝ)
  (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g).2.1.2.2, x ≠ 0 → 0 < ℓXt x)
  (hiXt : ℓXt ∈ @interior _
    (TopologicalSpace.induced (fun f : _ →+ ℝ => (f : _ → ℝ)) inferInstance)
    {f | ∀ c : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.2.2, 0 ≤ f c.val})
  (db : {a : ℕ // 0 < a} → ℕ)

local notation "𝔸" => (blowupCoefficientRings (K := ℂ) ℂ X.over I r hr hcodim
  (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1

local notation "X̃" => smoothCenterBlowupVariety X I r hr hcodim

local notation "cn" => masterCenterNormalData X I r hr hcodim

set_option cleanup.letToHave false in
/-- The value clause passes from the standard center to the center `Z`, with the same reconstructed
solution. -/
theorem kirwanReconstruction_isValue_centerTransport
    (grading : ℤ × ZMod 2 → Submodule ℂ 𝔸) [GradedRing grading]
    [SupercommutativeAlgebra 𝔸 grading]
    (𝒜 : ZMod 2 → Submodule ℂ 𝔸) [GradedAlgebra 𝒜]
    (F : ℕ → Ideal 𝔸)
    (gKir : degenerationGeometry X.over I
      ⟨Ttor, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩)
    (hKir : DegenerationHyperplaneClasses gKir)
    (hg : g = masterDegenerationGeometryStandard gKir)
    (AX : InvertibleSheaf X.scheme) (hAX : IsAmple X.scheme AX)
    (AXt : InvertibleSheaf (X̃).scheme) (hAXt : IsAmple (X̃).scheme AXt)
    (LX : ℕ) (φX : Module.Basis (Fin (LX + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint X.over)) n)))
    (eX : Fin (LX + 1) → ℕ) (hφX : ∀ i, ∃ a, φX i = DirectSum.of _ (eX i) a)
    (hunitX : φX 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint X.over))))
    (jX : Fin (LX + 1) → {a : ℕ // 0 < a}) (hjX : StrictMono jX)
    (hdegreeX : ∀ i, db (jX i) = eX i)
    (LXt : ℕ) (φXt : Module.Basis (Fin (LXt + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint (X̃).over)) n)))
    (eXt : Fin (LXt + 1) → ℕ) (hφXt : ∀ i, ∃ a, φXt i = DirectSum.of _ (eXt i) a)
    (hunitXt : φXt 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint (X̃).over))))
    (jXt : Fin (LXt + 1) → {a : ℕ // 0 < a}) (hjXt : StrictMono jXt)
    (hdegreeXt : ∀ i, db (jXt i) = eXt i)
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (LZ : ℕ) (φZ : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (LZ + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (jZ : Fin (LZ + 1) → {a : ℕ // 0 < a}) (hjZ : StrictMono jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)
    (τA : TopologicalSpace 𝔸) (z a : 𝔸)
    (Q : (equivariantCurveLattice ℂ X.over I r hr hcodim
      (standardProjectiveLineScalingAction Base) g).2.1.1 → 𝔸)
    (b : {k : ℕ // 0 < k} → 𝔸)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω N hN AZ hAZ LZ φZ eC hφZ hunitZ
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ops : @LaurentConeBulkOperators 𝔸 _ _ τA _ _ db z a Q b)
    (hb : ∀ k, b k ∈ grading (2 - (db k : ℤ), (db k : ZMod 2)))
    (_hstruct : IsActualConeBulkStructure (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω db).2.2.2
      (((fun {A B : AlgCat ℂ} (i : A ≅ B) => (i.toAlgEquiv : A ≃ₐ[ℂ] B)) (eqToIso (blowupTargetCompletion_eq (K := ℂ) ℂ X.over I r hr hcodim
    (standardProjectiveLineScalingAction Base) g ω ℓX hℓX ℓXt hℓXt db)))) grading 𝒜 F)
    (hAZ' : IsAmple cn.1.scheme ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
    (φZ' : Module.Basis (Fin (LZ + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
    (hφZ' : ∀ i, ∃ a, φZ' i = DirectSum.of _ (eC i) a)
    (hunitZ' : φZ' 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))))
    (hφrel : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i))
    (hpres' : CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim
      (standardProjectiveLineScalingAction Base) g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ'
      db jZ hjZ.injective hdZ ℓX hℓX ℓXt hℓXt τA z a Q b)
    (ε : Hℂ[cn.1] ≃ₗ[ℂ] Hℂ[Z])
    (hε : ∀ y, ε.symm y = DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) y)
    (D : IritaniDecompositionData X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' jZ hjZ.injective hdZ hg _hstruct)
    (D' : IritaniDecompositionData X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db
      grading 𝒜 F gKir hKir AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX.injective hdegreeX
      LXt φXt eXt hφXt hunitXt jXt hjXt.injective hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ.injective hdZ hg _hstruct)
    (hτ : ∀ l, D'.1.1.1 l = D.1.1.1 l)
    (hς : ∀ j l, (D'.2.1 j).1.1 l = (D.2.1 j).1.1 l)
    (hΨ : ∀ x, D'.2.2.1 x = ((D.2.2.1 x).1, fun j => ε.rTensor 𝔸 ((D.2.2.1 x).2 j)))
    (h : (∃ R : KirwanReconstruction X I r hr hcodim gKir hKir ω,
        R.IsValue X cn.1 I cn.2.1 r hr hcodim g ω cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ) hAZ' LZ φZ' eC hφZ' hunitZ' jZ hjZ hdZ τA z a Q b hpres' ops hb _hstruct D)) :
    (∃ R : KirwanReconstruction X I r hr hcodim gKir hKir ω,
        R.IsValue X Z I eZ r hr hcodim g ω N hN ℓX hℓX hiX ℓXt hℓXt hiXt db grading 𝒜 F gKir hKir hg AX hAX AXt hAXt LX φX eX hφX hunitX jX hjX hdegreeX LXt φXt eXt hφXt hunitXt jXt hjXt hdegreeXt AZ hAZ LZ φZ eC hφZ hunitZ jZ hjZ hdZ τA z a Q b hpres ops hb _hstruct D') := by
  classical
  obtain ⟨R, hR⟩ := h
  obtain ⟨curveMem, t, E, hbv, hbvE, hD1, hD2, hDΨ⟩ := hR.exists_values
  -- The standard centre is isomorphic to `Z` over `Spec ℂ`; write `e` for the scheme isomorphism.
  let f : cn.1.over ≅ Z.over := cn.2.1.trans eZ.symm
  let e : cn.1.scheme ≅ Z.scheme := (Over.forget (Spec (CommRingCat.of ℂ))).mapIso f
  have he : e.hom ≫ Z.structureMap = cn.1.structureMap := f.hom.w
  have hTopEq : complexAnalytification.map (Over.homMk e.hom he : cn.1.over ⟶ Z.over) =
      TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)) := rfl
  have hφrel' : ∀ i, φZ' i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
        (complexAnalytification.map (Over.homMk e.hom he : cn.1.over ⟶ Z.over))) (φZ i) := by
    intro i
    rw [hφrel i, hTopEq]
    rfl
  have hQP := quantumPoincareBasis_iso_pullback cn.1 Z e he φZ φZ' hφrel'
  -- Pullback of a class in the ordinary cohomology ring acts degree by degree.
  have pullBackOf : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
      (f' : C(A, B)) (q : ℕ)
      (a : (TopCat.of B).singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q),
      ordinaryCohomologyPullback ℂ f' (DirectSum.of _ q a) =
        DirectSum.of _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f') q).hom a) := by
    intro A B _ _ f' q a
    have h : (ordinaryCohomologyPullback ℂ f').toLinearMap =
        DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
          (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f') n).hom) :=
      ordinaryCohomologyPullback_toLinearMap (K := ℂ) (f := TopCat.ofHom f')
    calc ordinaryCohomologyPullback ℂ f' (DirectSum.of _ q a)
        = (ordinaryCohomologyPullback ℂ f').toLinearMap (DirectSum.of _ q a) := rfl
      _ = DirectSum.lmap (fun n => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f') n).hom)
            (DirectSum.of _ q a) := by rw [h]
      _ = DirectSum.of _ q ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ)
            (k := ℂ) (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom f') q).hom a) := by
          rw [DirectSum.lmap_of]
  -- Cancellation for the two-sided inverse comparisons.
  have hcancel : ∀ (T : TopCat.{0}) (q : ℕ) (x : ↥(T.singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) q)),
      (cochainModelComparison ℂ T q).hom (complexBettiCompare T q x) = x := by
    intro T q x
    show (cochainModelComparison ℂ T q).hom
      ((cochainModelComparison ℂ T q).symm.toLinearEquiv x) = x
    rw [Iso.toLinearEquiv_apply, Iso.symm_hom]
    exact Iso.inv_hom_id_apply _ x
  -- The total comparison commutes with the degreewise inclusions.
  have symm_of : ∀ (T : TopCat.{0}) (r : ℕ)
      (x : ↥(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) r)),
      (complexBettiToTauCeti T).symm
        (DirectSum.of (fun n : ℕ => ↑(T.singularCohomology (ModuleCat.of ℂ ℂ) ℂ
          (ModuleCat.of ℂ ℂ) n)) r x) =
      DirectSum.of (fun n : ℕ => (Singular.Cohomology ℂ T n : Type)) r
        (complexBettiCompare T r x) := by
    intro T r x
    rw [LinearEquiv.symm_apply_eq]
    unfold complexBettiToTauCeti
    refine Eq.trans ?_ (DirectSum.lmap_of (fun r =>
      (complexBettiCompare T r).symm.toLinearMap) r _).symm
    simp
  -- The two pullbacks of the fundamental centre class agree along `ε.symm`.
  have hA : ∀ (y : OrdinaryCohomologyRing
        (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom))) ℂ),
      ε.symm ((complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom) y)) =
      (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom) y) := by
    intro y
    induction y using DirectSum.induction_on with
    | zero => simp [map_zero]
    | add x y hx hy => simp [map_add, hx, hy]
    | of q a =>
      have hpullZ := pullBackOf (Point.continuousMap eZ.hom) q a
      have hpullCn := pullBackOf (Point.continuousMap cn.2.1.hom) q a
      rw [hpullZ, hpullCn,
        symm_of (TopCat.of (ComplexPoint Z.over)) q,
        symm_of (TopCat.of (ComplexPoint cn.1.over)) q, hε, DirectSum.lmap_of]
      have hid : TopCat.ofHom (Point.continuousMap eZ.inv) ≫
          TopCat.ofHom (Point.continuousMap eZ.hom) =
            𝟙 (TopCat.of (ComplexPoint (Over.mk (I.subschemeι ≫ X.over.hom)))) := by
        rw [← TopCat.ofHom_comp, ← Point_continuousMap_comp eZ.inv eZ.hom, Iso.inv_hom_id,
          ← TopCat.ofHom_id]
        exact congrArg TopCat.ofHom (ContinuousMap.ext fun z => Category.comp_id z)
      have hcomp : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.inv)) q
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.hom)) q).hom a)
          = a := by
        have h3 := TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.inv))
          (TopCat.ofHom (Point.continuousMap eZ.hom)) q
        rw [hid, TopCat.singularCohomologyMap_id] at h3
        have h4 := congrArg (fun m => m a) h3
        rw [ModuleCat.id_apply, ModuleCat.comp_apply] at h4
        exact h4.symm
      have hg' : TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)) =
          TopCat.ofHom (Point.continuousMap cn.2.1.hom) ≫
            TopCat.ofHom (Point.continuousMap eZ.inv) := by
        rw [← TopCat.ofHom_comp]
        exact congrArg TopCat.ofHom (Point_continuousMap_comp cn.2.1.hom eZ.inv)
      have hS : TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv))) q
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.hom)) q).hom a)
          = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) q).hom a := by
        rw [hg', TopCat.singularCohomologyMap_comp, ModuleCat.comp_apply, hcomp]
      have hnat := complexCochainModelComparison_naturality q
        (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))
        (complexBettiCompare (TopCat.of (ComplexPoint Z.over)) q
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.hom)) q).hom a))
      rw [hcancel (TopCat.of (ComplexPoint Z.over)) q
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.hom)) q).hom a)] at hnat
      rw [hS] at hnat
      have inner : Singular.cohomologyMap ℂ q
          (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))
          (complexBettiCompare (TopCat.of (ComplexPoint Z.over)) q
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap eZ.hom)) q).hom a))
          = complexBettiCompare (TopCat.of (ComplexPoint cn.1.over)) q
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (Point.continuousMap cn.2.1.hom)) q).hom a) := by
        rw [← hnat]
        show _ = (cochainModelComparison ℂ (TopCat.of (ComplexPoint cn.1.over)) q).inv _
        rw [Iso.hom_inv_id_apply]
      rw [inner]
  -- The centre class for `Z` is `ε` of the one for the standard centre.
  have hεs : ∀ (s : Σ q, R.ιZ q), ε.symm
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of _ s.1 (R.bZ s.1 s.2))))
      = (complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of _ s.1 (R.bZ s.1 s.2))) := fun s => hA _
  have hε' : ∀ (s : Σ q, R.ιZ q), ε
      ((complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
          (DirectSum.of _ s.1 (R.bZ s.1 s.2))))
      = (complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
        (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
          (DirectSum.of _ s.1 (R.bZ s.1 s.2))) := fun s =>
    (congrArg ε (hεs s).symm).trans (ε.apply_symm_apply _)
  -- The coordinate functionals of the two Poincaré bases agree along `ε`.
  have hlin : ∀ y, DirectSum.lmap (fun n => Singular.cohomologyMap ℂ n
      (complexAnalytification.map (Over.homMk e.hom he : cn.1.over ⟶ Z.over))) y = ε.symm y := by
    intro y
    rw [hε y, hTopEq]
    rfl
  have hcoord : ∀ w : Hℂ[cn.1], (quantumPoincareBasis cn.1 φZ').1.repr w =
      (quantumPoincareBasis Z φZ).1.repr (ε w) := by
    intro w
    have h1 : (quantumPoincareBasis cn.1 φZ').1.repr.toLinearMap =
        (quantumPoincareBasis Z φZ).1.repr.toLinearMap.comp ε.toLinearMap := by
      apply Module.Basis.ext
      intro j
      show (quantumPoincareBasis cn.1 φZ').1.repr ((quantumPoincareBasis cn.1 φZ').1 j) =
        (quantumPoincareBasis Z φZ).1.repr (ε ((quantumPoincareBasis cn.1 φZ').1 j))
      have hjj : ε ((quantumPoincareBasis cn.1 φZ').1 j) = (quantumPoincareBasis Z φZ).1 j :=
        (congrArg ε (hQP j)).trans
          ((congrArg ε (hlin ((quantumPoincareBasis Z φZ).1 j))).trans
            (LinearEquiv.apply_symm_apply _ _))
      rw [Module.Basis.repr_self, hjj, Module.Basis.repr_self]
    exact congrArg (fun f => f w) h1
  -- The coordinates of the centre classes agree.
  have hcoeff : ∀ (s : Σ q, R.ιZ q) (i : Fin (LZ + 1)),
      (quantumPoincareBasis cn.1 φZ').1.repr
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint cn.1.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap cn.2.1.hom)
            (DirectSum.of _ s.1 (R.bZ s.1 s.2)))) i =
      (quantumPoincareBasis Z φZ).1.repr
        ((complexBettiToTauCeti (TopCat.of (ComplexPoint Z.over))).symm
          (ordinaryCohomologyPullback ℂ (Point.continuousMap eZ.hom)
            (DirectSum.of _ s.1 (R.bZ s.1 s.2)))) i := by
    intro s i
    rw [hcoord]
    exact congrArg (fun z => (quantumPoincareBasis Z φZ).1.repr z i) (hε' s)
  refine ⟨R, curveMem, t, E, ?_, ?_, ?_, ?_, ?_⟩
  · exact hbv
  · exact hbvE
  · intro i
    rw [hτ i]
    exact hD1 i
  · intro j i
    rw [hς j i, hD2 j i]
    apply Finset.sum_congr rfl
    intro s _
    exact congrArg (· • t (.inr ⟨s.1, j, s.2⟩)) (hcoeff s i)
  · intro a
    rw [hΨ, hDΨ]
    refine Prod.ext rfl (funext fun j => ?_)
    dsimp only
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [LinearEquiv.rTensor_tmul]
    exact congrArg (· ⊗ₜ[ℂ] E (.inr ⟨s.1, j, s.2⟩) a) (hε' s)

end

end HodgeAtoms
