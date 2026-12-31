module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.center_laurent_operators_presented
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data_public.masterCenterNormalData
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_coefficient_extension.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property.isomorphism_invariance.transport_data.ample_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.auxiliary_descent.descended_novikov_coefficients.target.api
import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hyperplane_class.hyperplane_cycle_class.cochain_model_comparison.api.rational_naturality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.hodge_fixed_decomposition.hodge_adapted_rational_basis_exists.unit_comparison

public section

noncomputable section

open AlgebraicGeometry AlgebraicTopology CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory TauCeti.AlgebraicGeometry
open scoped DirectSum TensorProduct Classical MonObj AlgebraicGeometry

namespace HodgeAtoms

open BlowupCoefficientRings
open Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

section

variable (X Z : SmoothProjectiveComplexVariety)
    (I : X.scheme.IdealSheafData)
    [IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.over.hom)]
    (eZ : Z.over ≅ Over.mk (I.subschemeι ≫ X.over.hom))
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (model : Σ T : Grp (Over S), ModObj T.X Pline)
    (g : degenerationGeometry X.over I model)
    (ω : AmpleRealDivisorClass (masterBlowupCentre X.over I).blowUp)
    (N : FiniteLocallyFreeSheaf.FixedRank Z.scheme r)
    (hN : Nonempty (N.1.obj ≅ SheafOfModules.dual
      (Scheme.Hom.conormal (eZ.hom.left ≫ I.subschemeι)).obj))
    (AZ : InvertibleSheaf Z.scheme) (hAZ : IsAmple Z.scheme AZ)
    (L : ℕ) (φZ : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
      Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)))
    (eC : Fin (L + 1) → ℕ) (hφZ : ∀ i, ∃ a, φZ i = DirectSum.of _ (eC i) a)
    (hunitZ : φZ 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint Z.over))))
    (db : {a : ℕ // 0 < a} → ℕ)
    (jZ : Fin (L + 1) → {a : ℕ // 0 < a}) (hjZ : Function.Injective jZ)
    (hdZ : ∀ i, db (jZ i) = eC i)

/-- The center Laurent operator presentation on `Z` gives the one on the standard center, for
the pullbacks of the ample class and of the rational basis along the isomorphism of centers. -/
theorem center_presentation_pullback
    (ℓX : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓX : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim model g).2.1.2.1,
      x ≠ 0 → 0 < ℓX x)
    (ℓXt : ((oneCycleGroup X.over.left ⧸
      (⨅ L : InvertibleSheaf X.over.left, (oneCyclePairing X.over.hom L).ker)) ×
        (Fin 3 → ℤ)) →+ ℝ)
    (hℓXt : ∀ x ∈ (equivariantCurveLattice ℂ X.over I r hr hcodim model g).2.1.2.2,
      x ≠ 0 → 0 < ℓXt x)
    (τA : TopologicalSpace (blowupCoefficientRings ℂ X.over I r hr hcodim
      model g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (z a : (blowupCoefficientRings ℂ X.over I r hr hcodim
      model g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (Q : (equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g).2.1.1 →
      (blowupCoefficientRings ℂ X.over I r hr hcodim
        model g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (b : {k : ℕ // 0 < k} →
      (blowupCoefficientRings ℂ X.over I r hr hcodim
        model g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1)
    (hpres : CenterLaurentOperatorsPresented X Z I eZ r hr hcodim model g ω N hN
      AZ hAZ L φZ eC hφZ hunitZ db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b) :
    let cn := masterCenterNormalData X I r hr hcodim
    ∃ (hAZ_cn : IsAmple cn.1.scheme
        ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ))
      (φZ_cn : Module.Basis (Fin (L + 1)) ℚ (DirectSum ℕ (fun n =>
        Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)))
      (hφZ_cn : ∀ i, ∃ a, φZ_cn i = DirectSum.of _ (eC i) a)
      (hunitZ_cn : φZ_cn 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
        (TopCat.of (ComplexPoint cn.1.over)))),
      (∀ i, φZ_cn i = DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n
        (TopCat.ofHom (Point.continuousMap (cn.2.1.hom ≫ eZ.inv)))) (φZ i)) ∧
      CenterLaurentOperatorsPresented X cn.1 I cn.2.1 r hr hcodim model g ω
        cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩
        ((InvertibleSheaf.pullback (cn.2.1.hom ≫ eZ.inv).left).obj AZ)
        hAZ_cn L φZ_cn eC hφZ_cn hunitZ_cn
        db jZ hjZ hdZ ℓX hℓX ℓXt hℓXt τA z a Q b := by
  dsimp only
  let cn := masterCenterNormalData X I r hr hcodim
  let isoZ : Z.over ≅ cn.1.over := eZ ≪≫ cn.2.1.symm
  let eS : cn.1.scheme ≅ Z.scheme :=
    { hom := isoZ.inv.left
      inv := isoZ.hom.left
      hom_inv_id := congrArg (fun f : cn.1.over ⟶ cn.1.over => f.left) isoZ.inv_hom_id
      inv_hom_id := congrArg (fun f : Z.over ⟶ Z.over => f.left) isoZ.hom_inv_id }
  let AZ_cn : InvertibleSheaf cn.1.scheme :=
    (InvertibleSheaf.pullback eS.hom).obj AZ
  have hAZ_cn : IsAmple cn.1.scheme AZ_cn :=
    isAmple_pullback_of_iso eS AZ hAZ
  let fTop : TopCat.of (ComplexPoint cn.1.over) ⟶ TopCat.of (ComplexPoint Z.over) :=
    TopCat.ofHom (Point.continuousMap isoZ.inv)
  let gTop : TopCat.of (ComplexPoint Z.over) ⟶ TopCat.of (ComplexPoint cn.1.over) :=
    TopCat.ofHom (Point.continuousMap isoZ.hom)
  have hcomp_Z : gTop ≫ fTop = 𝟙 (TopCat.of (ComplexPoint Z.over)) := by
    have hcont : (Point.continuousMap isoZ.inv).comp (Point.continuousMap isoZ.hom) =
        ContinuousMap.id (ComplexPoint Z.over) := by
      ext z
      show Over.Hom.left ((z ≫ isoZ.hom) ≫ isoZ.inv) = Over.Hom.left z
      rw [Category.assoc, isoZ.hom_inv_id, Category.comp_id]
    dsimp [gTop, fTop]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  have hcomp_cn : fTop ≫ gTop = 𝟙 (TopCat.of (ComplexPoint cn.1.over)) := by
    have hcont : (Point.continuousMap isoZ.hom).comp (Point.continuousMap isoZ.inv) =
        ContinuousMap.id (ComplexPoint cn.1.over) := by
      ext z
      show Over.Hom.left ((z ≫ isoZ.inv) ≫ isoZ.hom) = Over.Hom.left z
      rw [Category.assoc, isoZ.inv_hom_id, Category.comp_id]
    dsimp [fTop, gTop]
    rw [← TopCat.ofHom_comp, hcont, TopCat.ofHom_id]
  let HZ : Type := DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)
  let Hcn : Type := DirectSum ℕ (fun n =>
    Singular.Cohomology ℚ (TopCat.of (ComplexPoint cn.1.over)) n)
  let F : HZ →ₗ[ℚ] Hcn :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n fTop)
  let G : Hcn →ₗ[ℚ] HZ :=
    DirectSum.lmap (fun n => Singular.cohomologyMap ℚ n gTop)
  have hGF : G.comp F = LinearMap.id := by
    have hfamily : (fun n => (Singular.cohomologyMap ℚ n gTop).comp
        (Singular.cohomologyMap ℚ n fTop)) = fun _ => LinearMap.id := by
      funext n
      rw [← Singular.cohomologyMap_comp, hcomp_Z, Singular.cohomologyMap_id]
    have h := DirectSum.lmap_comp (f := fun n => Singular.cohomologyMap ℚ n fTop)
      (g := fun n => Singular.cohomologyMap ℚ n gTop)
    dsimp [G, F]
    rw [← h, hfamily, DirectSum.lmap_id]
  have hFG : F.comp G = LinearMap.id := by
    have hfamily : (fun n => (Singular.cohomologyMap ℚ n fTop).comp
        (Singular.cohomologyMap ℚ n gTop)) = fun _ => LinearMap.id := by
      funext n
      rw [← Singular.cohomologyMap_comp, hcomp_cn, Singular.cohomologyMap_id]
    have h := DirectSum.lmap_comp (f := fun n => Singular.cohomologyMap ℚ n gTop)
      (g := fun n => Singular.cohomologyMap ℚ n fTop)
    dsimp [F, G]
    rw [← h, hfamily, DirectSum.lmap_id]
  let eQ : HZ ≃ₗ[ℚ] Hcn :=
    { toFun := F
      invFun := G
      map_add' := F.map_add
      map_smul' := F.map_smul
      left_inv := fun x => by
        simpa using LinearMap.congr_fun hGF x
      right_inv := fun y => by
        simpa using LinearMap.congr_fun hFG y }
  let φZ_cn : Module.Basis (Fin (L + 1)) ℚ Hcn := φZ.map eQ
  have hφZ_cn : ∀ i, ∃ a, φZ_cn i = DirectSum.of _ (eC i) a := by
    intro i
    obtain ⟨a, ha⟩ := hφZ i
    refine ⟨Singular.cohomologyMap ℚ (eC i) fTop a, ?_⟩
    rw [Module.Basis.map_apply, ha]
    change F (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)
      (eC i) a) = _
    exact DirectSum.lmap_of (f := fun n => Singular.cohomologyMap ℚ n fTop) (eC i) a
  have hUnitQ : ∀ {A B : TopCat.{0}} (f : A ⟶ B),
      Singular.cohomologyMap ℚ 0 f (Singular.cohomologyUnitZero ℚ B) =
        Singular.cohomologyUnitZero ℚ A := by
    intro A B f
    have hnat := rationalCochainModelComparison_naturality 0 f
      (Singular.cohomologyUnitZero ℚ B)
    have hOne : ∀ (T : TopCat.{0}),
        (cochainModelComparison ℚ T 0).hom (Singular.cohomologyUnitZero ℚ T) =
          TopCat.singularCohomologyZeroOne (k := ℚ) T := by
      intro T
      have h := cochainModelComparison_symm_singularCohomologyZeroOne ℚ T
      have h2 := congrArg (cochainModelComparison ℚ T 0).toLinearEquiv h
      simpa using h2.symm
    rw [hOne B, TauCeti.singularCohomologyMap_singularCohomologyZeroOne f, ← hOne A] at hnat
    exact (cochainModelComparison ℚ A 0).toLinearEquiv.injective hnat
  have hunitZ_cn : φZ_cn 0 = DirectSum.of _ 0 (Singular.cohomologyUnitZero ℚ
      (TopCat.of (ComplexPoint cn.1.over))) := by
    rw [Module.Basis.map_apply, hunitZ]
    change F (DirectSum.of (fun n => Singular.Cohomology ℚ (TopCat.of (ComplexPoint Z.over)) n)
      0 (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over)))) = _
    rw [DirectSum.lmap_of (f := fun n => Singular.cohomologyMap ℚ n fTop) 0
      (Singular.cohomologyUnitZero ℚ (TopCat.of (ComplexPoint Z.over)))]
    congr 1
    exact hUnitQ fTop
  obtain ⟨πZ, laurZ, wtZ, hwtZ, hlaurZ, hweightZ, hπZ, hshiftZ, hspecZ, hcoordZ⟩ := hpres
  obtain ⟨π_cn, laur_cn, wt_cn, hwt_cn, hlaur_cn, hweight_cn, hπ_cn, hshift_cn, hspec_cn⟩ :=
    centerCoefficientExtensionHom_spec X cn.1 I cn.2.1 r hr hcodim model g ω
      cn.2.2.2.2.2.2.1 ⟨cn.2.2.2.2.2.2.2.1⟩ AZ_cn hAZ_cn L φZ_cn eC hφZ_cn hunitZ_cn db jZ hjZ hdZ
      ℓX hℓX ℓXt hℓXt
  let lat := equivariantCurveLattice (K := ℂ) ℂ X.over I r hr hcodim model g
  let QW := lat.2.1.1
  let degC := lat.1.2.2.2.comp QW.subtype
  let degA : ℤ := if Even (r : ℤ) then -2 else -1
  let hdegA : degA < 0 := by dsimp only [degA]; split_ifs <;> decide
  have hlaur_eq : laur_cn = laurZ := hlaur_cn.trans hlaurZ.symm
  have hwt_eq_cn : wt_cn =
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model g ω db).2.2.1 := by
    have h := blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight (K := ℂ) (R := ℂ)
      X.over I r hr hcodim model g ω db wt_cn hwt_cn hweight_cn
    cases h
    rfl
  have hwt_eq_Z : wtZ =
      (blowupTargetCompletion (K := ℂ) ℂ X.over I r hr hcodim model g ω db).2.2.1 := by
    have h := blowupTargetCompletion_eq_of_isBlowupAmpleCurveWeight (K := ℂ) (R := ℂ)
      X.over I r hr hcodim model g ω db wtZ hwtZ hweightZ
    cases h
    rfl
  have hwt_eq : wt_cn = wtZ := hwt_eq_cn.trans hwt_eq_Z.symm
  -- the two target completions agree, so the coordinate condition transports
  have hcoord_cn : LaurentConeBulkCoordinatesOn degA laur_cn QW degC wt_cn db
      (@coneBulkGradedCompletion ℂ inferInstance
        laur_cn.1 laur_cn.2.1 laur_cn.2.2.1 laur_cn.2.2.2.1
        laur_cn.2.2.2.2.2.1 laur_cn.2.2.2.2.2.2.1 laur_cn.2.2.2.2.2.2.2.2.1
        QW inferInstance degC wt_cn hwt_cn db)
      (blowupCoefficientRings ℂ X.over I r hr hcodim model g ω ℓX hℓX ℓXt hℓXt db).2.2.2.1
      τA z a Q b := by
    have h := hcoordZ
    subst hlaur_eq
    subst hwt_eq
    exact h
  refine ⟨hAZ_cn, φZ_cn, hφZ_cn, hunitZ_cn, fun i => φZ.map_apply eQ i, π_cn, laur_cn, wt_cn, hwt_cn,
    hlaur_cn, hweight_cn, hπ_cn, hshift_cn, hspec_cn, hcoord_cn⟩

end

end HodgeAtoms
