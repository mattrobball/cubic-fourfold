module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import all HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.api
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.Concepts.EquivariantComplexGysinPushforward.disjoint
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api
import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.subdivision_of_morphism.local_subdivision_face_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.seidel_distinguished_insertions.complex_point_lift
import HodgeAtoms.Nodes.«def».iritani.borel_cohomology_stability
import HodgeAtoms.Nodes.Concepts.AnalyticProductCompatibility.api
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Open
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ProjectiveHausdorff
import Mathlib.Topology.Homeomorph.Lemmas

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

attribute [local instance high] Pi.mulAction SubMulAction.mulAction
attribute [local instance high] SMulMemClass.continuousSMul
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 2))

set_option backward.isDefEq.respectTransparency false in
/-- The rank-two standard stable pair with stability bound `s + 1` has a coordinate labeling
`ULift (Fin dim) ≃ ULift (Fin 2) × ULift (Fin (s + 1))` and an equivariant homeomorphism
`ComplexPoint U ≃ₜ TorusVectors Bool s` given by evaluating the corresponding affine
coordinates. -/
theorem mkStandardStablePair_rankTwo_coordinates (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 2) v d (s + 1) hc
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    letI := a.pair.torsorObject.act
    ∃ (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s + 1)))
      (coordinates : ComplexPoint U ≃ₜ TorusVectors Bool s),
      (∀ (u : ComplexPoint U) (i : Bool) (j : Fin (s + 1)),
        ((coordinates u) i).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨finTwoEquiv.symm i⟩, ⟨j⟩))))) ∧
      (∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (u : ComplexPoint U),
        coordinates (lift g u ≫ γ[(G₂).X, U]) =
          (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (ClosedPointAction.baseIso.hom ≫ g) ⟨finTwoEquiv.symm i⟩) • coordinates u) := by
  intro a U
  dsimp only [a, U, mkStandardStablePair]
  have mem_basicOpen_complexPoint_iff {X : Over S} (z : ComplexPoint X)
      (f : Γ(X.left, ⊤)) :
      z.underlying ∈ X.left.basicOpen f ↔
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appTop f) ≠ 0 := by
    let a : ℂ := (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom (z.left.appTop f)
    have hf : z.left.appTop f = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv a := by
      dsimp [a]
      change z.left.appTop f = ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv) (z.left.appTop f)
      rw [Iso.hom_inv_id]
      rfl
    change IsLocalRing.closedPoint ℂ ∈ z.left ⁻¹ᵁ X.left.basicOpen f ↔ a ≠ 0
    rw [Scheme.preimage_basicOpen]
    change IsLocalRing.closedPoint ℂ ∈ (Spec (CommRingCat.of ℂ)).basicOpen (z.left.appTop f) ↔ a ≠ 0
    rw [hf, mem_basicOpen_spec_ΓSpecIso_inv_iff]
    have hpt : (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ) = ⟨⊥, Ideal.isPrime_bot⟩ :=
      Subsingleton.elim _ _
    have hmax : (IsLocalRing.closedPoint ℂ : PrimeSpectrum ℂ).asIdeal = ⊥ :=
      congrArg PrimeSpectrum.asIdeal hpt
    rw [hmax, Ideal.mem_bot]
  let h := edidinGrahamStandardPair_geometry (K := ℂ) 2 (max (s + 1) 1) (by omega)
  let a₀ := Classical.choose h
  let _ := a₀.action
  let hex := Classical.choose_spec h
  obtain ⟨_, coords₀, _, hact, hrange, _, _⟩ := (Classical.choose_spec hex).2
  have hm : max (s + 1) 1 = s + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le s))
  let eFin : ULift.{0} (Fin (max (s + 1) 1)) ≃ ULift.{0} (Fin (s + 1)) :=
    Equiv.ulift.trans ((finCongr hm).trans Equiv.ulift.symm)
  let labels : ULift.{0} (Fin a₀.dimension) ≃ ULift.{0} (Fin 2) × ULift.{0} (Fin (s + 1)) :=
    coords₀.trans (Equiv.prodCongr (Equiv.refl _) eFin)
  -- Identify `U₀` with the open subscheme `ε.left.opensRange` of `AffineSpace`.
  let U₀ : Over S := a₀.torsorObject.E
  let V : Over S := Over.mk ((AffineSpace (ULift.{0} (Fin a₀.dimension)) S) ↘ S)
  let ε : U₀ ⟶ V := a₀.openTorsor.eps
  have _ : IsOpenImmersion ε.left := a₀.isOpen
  let W : V.left.Opens := ε.left.opensRange
  let eU_scheme : U₀.left ≅ W.toScheme := IsOpenImmersion.isoOfRangeEq ε.left W.ι (by
    rw [Scheme.Opens.range_ι]; rfl)
  have heU_comp : eU_scheme.hom ≫ W.ι = ε.left :=
    IsOpenImmersion.isoOfRangeEq_hom_fac ε.left W.ι _
  let eU : U₀ ≅ openScheme V W :=
    Over.isoMk eU_scheme (by
      show eU_scheme.hom ≫ (W.ι ≫ V.hom) = U₀.hom
      rw [← Category.assoc, heU_comp, ε.w])
  have heU_inc : eU.hom ≫ openInclusion V W = ε := by
    apply Over.OverMorphism.ext
    exact heU_comp
  let hU_open : ComplexPoint U₀ ≃ₜ {z : ComplexPoint V // z ∈ Point.overOpen W} :=
    { toFun := fun u => openHomeomorph V W (Point.map eU.hom u)
      invFun := fun z => Point.map eU.inv ((openHomeomorph V W).symm z)
      left_inv := fun u => by
        dsimp only
        rw [Homeomorph.symm_apply_apply, ← Point.map_comp_apply, eU.hom_inv_id, Point.map_id]
      right_inv := fun z => by
        dsimp only
        rw [← Point.map_comp_apply, eU.inv_hom_id, Point.map_id, Homeomorph.apply_symm_apply]
      continuous_toFun := (openHomeomorph V W).continuous.comp (Point.continuous_map eU.hom)
      continuous_invFun := (Point.continuous_map eU.inv).comp (openHomeomorph V W).symm.continuous }
  -- Reindex `(ULift (Fin dim) → ℂ) ≃ₜ (Bool → Fin (s + 1) → ℂ)` along `labels`.
  let eIdx : Bool × Fin (s + 1) ≃ ULift.{0} (Fin a₀.dimension) :=
    { toFun := fun p => labels.symm (⟨finTwoEquiv.symm p.1⟩, ⟨p.2⟩)
      invFun := fun k => (finTwoEquiv (labels k).1.down, (labels k).2.down)
      left_inv := fun p => by
        rcases p with ⟨i, j⟩
        simp only [Equiv.apply_symm_apply]
      right_inv := fun k => by
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        apply Prod.ext
        · ext
          simp
        · ext
          simp }
  let hPi : (ULift.{0} (Fin a₀.dimension) → ℂ) ≃ₜ (Bool → Fin (s + 1) → ℂ) :=
    { toFun := fun v i j => v (eIdx (i, j))
      invFun := fun w k => w (eIdx.symm k).1 (eIdx.symm k).2
      left_inv := fun v => funext fun k => by simp
      right_inv := fun w => funext fun i => funext fun j => by simp
      continuous_toFun := continuous_pi fun i => continuous_pi fun j =>
        continuous_apply (eIdx (i, j))
      continuous_invFun := continuous_pi fun k =>
        (continuous_apply (eIdx.symm k).2).comp (continuous_apply (eIdx.symm k).1) }
  let hCoordAll : ComplexPoint V ≃ₜ (Bool → Fin (s + 1) → ℂ) :=
    (affineSpaceHomeomorph (ULift.{0} (Fin a₀.dimension))).trans hPi
  have hCoordAll_apply : ∀ (z : ComplexPoint V) (i : Bool) (j : Fin (s + 1)),
      hCoordAll z i j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (z.left.appTop (AffineSpace.coord S (labels.symm (⟨finTwoEquiv.symm i⟩, ⟨j⟩)))) :=
    fun z i j => by
      change affineSpaceEquiv (ULift.{0} (Fin a₀.dimension)) z (eIdx (i, j)) = _
      rfl
  -- Show `z ∈ Point.overOpen W ↔ ∀ i, hCoordAll z i ≠ 0`.
  have hmem : ∀ z : ComplexPoint V,
      z ∈ Point.overOpen W ↔ ∀ i : Bool, hCoordAll z i ≠ 0 := by
    intro z
    have hW : z ∈ Point.overOpen W ↔ z.underlying ∈ Set.range a₀.openTorsor.eps.left := Iff.rfl
    rw [hW, hrange z.underlying]
    constructor
    · intro hne i
      let i' : ULift.{0} (Fin 2) := ⟨finTwoEquiv.symm i⟩
      obtain ⟨j', hj'⟩ := hne i'
      intro hz0
      have hcoord : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (z.left.appTop (AffineSpace.coord S (coords₀.symm (i', j')))) ≠ 0 :=
        (mem_basicOpen_complexPoint_iff z _).mp hj'
      have hsym : coords₀.symm (i', j') = labels.symm (i', eFin j') := by
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        dsimp [labels]
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hsym] at hcoord
      have h0 := congrFun hz0 (eFin j').down
      rw [hCoordAll_apply] at h0
      exact hcoord h0
    · intro hne i'
      have hexj : ∃ j : Fin (s + 1),
          hCoordAll z (finTwoEquiv i'.down) j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (finTwoEquiv i'.down) (funext hall)
      obtain ⟨j, hj⟩ := hexj
      refine ⟨eFin.symm ⟨j⟩, ?_⟩
      have hi' : (⟨finTwoEquiv.symm (finTwoEquiv i'.down)⟩ : ULift.{0} (Fin 2)) = i' := by
        cases i' with
        | up k => simp
      have hsym : coords₀.symm (i', eFin.symm ⟨j⟩) =
          labels.symm (⟨finTwoEquiv.symm (finTwoEquiv i'.down)⟩, ⟨j⟩) := by
        rw [hi']
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        dsimp [labels]
        rw [Equiv.apply_symm_apply]
        simp
      exact (mem_basicOpen_complexPoint_iff (X := V) z _).mpr (by
        rw [hsym, ← hCoordAll_apply]
        exact hj)
  -- Restrict `hCoordAll` rowwise to `TorusVectors Bool s`.
  let hSub : {z : ComplexPoint V // z ∈ Point.overOpen W} ≃ₜ TorusVectors Bool s :=
    { toFun := fun z i => ⟨hCoordAll z.1 i, (hmem z.1).mp z.2 i⟩
      invFun := fun w => ⟨hCoordAll.symm (fun i => (w i).val),
        (hmem _).mpr (fun i h => (w i).2
          ((congrFun (hCoordAll.apply_symm_apply (fun i => (w i).val)) i).symm.trans h))⟩
      left_inv := fun z => Subtype.ext (hCoordAll.symm_apply_apply z.1)
      right_inv := fun w => funext fun i => Subtype.ext
        (congrFun (hCoordAll.apply_symm_apply (fun i => (w i).val)) i)
      continuous_toFun := continuous_pi fun i =>
        (((continuous_apply i).comp hCoordAll.continuous).comp continuous_subtypeVal).subtype_mk _
      continuous_invFun :=
        (hCoordAll.symm.continuous.comp (continuous_pi fun i =>
          continuous_subtypeVal.comp (continuous_apply i))).subtype_mk _ }
  let coordinates : ComplexPoint U₀ ≃ₜ TorusVectors Bool s :=
    hU_open.trans hSub
  have hcoord_eq : ∀ (u : ComplexPoint U₀) (i : Bool) (j : Fin (s + 1)),
      ((coordinates u) i).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((u ≫ ε).left.appTop (AffineSpace.coord S (labels.symm (⟨finTwoEquiv.symm i⟩, ⟨j⟩)))) := by
    intro u i j
    change hCoordAll (Point.map (openInclusion V W) (Point.map eU.hom u)) i j = _
    rw [← Point.map_comp_apply, heU_inc, hCoordAll_apply]
    rfl
  refine ⟨labels, coordinates, hcoord_eq, ?_⟩
  change ∀ (g : 𝟙_ (Over S) ⟶ (G₂).X) (u : ComplexPoint U₀),
    let _ := a₀.torsorObject.act
    coordinates (lift g u ≫ γ[(G₂).X, U₀]) =
      (fun i : Bool => TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨finTwoEquiv.symm i⟩) • coordinates u
  intro g u
  let _ := a₀.torsorObject.act
  funext i
  apply Subtype.ext
  funext j
  rw [torusVectors_smul_apply]
  rw [hcoord_eq]
  have hequiv : γ[(G₂).X, U₀] ≫ ε = ((G₂).X ◁ ε) ≫ γ[(G₂).X, V] :=
    a₀.openTorsor.isEquivariant.smul_hom
  have hcomp : lift g u ≫ γ[(G₂).X, U₀] ≫ ε = lift g (u ≫ ε) ≫ γ[(G₂).X, V] := by
    rw [hequiv, ← Category.assoc, lift_whiskerLeft]
  rw [Category.assoc, hcomp]
  have hsym : labels.symm (⟨finTwoEquiv.symm i⟩, ⟨j⟩) =
      coords₀.symm (⟨finTwoEquiv.symm i⟩, eFin.symm ⟨j⟩) := by
    apply labels.injective
    rw [Equiv.apply_symm_apply]
    dsimp [labels]
    rw [Equiv.apply_symm_apply]
    simp
  rw [hsym]
  let g' : (Spec (CommRingCat.of ℂ)).asOver S ⟶ (G₂).X := ClosedPointAction.baseIso.hom ≫ g
  let v' : (Spec (CommRingCat.of ℂ)).asOver S ⟶ V := ClosedPointAction.baseIso.hom ≫ (u ≫ ε)
  have hact_pt := hact ℂ g' v' ⟨finTwoEquiv.symm i⟩ (eFin.symm ⟨j⟩)
  have hlift : lift g' v' = ClosedPointAction.baseIso.hom ≫ lift g (u ≫ ε) := by
    apply hom_ext <;> simp [g', v']
  rw [hlift, Category.assoc] at hact_pt
  have hbase_id : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 S := by
    have hw : (ClosedPointAction.baseIso (R := ℂ)).hom.left = (S ↘ S) := by
      simpa using (ClosedPointAction.baseIso (R := ℂ)).hom.w
    exact hw.trans (Spec.map_id (CommRingCat.of ℂ))
  have happ : (ClosedPointAction.baseIso.hom ≫ lift g (u ≫ ε) ≫ γ[(G₂).X, V]).left.appTop
      (AffineSpace.coord S (coords₀.symm (⟨finTwoEquiv.symm i⟩, eFin.symm ⟨j⟩))) =
      (lift g (u ≫ ε) ≫ γ[(G₂).X, V]).left.appTop
        (AffineSpace.coord S (coords₀.symm (⟨finTwoEquiv.symm i⟩, eFin.symm ⟨j⟩))) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, hbase_id, Scheme.Hom.id_appTop]
    rfl
  have happ_v : v'.left.appTop
        (AffineSpace.coord S (coords₀.symm (⟨finTwoEquiv.symm i⟩, eFin.symm ⟨j⟩))) =
      (u ≫ ε).left.appTop
        (AffineSpace.coord S (coords₀.symm (⟨finTwoEquiv.symm i⟩, eFin.symm ⟨j⟩))) := by
    change (ClosedPointAction.baseIso.hom ≫ (u ≫ ε)).left.appTop _ = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop, hbase_id, Scheme.Hom.id_appTop]
    rfl
  have hact_val := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hact_pt
  dsimp only at hact_val
  rw [happ, happ_v, map_mul] at hact_val
  refine hact_val.trans ?_
  have hinv_hom : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        (↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) g'
          ⟨finTwoEquiv.symm i⟩) : ℂ)) =
      ↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) g'
        ⟨finTwoEquiv.symm i⟩) := by
    change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) _ = _
    rw [Iso.inv_hom_id]
    rfl
  rw [hinv_hom, ← hsym, ← hcoord_eq u i j]
  rfl

end HodgeAtoms
