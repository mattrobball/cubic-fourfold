module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.one_parameter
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
local notation "G₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option backward.isDefEq.respectTransparency false in
private theorem mem_basicOpen_complexPoint_iff {X : Over S} (z : ComplexPoint X)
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

set_option backward.isDefEq.respectTransparency false in
/-- The rank-one standard stable pair with stability bound `s + 1` has ambient dimension `s + 1`. -/
theorem mkStandardStablePair_rankOne_dimension (v d : ℤ) (s : ℕ) (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.dimension = s + 1 := by
  dsimp [mkStandardStablePair]
  let h := edidinGrahamStandardPair_geometry (K := ℂ) 1 (max (s + 1) 1) (by omega)
  obtain ⟨_, _, hdim, _, _, _, _⟩ := (Classical.choose_spec (Classical.choose_spec h)).2
  rw [hdim]
  omega

set_option backward.isDefEq.respectTransparency false in
/-- The rank-one standard stable pair with stability bound `s + 1` has a coordinate labeling
`ULift (Fin dim) ≃ ULift (Fin 1) × ULift (Fin (s + 1))` and an equivariant homeomorphism
`ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)` given by evaluating the corresponding
affine coordinates. -/
theorem mkStandardStablePair_rankOne_coordinates (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let U := a.pair.torsorObject.E
    letI := a.pair.action
    letI := a.pair.torsorObject.act
    ∃ (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)),
      (∀ (u : ComplexPoint U) (j : Fin (s + 1)),
        (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          ((u ≫ a.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))))) ∧
      (∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (u : ComplexPoint U),
        coordinates (lift g u ≫ γ[(G₁).X, U]) =
          TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ • coordinates u) := by
  intro a U
  dsimp only [a, U, mkStandardStablePair]
  let h := edidinGrahamStandardPair_geometry (K := ℂ) 1 (max (s + 1) 1) (by omega)
  let a₀ := Classical.choose h
  let _ := a₀.action
  let hex := Classical.choose_spec h
  obtain ⟨_, coords₀, _, hact, hrange, _, _⟩ := (Classical.choose_spec hex).2
  have hm : max (s + 1) 1 = s + 1 := Nat.max_eq_left (Nat.succ_le_succ (Nat.zero_le s))
  let eFin : ULift.{0} (Fin (max (s + 1) 1)) ≃ ULift.{0} (Fin (s + 1)) :=
    Equiv.ulift.trans ((finCongr hm).trans Equiv.ulift.symm)
  let labels : ULift.{0} (Fin a₀.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)) :=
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
  -- Reindex `(ULift (Fin dim) → ℂ) ≃ₜ (Fin (s + 1) → ℂ)` along `labels`.
  let eIdx : Fin (s + 1) ≃ ULift.{0} (Fin a₀.dimension) :=
    { toFun := fun j => labels.symm (⟨0⟩, ⟨j⟩)
      invFun := fun k => (labels k).2.down
      left_inv := fun j => by simp
      right_inv := fun k => by
        have h0 : (labels k).1 = ⟨0⟩ := by
          rcases (labels k).1 with ⟨i⟩
          exact congrArg ULift.up (Fin.eq_zero i)
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext h0.symm rfl }
  let hPi : (ULift.{0} (Fin a₀.dimension) → ℂ) ≃ₜ (Fin (s + 1) → ℂ) :=
    { toFun := fun v j => v (eIdx j)
      invFun := fun w k => w (eIdx.symm k)
      left_inv := fun v => funext fun k => by simp
      right_inv := fun w => funext fun j => by simp
      continuous_toFun := continuous_pi fun j => continuous_apply (eIdx j)
      continuous_invFun := continuous_pi fun k => continuous_apply (eIdx.symm k) }
  let hCoordAll : ComplexPoint V ≃ₜ (Fin (s + 1) → ℂ) :=
    (affineSpaceHomeomorph (ULift.{0} (Fin a₀.dimension))).trans hPi
  have hCoordAll_apply : ∀ (z : ComplexPoint V) (j : Fin (s + 1)),
      hCoordAll z j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        (z.left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))) := fun z j => by
    change affineSpaceEquiv (ULift.{0} (Fin a₀.dimension)) z (eIdx j) = _
    rfl
  -- Show `z ∈ Point.overOpen W ↔ hCoordAll z ≠ 0`.
  have hmem : ∀ z : ComplexPoint V, z ∈ Point.overOpen W ↔ hCoordAll z ≠ 0 := by
    intro z
    have hW : z ∈ Point.overOpen W ↔ z.underlying ∈ Set.range a₀.openTorsor.eps.left := Iff.rfl
    rw [hW, hrange z.underlying]
    constructor
    · intro hne hz0
      obtain ⟨j₀, hj₀⟩ := hne ⟨0⟩
      have hcoord : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (z.left.appTop (AffineSpace.coord S (coords₀.symm (⟨0⟩, j₀)))) ≠ 0 :=
        (mem_basicOpen_complexPoint_iff z _).mp hj₀
      have hsym : coords₀.symm (⟨0⟩, j₀) = labels.symm (⟨0⟩, eFin j₀) := by
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        dsimp [labels]
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hsym] at hcoord
      have h0 := congrFun hz0 (eFin j₀).down
      rw [hCoordAll_apply] at h0
      exact hcoord h0
    · intro hne i
      have hi : i = ⟨0⟩ := by
        rcases i with ⟨i'⟩
        exact congrArg ULift.up (Fin.eq_zero i')
      subst hi
      have hexj : ∃ j : Fin (s + 1), hCoordAll z j ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨j, hj⟩ := hexj
      refine ⟨eFin.symm ⟨j⟩, ?_⟩
      have hsym : coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩) = labels.symm (⟨0⟩, ⟨j⟩) := by
        apply labels.injective
        rw [Equiv.apply_symm_apply]
        dsimp [labels]
        rw [Equiv.apply_symm_apply]
        simp
      exact (mem_basicOpen_complexPoint_iff (X := V) z _).mpr (by
        rw [hsym, ← hCoordAll_apply]
        exact hj)
  -- Restrict `hCoordAll` to `{z // z ∈ Point.overOpen W} ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)`.
  let hSub : {z : ComplexPoint V // z ∈ Point.overOpen W} ≃ₜ
      Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    { toFun := fun z => ⟨hCoordAll z.1, (hmem z.1).mp z.2⟩
      invFun := fun w => ⟨hCoordAll.symm w.1, (hmem _).mpr (by rw [hCoordAll.apply_symm_apply]; exact w.2)⟩
      left_inv := fun z => Subtype.ext (hCoordAll.symm_apply_apply z.1)
      right_inv := fun w => Subtype.ext (hCoordAll.apply_symm_apply w.1)
      continuous_toFun := (hCoordAll.continuous.comp continuous_subtypeVal).subtype_mk _
      continuous_invFun := (hCoordAll.symm.continuous.comp continuous_subtypeVal).subtype_mk _ }
  let coordinates : ComplexPoint U₀ ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) :=
    hU_open.trans hSub
  have hcoord_eq : ∀ (u : ComplexPoint U₀) (j : Fin (s + 1)),
      (coordinates u).val j = (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
        ((u ≫ ε).left.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩)))) := by
    intro u j
    change hCoordAll (Point.map (openInclusion V W) (Point.map eU.hom u)) j = _
    rw [← Point.map_comp_apply, heU_inc, hCoordAll_apply]
    rfl
  refine ⟨labels, coordinates, hcoord_eq, ?_⟩
  change ∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (u : ComplexPoint U₀),
    let _ := a₀.torsorObject.act
    coordinates (lift g u ≫ γ[(G₁).X, U₀]) =
      TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
        (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩ • coordinates u
  intro g u
  let _ := a₀.torsorObject.act
  apply Subtype.ext
  funext j
  rw [hcoord_eq]
  have hequiv : γ[(G₁).X, U₀] ≫ ε = ((G₁).X ◁ ε) ≫ γ[(G₁).X, V] :=
    a₀.openTorsor.isEquivariant.smul_hom
  have hcomp : lift g u ≫ γ[(G₁).X, U₀] ≫ ε = lift g (u ≫ ε) ≫ γ[(G₁).X, V] := by
    rw [hequiv, ← Category.assoc, lift_whiskerLeft]
  rw [Category.assoc, hcomp]
  have hsym : labels.symm (⟨0⟩, ⟨j⟩) = coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩) := by
    apply labels.injective
    rw [Equiv.apply_symm_apply]
    dsimp [labels]
    rw [Equiv.apply_symm_apply]
    simp
  rw [hsym]
  let g' : (Spec (CommRingCat.of ℂ)).asOver S ⟶ (G₁).X := ClosedPointAction.baseIso.hom ≫ g
  let v' : (Spec (CommRingCat.of ℂ)).asOver S ⟶ V := ClosedPointAction.baseIso.hom ≫ (u ≫ ε)
  have hact_pt := hact ℂ g' v' ⟨0⟩ (eFin.symm ⟨j⟩)
  have hlift : lift g' v' = ClosedPointAction.baseIso.hom ≫ lift g (u ≫ ε) := by
    apply hom_ext <;> simp [g', v']
  rw [hlift, Category.assoc] at hact_pt
  have hbase_id : (ClosedPointAction.baseIso (R := ℂ)).hom.left = 𝟙 S := by
    have hw : (ClosedPointAction.baseIso (R := ℂ)).hom.left = (S ↘ S) := by
      simpa using (ClosedPointAction.baseIso (R := ℂ)).hom.w
    exact hw.trans (Spec.map_id (CommRingCat.of ℂ))
  have happ : (ClosedPointAction.baseIso.hom ≫ lift g (u ≫ ε) ≫ γ[(G₁).X, V]).left.appTop
      (AffineSpace.coord S (coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩))) =
      (lift g (u ≫ ε) ≫ γ[(G₁).X, V]).left.appTop
        (AffineSpace.coord S (coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩))) := by
    rw [Over.comp_left, Scheme.Hom.comp_appTop, hbase_id, Scheme.Hom.id_appTop]
    rfl
  have happ_v : v'.left.appTop (AffineSpace.coord S (coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩))) =
      (u ≫ ε).left.appTop (AffineSpace.coord S (coords₀.symm (⟨0⟩, eFin.symm ⟨j⟩))) := by
    change (ClosedPointAction.baseIso.hom ≫ (u ≫ ε)).left.appTop _ = _
    rw [Over.comp_left, Scheme.Hom.comp_appTop, hbase_id, Scheme.Hom.id_appTop]
    rfl
  have hact_val := congrArg (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom hact_pt
  dsimp only at hact_val
  rw [happ, happ_v, map_mul] at hact_val
  refine hact_val.trans ?_
  have hinv_hom : (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv
        (↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) g' ⟨0⟩) : ℂ)) =
      ↑(TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ) g' ⟨0⟩) := by
    change ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) _ = _
    rw [Iso.inv_hom_id]
    rfl
  rw [hinv_hom, ← hsym, ← hcoord_eq u j]
  rfl

private def borelApproximationHomeoOfQuotient (s : ℕ)
    {A : Type} {Z : Type*} [TopologicalSpace A] [CompactSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace Z] [T2Space Z]
    (f_raw : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × A → Z)
    (h_cont : Continuous f_raw)
    (h_wd : ∀ (t : ℂˣ) (u : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a : A),
      f_raw (t • u, t • a) = f_raw (u, a))
    (h_inj : ∀ (u₁ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a₁ : A)
      (u₂ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a₂ : A),
      f_raw (u₁, a₁) = f_raw (u₂, a₂) → ∃ t : ℂˣ, t • u₂ = u₁ ∧ t • a₂ = a₁)
    (h_surj : ∀ z : Z, ∃ p, f_raw p = z) :
    Z ≃ₜ borelApproximation A s := by
  have _ : CompactSpace (borelApproximation A s) := compactSpace_borelApproximation A s
  let f : borelApproximation A s → Z :=
    Quotient.lift f_raw (fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ h => by
      obtain ⟨t, ht1, ht2⟩ := (TauCeti.BalancedProduct.mk_eq_mk_iff).mp (Quotient.sound h)
      rw [← ht1, ← ht2]
      exact h_wd t u₂ a₂)
  have hf_cont : Continuous f :=
    (isOpenQuotientMap_balancedProductMk (G := ℂˣ)
      (E := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (A := A)).isQuotientMap.continuous_iff.mpr
      h_cont
  have hf_bij : Function.Bijective f := by
    refine ⟨fun x₁ x₂ hx => ?_, fun z => ?_⟩
    · exact Quotient.inductionOn₂ x₁ x₂ (fun ⟨u₁, a₁⟩ ⟨u₂, a₂⟩ hx =>
        (TauCeti.BalancedProduct.mk_eq_mk_iff).mpr (h_inj u₁ a₁ u₂ a₂ hx)) hx
    · obtain ⟨⟨u, a⟩, hza⟩ := h_surj z
      exact ⟨TauCeti.BalancedProduct.mk ℂˣ u a, hza⟩
  exact (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf_bij) hf_cont).symm

private theorem borelApproximationHomeoOfQuotient_symm_mk (s : ℕ)
    {A : Type} {Z : Type*} [TopologicalSpace A] [CompactSpace A] [MulAction ℂˣ A] [ContinuousSMul ℂˣ A]
    [TopologicalSpace Z] [T2Space Z]
    (f_raw : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × A → Z)
    (h_cont : Continuous f_raw)
    (h_wd : ∀ (t : ℂˣ) (u : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a : A),
      f_raw (t • u, t • a) = f_raw (u, a))
    (h_inj : ∀ (u₁ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a₁ : A)
      (u₂ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a₂ : A),
      f_raw (u₁, a₁) = f_raw (u₂, a₂) → ∃ t : ℂˣ, t • u₂ = u₁ ∧ t • a₂ = a₁)
    (h_surj : ∀ z : Z, ∃ p, f_raw p = z)
    (u : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (a : A) :
    (borelApproximationHomeoOfQuotient s f_raw h_cont h_wd h_inj h_surj).symm
      (TauCeti.BalancedProduct.mk ℂˣ u a) = f_raw (u, a) :=
  rfl

/-- Given an equivariant coordinate homeomorphism `ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s+1) → ℂ)`
for a rank-one torus torsor `π : U ⟶ B` and an algebraic associated bundle `(Y, cover)` for a
`SmoothProjectiveComplexVariety` `X` with `IsRankOneTorusAction X`, if `ComplexPoint B` and
`ComplexPoint Y` are Hausdorff, then the quotient homeomorphisms `eB` and `eY` exist and satisfy
`BorelAssociatedBundleChart`. -/
theorem exists_borelAssociatedBundleChart_of_coordinates
    (s : ℕ) (U B : Over S) [ModObj (G₁).X U]
    (π : U ⟶ B) [hTorsor : IsFppfGTorsor (G := (G₁).X) π]
    [T2Space (ComplexPoint B)]
    (coordinates : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
    (hCoordEquiv : ∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (u : ComplexPoint U),
      coordinates (lift g u ≫ γ[(G₁).X, U]) =
        SMul.smul (M := ℂˣ) (α := Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
          (TauCeti.SplitTorus.schemePointsMulEquiv (R := ℂ) (A := ℂ)
            (ClosedPointAction.baseIso.hom ≫ g) ⟨0⟩) (coordinates u))
    (X : SmoothProjectiveComplexVariety) [ModObj (G₁).X X.over]
    [MulAction ℂˣ (ComplexPoint X.over)] [ContinuousSMul ℂˣ (ComplexPoint X.over)]
    (hActX : IsRankOneTorusAction X)
    (Y : Over B.left) (cover : U ⊗ X.over ⟶ (Over.map B.hom).obj Y)
    (hAss : IsAlgebraicAssociatedBundle (ModObj.smul (M := (G₁).X) (X := U))
      (ModObj.smul (M := (G₁).X) (X := X.over)) π Y cover)
    [T2Space (ComplexPoint ((Over.map B.hom).obj Y))] :
    ∃ (eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s)
      (eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s),
      BorelAssociatedBundleChart s U X.over B Y π cover coordinates eB eY := by
  obtain ⟨hpb, hinv⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss
  have _ : Surjective π.left := hTorsor.isSurjective
  have _ : LocallyOfFinitePresentation π.left := hTorsor.locallyOfFinitePresentation
  have hpi_surj : ∀ b : ComplexPoint B, ∃ u : ComplexPoint U, Point.map π u = b :=
    exists_complexPoint_lift_of_surjective π
  -- Helper: converting `t : ℂˣ` to a `ℂ`-point `g : 𝟙_ (Over S) ⟶ (G₁).X`.
  let mkG : ℂˣ → (𝟙_ (Over S) ⟶ (G₁).X) := fun t =>
    (SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1))).symm (fun _ => t)
  have hmkG_pt : ∀ t : ℂˣ, SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1)) (mkG t) ⟨0⟩ = t :=
    fun t => by simp [mkG]
  have hcoord_symm_smul : ∀ (t : ℂˣ) (z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)),
      coordinates.symm (t • z) = lift (mkG t) (coordinates.symm z) ≫ γ[(G₁).X, U] := by
    intro t z
    apply coordinates.injective
    rw [coordinates.apply_symm_apply, hCoordEquiv, ← SeidelVarietyHelpers.torusPt_apply,
      hmkG_pt, coordinates.apply_symm_apply]
    rfl
  have hActX_mkG : ∀ (t : ℂˣ) (x : ComplexPoint X.over),
      t • x = lift (mkG t) x ≫ γ[(G₁).X, X.over] := by
    intro t x
    have h := hActX (mkG t) x
    rw [← SeidelVarietyHelpers.torusPt_apply, hmkG_pt] at h
    exact h
  have hpi_smul : ∀ (g : 𝟙_ (Over S) ⟶ (G₁).X) (u : ComplexPoint U),
      Point.map π (lift g u ≫ γ[(G₁).X, U]) = Point.map π u := by
    intro g u
    change (lift g u ≫ γ[(G₁).X, U]) ≫ π = u ≫ π
    rw [Category.assoc, hTorsor.actOver, lift_snd_assoc]
  -- 1. Build `eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s`.
  let fB_raw : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × PUnit.{1} → ComplexPoint B :=
    fun p => Point.map π (coordinates.symm p.1)
  have hfB_cont : Continuous fB_raw :=
    (Point.continuous_map π).comp (coordinates.symm.continuous.comp continuous_fst)
  have hfB_wd : ∀ (t : ℂˣ) (z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p : PUnit.{1}),
      fB_raw (t • z, t • p) = fB_raw (z, p) := fun t z _ => by
    dsimp [fB_raw]
    rw [hcoord_symm_smul, hpi_smul]
  have hfB_inj : ∀ (z₁ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p₁ : PUnit.{1})
      (z₂ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p₂ : PUnit.{1}),
      fB_raw (z₁, p₁) = fB_raw (z₂, p₂) → ∃ t : ℂˣ, t • z₂ = z₁ ∧ t • p₂ = p₁ := by
    intro z₁ p₁ z₂ p₂ hp
    obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (G₁).X) π
      (coordinates.symm z₂) (coordinates.symm z₁) hp.symm
    refine ⟨SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1)) g ⟨0⟩, ?_, Subsingleton.elim _ _⟩
    have h1 := congrArg coordinates hg
    change coordinates (lift g (coordinates.symm z₂) ≫ γ[(G₁).X, U]) =
      coordinates (coordinates.symm z₁) at h1
    rw [hCoordEquiv, ← SeidelVarietyHelpers.torusPt_apply, coordinates.apply_symm_apply,
      coordinates.apply_symm_apply] at h1
    exact h1
  have hfB_surj : ∀ b : ComplexPoint B, ∃ p, fB_raw p = b := by
    intro b
    obtain ⟨u, hu⟩ := hpi_surj b
    exact ⟨(coordinates u, PUnit.unit), by dsimp [fB_raw]; rw [coordinates.symm_apply_apply, hu]⟩
  let eB : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s :=
    borelApproximationHomeoOfQuotient s fB_raw hfB_cont hfB_wd hfB_inj hfB_surj
  -- 2. Build `eY : ComplexPoint Y ≃ₜ borelApproximation (ComplexPoint X.over) s`.
  let fY_raw : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X.over →
      ComplexPoint ((Over.map B.hom).obj Y) :=
    fun p => Point.map cover (lift (coordinates.symm p.1) p.2)
  have hfY_cont : Continuous fY_raw := by
    have heq : fY_raw = (Point.map cover) ∘ (analyticProductCompatibility U X.over).symm ∘
        (fun p : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ) × ComplexPoint X.over =>
          (coordinates.symm p.1, p.2)) := by
      funext ⟨z, x⟩
      dsimp [fY_raw]
      congr 1
    rw [heq]
    exact (Point.continuous_map cover).comp
      ((analyticProductCompatibility U X.over).symm.continuous.comp
        ((coordinates.symm.continuous.comp continuous_fst).prodMk continuous_snd))
  have hfY_wd : ∀ (t : ℂˣ) (z : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ))
      (x : ComplexPoint X.over),
      fY_raw (t • z, t • x) = fY_raw (z, x) := by
    intro t z x
    dsimp [fY_raw]
    rw [hcoord_symm_smul, hActX_mkG]
    change lift (lift (mkG t) (coordinates.symm z) ≫ γ[(G₁).X, U])
        (lift (mkG t) x ≫ γ[(G₁).X, X.over]) ≫ cover =
      lift (coordinates.symm z) x ≫ cover
    have hcomp : lift (lift (mkG t) (coordinates.symm z) ≫ γ[(G₁).X, U])
        (lift (mkG t) x ≫ γ[(G₁).X, X.over]) =
        lift (mkG t) (lift (coordinates.symm z) x) ≫
          lift ((G₁).X ◁ fst U X.over ≫ γ[(G₁).X, U])
            ((G₁).X ◁ snd U X.over ≫ γ[(G₁).X, X.over]) := by
      apply hom_ext
      · rw [lift_fst, Category.assoc, lift_fst, ← Category.assoc, lift_whiskerLeft, lift_fst]
      · rw [lift_snd, Category.assoc, lift_snd, ← Category.assoc, lift_whiskerLeft, lift_snd]
    rw [hcomp, Category.assoc, hinv, lift_snd_assoc]
  have hfY_inj : ∀ (z₁ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x₁ : ComplexPoint X.over)
      (z₂ : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (x₂ : ComplexPoint X.over),
      fY_raw (z₁, x₁) = fY_raw (z₂, x₂) → ∃ t : ℂˣ, t • z₂ = z₁ ∧ t • x₂ = x₁ := by
    intro z₁ x₁ z₂ x₂ hcov
    have hpi : Point.map π (coordinates.symm z₁) = Point.map π (coordinates.symm z₂) := by
      change coordinates.symm z₁ ≫ π = coordinates.symm z₂ ≫ π
      have h1 := congrArg (· ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B)) hcov
      dsimp only [fY_raw] at h1
      change (lift (coordinates.symm z₁) x₁ ≫ cover) ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) =
        (lift (coordinates.symm z₂) x₂ ≫ cover) ≫ (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) at h1
      rw [Category.assoc, Category.assoc, hpb.w, lift_fst_assoc, lift_fst_assoc] at h1
      exact h1
    obtain ⟨g, hg, _⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := (G₁).X) π
      (coordinates.symm z₂) (coordinates.symm z₁) hpi.symm
    let t : ℂˣ := SeidelVarietyHelpers.torusPt (ULift.{0} (Fin 1)) g ⟨0⟩
    have ht1 : t • z₂ = z₁ := by
      have h1 := congrArg coordinates hg
      change coordinates (lift g (coordinates.symm z₂) ≫ γ[(G₁).X, U]) =
        coordinates (coordinates.symm z₁) at h1
      rw [hCoordEquiv, ← SeidelVarietyHelpers.torusPt_apply, coordinates.apply_symm_apply,
        coordinates.apply_symm_apply] at h1
      exact h1
    have hcov2 : lift (coordinates.symm z₁) (t • x₂) ≫ cover =
        lift (coordinates.symm z₁) x₁ ≫ cover := by
      have hwd : fY_raw (z₁, t • x₂) = fY_raw (z₂, x₂) := by
        rw [← ht1]
        exact hfY_wd t z₂ x₂
      exact hwd.trans hcov.symm
    have heq_ux : lift (coordinates.symm z₁) (t • x₂) = lift (coordinates.symm z₁) x₁ :=
      hpb.hom_ext hcov2 (by rw [lift_fst, lift_fst])
    have ht2 : t • x₂ = x₁ := by
      have h := congrArg (· ≫ snd U X.over) heq_ux
      rw [lift_snd, lift_snd] at h
      exact h
    exact ⟨t, ht1, ht2⟩
  have hfY_surj : ∀ y : ComplexPoint ((Over.map B.hom).obj Y), ∃ p, fY_raw p = y := by
    intro y
    let b : ComplexPoint B := Point.map (Over.homMk Y.hom rfl : (Over.map B.hom).obj Y ⟶ B) y
    obtain ⟨u, hu⟩ := hpi_surj b
    let ux : ComplexPoint (U ⊗ X.over) := hpb.lift y u hu.symm
    have hfst : ux ≫ fst U X.over = u := hpb.lift_snd y u hu.symm
    have hcov : ux ≫ cover = y := hpb.lift_fst y u hu.symm
    let x : ComplexPoint X.over := ux ≫ snd U X.over
    have hux : lift u x = ux := by
      apply hom_ext
      · rw [lift_fst, hfst]
      · rw [lift_snd]
    exact ⟨(coordinates u, x), by dsimp [fY_raw]; rw [coordinates.symm_apply_apply, hux]; exact hcov⟩
  let eY : ComplexPoint ((Over.map B.hom).obj Y) ≃ₜ borelApproximation (ComplexPoint X.over) s :=
    borelApproximationHomeoOfQuotient s fY_raw hfY_cont hfY_wd hfY_inj hfY_surj
  refine ⟨eB, eY, (borelAssociatedBundleChart_iff s U X.over B Y π cover coordinates eB eY).mpr ?_⟩
  refine ⟨hpb.w, fun u => ⟨?_, fun x => ?_⟩⟩
  · apply eB.symm.injective
    rw [eB.symm_apply_apply, borelApproximationHomeoOfQuotient_symm_mk]
    dsimp [fB_raw]
    rw [coordinates.symm_apply_apply]
  · apply eY.symm.injective
    rw [eY.symm_apply_apply, borelApproximationHomeoOfQuotient_symm_mk]
    dsimp [fY_raw]
    rw [coordinates.symm_apply_apply]

end HodgeAtoms
