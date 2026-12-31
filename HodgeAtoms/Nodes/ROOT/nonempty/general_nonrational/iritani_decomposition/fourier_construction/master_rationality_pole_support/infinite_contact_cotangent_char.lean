module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.infinite_contact_cotangent_weight
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.comp_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.id_left_hom
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family_pullback
import StacksFrontier.Deformation.Artin.Obstruction.NaiveVersalityFieldVersalLift
import TauCeti.AlgebraicGeometry.VectorBundle.Rank

public section

open CategoryTheory AlgebraicGeometry Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false in
/-- On a genus-zero stable map over an algebraically closed field `K`, for any marking `i` on an
irreducible component `E` with normalization `ν : Ẽ → C`, there exists a nonzero `M : ℕ` such that
every curve automorphism `t` in `markedCurveStack n` over `𝟙 (Spec K)` that commutes with the map
on `Ẽ` acts on the marked cotangent fiber of any `IsPrestableMarkedCotangentRepresentation` by
multiplication by a scalar `u ∈ K` satisfying `u ^ M = 1`. -/
theorem stableMap_markedComponent_cotangent_pow_eq_one
    {S Y : Scheme.{u}} (sY : Y ⟶ S) {K : Type u} [Field K] [IsAlgClosed K]
    (k : Spec (.of K) ⟶ S) (n : ℕ) (ξ : MarkedMapObject sY k n)
    (hstab : PrestableMap.IsStableMap ξ.of.obj)
    (i : Fin n) {E : Set ξ.of.obj.curve.total}
    (hE : E ∈ irreducibleComponents ξ.of.obj.curve.total)
    (hpE : ξ.of.obj.curve.marking i (IsLocalRing.closedPoint K) ∈ E)
    (hG : IsGroupoidValued (markedCurveStack.{u} n))
    (hS : (markedCurveStack.{u} n).IsStack Scheme.fppfTopology)
    (L : StackFiniteLocallyFreeModule (⟨markedCurveStack.{u} n, hG, hS⟩ : StackInGroupoids))
    (hL : IsPrestableMarkedCotangentRepresentation i hG hS L)
    (x : MarkedCurveSections.Family n (Spec (.of K)))
    (e : MarkedCurveFamily.ofPointed ξ.of.obj.curve ≅ MarkedCurveSections.familyOf x) :
    let C := ξ.of.obj.curve
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    let objX : (markedCurveStack.{u} n).CoGrothendieck := ⟨Spec (.of K), x⟩
    ∃ M : ℕ, M ≠ 0 ∧
      ∀ (t : objX ⟶ objX), t.base = 𝟙 (Spec (.of K)) →
        (let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
            Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
              (AlgSpace.ofScheme.map t.base).hom;
          yoneda.map ν ≫ e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom ≫ yoneda.map ξ.of.obj.map =
            yoneda.map ν ≫ yoneda.map ξ.of.obj.map) →
        ∃ u : K, u ^ M = 1 ∧
          ∀ a : L.carrier.val.obj (op objX),
            L.carrier.val.map t.op a = ((Scheme.ΓSpecIso (.of K)).inv.hom u) • a := by
  classical
  let C := ξ.of.obj.curve
  let f := C.total.fromSpecResidueField hE.1.genericPoint
  let ν := f.fromNormalization
  let p := C.marking i (IsLocalRing.closedPoint K)
  let objX : (markedCurveStack.{u} n).CoGrothendieck := ⟨Spec (.of K), x⟩
  let sectionsX : ModuleCat.{u} (CommRingCat.of K) :=
    (ModuleCat.restrictScalars (Scheme.ΓSpecIso (.of K)).inv.hom).obj
      (L.carrier.val.obj (op objX))
  obtain ⟨M, hM, hfixM⟩ :=
    stableMap_markedComponent_fromSpecStalk_fixed_pow sY k n ξ hstab i hE hpE
  obtain ⟨hrank, eRep, heRep⟩ := (isPrestableMarkedCotangentRepresentation_iff i hG hS).mp hL
  -- Step 1: Exhibit a 1-element `K`-basis `v0` of `L.carrier.val.obj (op objX)`.
  obtain ⟨_, eEval, -, -, -⟩ := stackFiniteLocallyFree_pullback_trans L
  have hrank1 : (L.pullback objX).rank (IsLocalRing.closedPoint K) = 1 :=
    hrank objX (IsLocalRing.closedPoint K)
  obtain ⟨ι, hFinι, hcardι, V, hVmem, sFrame, hbij⟩ :=
    (L.pullback objX).exists_bijective_linearCombination (IsLocalRing.closedPoint K)
  have hcard1 : Fintype.card ι = 1 := hcardι.trans hrank1
  obtain ⟨ι0, hι0⟩ := Fintype.card_eq_one_iff.mp hcard1
  have hSpec_pt : ∀ z : Spec (.of K), z = IsLocalRing.closedPoint K := fun z => by
    apply PrimeSpectrum.ext
    have hbot1 : z.asIdeal = ⊥ := Ideal.eq_bot_of_prime z.asIdeal
    have hbot2 : (IsLocalRing.closedPoint K).asIdeal = ⊥ :=
      Ideal.eq_bot_of_prime (IsLocalRing.closedPoint K).asIdeal
    exact hbot1.trans hbot2.symm
  have hVtop : V = ⊤ := by
    apply TopologicalSpace.Opens.ext
    ext z
    simp only [TopologicalSpace.Opens.coe_top, Set.mem_univ, iff_true]
    rw [hSpec_pt z]
    exact hVmem
  have hbijTop := hbij ⊤ (eqToHom hVtop.symm)
  let w0 : Γ((L.pullback objX).obj, ⊤) :=
    (L.pullback objX).obj.presheaf.map (eqToHom hVtop.symm).op (sFrame ι0)
  let v0 : L.carrier.val.obj (op objX) := (eEval objX).inv w0
  have hv0_ne : v0 ≠ 0 := by
    intro hv0
    have hw0 : w0 = 0 := by
      have h1 : (eEval objX).hom ((eEval objX).inv w0) = w0 := by
        change ((eEval objX).inv ≫ (eEval objX).hom) w0 = w0
        rw [Iso.inv_hom_id]; rfl
      rw [← h1]
      exact (congrArg (fun z => (eEval objX).hom z) hv0).trans (map_zero _)
    have hlin1 : Fintype.linearCombination Γ(Spec (.of K), ⊤)
        (fun j => (L.pullback objX).obj.presheaf.map (eqToHom hVtop.symm).op (sFrame j))
        (fun _ => 1) =
      Fintype.linearCombination Γ(Spec (.of K), ⊤)
        (fun j => (L.pullback objX).obj.presheaf.map (eqToHom hVtop.symm).op (sFrame j))
        (fun _ => 0) := by
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
        Finset.sum_eq_single ι0 (fun b _ hb => absurd (hι0 b) hb)
          (fun h => absurd (Finset.mem_univ ι0) h),
        Finset.sum_eq_single ι0 (fun b _ hb => absurd (hι0 b) hb)
          (fun h => absurd (Finset.mem_univ ι0) h)]
      change (1 : Γ(Spec (.of K), ⊤)) • w0 = (0 : Γ(Spec (.of K), ⊤)) • w0
      rw [hw0, smul_zero, smul_zero]
    have heq := congrFun (hbijTop.1 hlin1) ι0
    have h10 : (1 : K) = 0 := by
      have h := congrArg (Scheme.ΓSpecIso (.of K)).hom.hom heq
      simp at h
    exact one_ne_zero h10
  have hv0_span : ∀ a : L.carrier.val.obj (op objX),
      ∃ c : K, a = ((Scheme.ΓSpecIso (.of K)).inv.hom c) • v0 := by
    intro a
    obtain ⟨g, hg⟩ := hbijTop.2 ((eEval objX).hom a)
    have hsum : (eEval objX).hom a = g ι0 • w0 := by
      rw [← hg, Fintype.linearCombination_apply,
        Finset.sum_eq_single ι0 (fun b _ hb => absurd (hι0 b) hb)
          (fun h => absurd (Finset.mem_univ ι0) h)]
    refine ⟨(Scheme.ΓSpecIso (.of K)).hom.hom (g ι0), ?_⟩
    have hg_eq : (Scheme.ΓSpecIso (.of K)).inv.hom ((Scheme.ΓSpecIso (.of K)).hom.hom (g ι0)) =
        g ι0 := by
      change ((Scheme.ΓSpecIso (.of K)).hom ≫ (Scheme.ΓSpecIso (.of K)).inv).hom (g ι0) = g ι0
      rw [Iso.hom_inv_id]; rfl
    rw [hg_eq]
    have hinv_hom : (eEval objX).inv ((eEval objX).hom a) = a := by
      change ((eEval objX).hom ≫ (eEval objX).inv) a = a
      rw [Iso.hom_inv_id]; rfl
    rw [← hinv_hom, hsum, map_smul]
  -- Step 2: Fix an automorphism `t : objX ⟶ objX` over `𝟙 (Spec K)` preserving `ν ≫ ξ.map`.
  refine ⟨M, hM, ?_⟩
  intro t ht hmap
  let arrow := (MarkedCurveSections.familyHom t.fiber).left.hom ≫
    Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
      (AlgSpace.ofScheme.map t.base).hom
  -- Show `L.carrier.val.map t.op` is a `K`-linear endomorphism of `sectionsX`.
  have hstruct_id : ((TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf (markedCurveStack.{u} n) hG)).obj.map t.op).hom =
      RingHom.id _ := by
    ext r
    change (t.base.appTop).hom r = r
    rw [ht]
    simp
  let T_L : sectionsX ⟶ sectionsX :=
    ModuleCat.ofHom (R := CommRingCat.of K) (X := sectionsX) (Y := sectionsX)
      { toFun := fun (a : sectionsX) => (L.carrier.val.map t.op a : sectionsX)
        map_add' := fun a b =>
          (L.carrier.val.map t.op).hom.map_add (a : L.carrier.val.obj (op objX))
            (b : L.carrier.val.obj (op objX))
        map_smul' := fun c a => by
          simp only [RingHom.id_apply]
          rw [ModuleCat.restrictScalars.smul_def, ModuleCat.restrictScalars.smul_def]
          have hs := (L.carrier.val.map t.op).hom.map_smul
            ((Scheme.ΓSpecIso (.of K)).inv.hom c) (a : L.carrier.val.obj (op objX))
          rw [ModuleCat.restrictScalars.smul_def] at hs
          exact hs.trans (congrArg (· • _) (RingHom.congr_fun hstruct_id _)) }
  let v0s : sectionsX := v0
  obtain ⟨u, hu_v0⟩ := hv0_span (T_L v0s)
  have hu_all : ∀ a : L.carrier.val.obj (op objX),
      L.carrier.val.map t.op a = ((Scheme.ΓSpecIso (.of K)).inv.hom u) • a := by
    intro a
    obtain ⟨c, rfl⟩ := hv0_span a
    have h1 : T_L (c • v0s) = c • T_L v0s := map_smul T_L.hom c v0s
    have h2 : T_L v0s = u • v0s := hu_v0
    have h3 : T_L (c • v0s) = u • (c • v0s) := by
      rw [h1, h2, smul_comm]
    exact h3
  let Tpow : ℕ → (sectionsX ⟶ sectionsX) := fun m =>
    Nat.recOn m (𝟙 sectionsX) (fun _ prev => T_L ≫ prev)
  have hTpow_apply : ∀ m (a : sectionsX), Tpow m a = (u ^ m) • a := by
    intro m
    induction m with
    | zero => intro a; simp [Tpow]
    | succ m ih =>
      intro a
      change Tpow m (T_L a) = (u ^ (m + 1)) • a
      rw [ih (T_L a)]
      have hTa : T_L a = u • a := by
        change L.carrier.val.map t.op a = ((Scheme.ΓSpecIso (.of K)).inv.hom u) • a
        exact hu_all a
      rw [hTa, smul_smul, pow_succ]
  -- Step 3: Lift `arrow` along `e` and Yoneda to a scheme automorphism `φ : Aut C.total`.
  let tIso : MarkedCurveSections.familyOf x ≅
      MarkedCurveSections.familyOf
        (((markedCurveStack.{u} n).map t.base.op.toLoc).toFunctor.obj x) :=
    ((ShrinkHoms.inverse _).map t.fiber).hom.iso
  have htIso_hom : tIso.hom.1.left.hom = (MarkedCurveSections.familyHom t.fiber).left.hom := rfl
  have hbase_id : (AlgSpace.ofScheme.map t.base).hom =
      𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj := by
    rw [ht, CategoryTheory.Functor.map_id]; rfl
  have hiso_base : IsIso (AlgSpace.ofScheme.map t.base).hom := by
    rw [hbase_id]; exact IsIso.id _
  have hiso_fst : IsIso (Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
      (AlgSpace.ofScheme.map t.base).hom) := inferInstance
  have hiso_tIso : IsIso (MarkedCurveSections.familyHom t.fiber).left.hom := by
    refine ⟨⟨tIso.inv.1.left.hom, ?_, ?_⟩⟩
    · rw [← htIso_hom, ← MarkedCurveFamily.comp_left_hom, tIso.hom_inv_id,
        MarkedCurveFamily.id_left_hom]
    · rw [← htIso_hom, ← MarkedCurveFamily.comp_left_hom, tIso.inv_hom_id,
        MarkedCurveFamily.id_left_hom]
  have hiso_arrow : IsIso arrow := by
    dsimp only [arrow]
    infer_instance
  have hiso_ehom : IsIso e.hom.1.left.hom := by
    refine ⟨⟨e.inv.1.left.hom, ?_, ?_⟩⟩
    · rw [← MarkedCurveFamily.comp_left_hom, e.hom_inv_id, MarkedCurveFamily.id_left_hom]
    · rw [← MarkedCurveFamily.comp_left_hom, e.inv_hom_id, MarkedCurveFamily.id_left_hom]
  have hiso_einv : IsIso e.inv.1.left.hom := by
    refine ⟨⟨e.hom.1.left.hom, ?_, ?_⟩⟩
    · rw [← MarkedCurveFamily.comp_left_hom, e.inv_hom_id, MarkedCurveFamily.id_left_hom]
    · rw [← MarkedCurveFamily.comp_left_hom, e.hom_inv_id, MarkedCurveFamily.id_left_hom]
  let conjIso : yoneda.obj C.total ≅ yoneda.obj C.total :=
    asIso (e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom)
  let yFF := CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (yoneda (C := Scheme.{u}))
  let φ : Aut C.total := Aut.of (yFF.preimageIso conjIso)
  have hφ_yoneda : yoneda.map φ.asIso.hom = e.hom.1.left.hom ≫ arrow ≫ e.inv.1.left.hom := by
    change yoneda.map (yFF.preimage conjIso.hom) = conjIso.hom
    exact yFF.map_preimage conjIso.hom
  have he_hom_base : e.hom.1.left.hom ≫ (MarkedCurveSections.familyOf x).space.hom.hom =
      yoneda.map C.toBase :=
    congrArg InducedCategory.Hom.hom (Over.w e.hom.1)
  have he_inv_base : e.inv.1.left.hom ≫ yoneda.map C.toBase =
      (MarkedCurveSections.familyOf x).space.hom.hom :=
    congrArg InducedCategory.Hom.hom (Over.w e.inv.1)
  have harrow_base : arrow ≫ (MarkedCurveSections.familyOf x).space.hom.hom =
      (MarkedCurveSections.familyOf x).space.hom.hom := by
    calc arrow ≫ (MarkedCurveSections.familyOf x).space.hom.hom
        = (MarkedCurveSections.familyHom t.fiber).left.hom ≫
            (Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
              (AlgSpace.ofScheme.map t.base).hom ≫
              (MarkedCurveSections.familyOf x).space.hom.hom) := by
          simp [arrow, Category.assoc]
      _ = (MarkedCurveSections.familyHom t.fiber).left.hom ≫
            (Limits.pullback.snd (MarkedCurveSections.familyOf x).space.hom.hom
              (AlgSpace.ofScheme.map t.base).hom ≫
              (AlgSpace.ofScheme.map t.base).hom) := by
          rw [Limits.pullback.condition]
      _ = (MarkedCurveSections.familyHom t.fiber).left.hom ≫
            Limits.pullback.snd (MarkedCurveSections.familyOf x).space.hom.hom
              (AlgSpace.ofScheme.map t.base).hom := by
          congr 1
          exact (congrArg (Limits.pullback.snd _ _ ≫ ·) hbase_id).trans (Category.comp_id _)
      _ = (MarkedCurveSections.familyOf x).space.hom.hom :=
          congrArg InducedCategory.Hom.hom (Over.w tIso.hom.1)
  have hbase : φ.asIso.hom ≫ C.toBase = C.toBase := by
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_comp, hφ_yoneda, Category.assoc, Category.assoc, he_inv_base,
      harrow_base, he_hom_base]
  have hmark : ∀ j : Fin n, C.marking j ≫ φ.asIso.hom = C.marking j := by
    intro j
    apply yoneda.map_injective
    have he_hom_mark : yoneda.map (C.marking j) ≫ e.hom.1.left.hom =
        ((MarkedCurveSections.familyOf x).marking j).hom :=
      congrArg InducedCategory.Hom.hom (e.hom.2 j)
    have he_inv_mark : ((MarkedCurveSections.familyOf x).marking j).hom ≫ e.inv.1.left.hom =
        yoneda.map (C.marking j) :=
      congrArg InducedCategory.Hom.hom (e.inv.2 j)
    have ht_mark : ((MarkedCurveSections.familyOf x).marking j).hom ≫
        (MarkedCurveSections.familyHom t.fiber).left.hom =
        ((MarkedCurveSections.familyOf
          (((markedCurveStack.{u} n).map t.base.op.toLoc).toFunctor.obj x)).marking j).hom :=
      congrArg InducedCategory.Hom.hom (tIso.hom.2 j)
    have hpb_mark : ((MarkedCurveSections.familyOf
          (((markedCurveStack.{u} n).map t.base.op.toLoc).toFunctor.obj x)).marking j).hom ≫
        Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
          (AlgSpace.ofScheme.map t.base).hom =
        ((MarkedCurveSections.familyOf x).marking j).hom := by
      have hw : (AlgSpace.ofScheme.map t.base ≫ (MarkedCurveSections.familyOf x).marking j).hom ≫
            (MarkedCurveSections.familyOf x).space.hom.hom =
          𝟙 (AlgSpace.ofScheme.obj objX.base).obj ≫ (AlgSpace.ofScheme.map t.base).hom := by
        have hcomp : ((MarkedCurveSections.familyOf x).marking j).hom ≫
            (MarkedCurveSections.familyOf x).space.hom.hom =
            𝟙 (AlgSpace.ofScheme.obj (Spec (.of K))).obj :=
          congrArg InducedCategory.Hom.hom
            ((MarkedCurveSections.familyOf x).marking_comp_hom j)
        change ((AlgSpace.ofScheme.map t.base).hom ≫
            ((MarkedCurveSections.familyOf x).marking j).hom) ≫
            (MarkedCurveSections.familyOf x).space.hom.hom = _
        rw [Category.assoc, hcomp, Category.comp_id, Category.id_comp]
      have h1 := Limits.pullback.lift_fst
        (AlgSpace.ofScheme.map t.base ≫ (MarkedCurveSections.familyOf x).marking j).hom
        (𝟙 (AlgSpace.ofScheme.obj objX.base).obj) hw
      change Limits.pullback.lift
            (AlgSpace.ofScheme.map t.base ≫ (MarkedCurveSections.familyOf x).marking j).hom
            (𝟙 (AlgSpace.ofScheme.obj objX.base).obj) hw ≫
          Limits.pullback.fst (MarkedCurveSections.familyOf x).space.hom.hom
            (AlgSpace.ofScheme.map t.base).hom = _
      rw [h1]
      change (AlgSpace.ofScheme.map t.base).hom ≫
          ((MarkedCurveSections.familyOf x).marking j).hom = _
      rw [hbase_id, Category.id_comp]
    rw [CategoryTheory.Functor.map_comp, hφ_yoneda, ← Category.assoc, he_hom_mark, ← Category.assoc]
    dsimp only [arrow]
    rw [← Category.assoc, ht_mark, hpb_mark, he_inv_mark]
  have hmapφ : ν ≫ φ.asIso.hom ≫ ξ.of.obj.map = ν ≫ ξ.of.obj.map := by
    apply yoneda.map_injective
    rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, hφ_yoneda]
    simpa only [arrow, Category.assoc] using hmap
  obtain ⟨-, -, hlocal_fix⟩ := hfixM φ hbase hmark hmapφ
  -- Step 4: Evaluate `eRep` at `N = sectionsX` and iterate `heRep` `M` times.
  let : Module (MulOpposite (CommRingCat.of K)) sectionsX :=
    Module.compHom sectionsX (RingEquiv.toOpposite (CommRingCat.of K)).symm.toRingHom
  let : IsCentralScalar (CommRingCat.of K) sectionsX := ⟨fun _ _ => rfl⟩
  let Rthick : CommRingCat.{u} := CommRingCat.of (TrivSqZeroExt (CommRingCat.of K) sectionsX)
  let : IsLocalRing Rthick := Stacks.Deformation.Artin.isLocalRing_trivSqZeroExt K sectionsX
  let thick : Scheme.{u} := Spec Rthick
  let zero : Spec (.of K) ⟶ thick :=
    Spec.map (CommRingCat.ofHom
      (TrivSqZeroExt.fstHom (CommRingCat.of K) (CommRingCat.of K) sectionsX).toRingHom)
  let wLift := eRep (CommRingCat.of K) x sectionsX (𝟙 sectionsX)
  let v : thick ⟶ C.total := e.inv.1.left.hom.app (op thick) wLift.val
  have he_hom_inv : ∀ y : (MarkedCurveSections.familyOf x).space.left.obj.obj (op thick),
      e.hom.1.left.hom.app (op thick) (e.inv.1.left.hom.app (op thick) y) = y := fun y => by
    have hcomp : e.inv.1.left.hom ≫ e.hom.1.left.hom = 𝟙 _ := by
      rw [← MarkedCurveFamily.comp_left_hom, e.inv_hom_id, MarkedCurveFamily.id_left_hom]
    exact congrArg (fun η => η.app (op thick) y) hcomp
  have hv_zero : zero ≫ v = C.marking i := by
    have hnat := congrArg (fun f => f wLift.val) (e.inv.1.left.hom.naturality zero.op).symm
    have hnat' : zero ≫ v =
        e.inv.1.left.hom.app (op (Spec (.of K)))
          ((MarkedCurveSections.familyOf x).space.left.obj.map zero.op wLift.val) := hnat
    rw [hnat', wLift.property.2]
    have hmark_i : ((MarkedCurveSections.familyOf x).marking i).hom ≫ e.inv.1.left.hom =
        yoneda.map (C.marking i) := congrArg InducedCategory.Hom.hom (e.inv.2 i)
    have h1 := congrArg (fun η => η.app (op (Spec (.of K))) (𝟙 (Spec (.of K)))) hmark_i
    simpa [Category.id_comp] using h1
  have hzero_pt : zero (IsLocalRing.closedPoint K) = IsLocalRing.closedPoint Rthick := by
    apply PrimeSpectrum.ext
    ext a
    have hnilp : ∀ z : TrivSqZeroExt K sectionsX, z.fst = 0 → z * z = 0 := fun z hz => by
      ext
      · simp [hz]
      · simp [hz]
    have hmem_prime : ∀ (P : PrimeSpectrum Rthick) (z : TrivSqZeroExt K sectionsX),
        z ∈ P.asIdeal ↔ z.fst = 0 := fun P z => by
      constructor
      · intro hz
        by_contra hne
        have hu : IsUnit z := TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (isUnit_iff_ne_zero.mpr hne)
        exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal hz hu)
      · intro hz
        have hsq : z * z ∈ P.asIdeal := by rw [hnilp z hz]; exact P.asIdeal.zero_mem
        exact (P.isPrime.mul_mem_iff_mem_or_mem.mp hsq).elim id id
    rw [hmem_prime (zero (IsLocalRing.closedPoint K)) a,
      hmem_prime (IsLocalRing.closedPoint Rthick) a]
  have hv_pt : v (IsLocalRing.closedPoint Rthick) = p := by
    rw [← hzero_pt]
    change (zero ≫ v) (IsLocalRing.closedPoint K) = p
    rw [hv_zero]
  have hv_fix : v ≫ (φ ^ M).asIso.hom = v := hlocal_fix Rthick v hv_pt
  have hstep : ∀ ω : sectionsX ⟶ sectionsX,
      arrow.app (op thick) (eRep (CommRingCat.of K) x sectionsX ω).val =
        (eRep (CommRingCat.of K) x sectionsX (T_L ≫ ω)).val := by
    intro ω
    have h := heRep (𝟙 (CommRingCat.of K)) x x t (ht.trans (Spec.map_id _).symm)
      sectionsX sectionsX (RingHom.id _) (fun _ => rfl) (fun _ => rfl)
      (T_L ≫ ω) ω (fun _ => rfl)
    have hgid : Spec.map (CommRingCat.ofHom (RingHom.id (TrivSqZeroExt (CommRingCat.of K) sectionsX))) =
        𝟙 thick := Spec.map_id _
    rw [hgid, op_id, CategoryTheory.Functor.map_id] at h
    exact h
  have hind : ∀ m : ℕ,
      (eRep (CommRingCat.of K) x sectionsX (Tpow m)).val =
        e.hom.1.left.hom.app (op thick) (v ≫ (φ ^ m).asIso.hom) := by
    intro m
    induction m with
    | zero =>
      change wLift.val = e.hom.1.left.hom.app (op thick) (v ≫ 𝟙 C.total)
      rw [Category.comp_id]
      exact (he_hom_inv wLift.val).symm
    | succ m ih =>
      change (eRep (CommRingCat.of K) x sectionsX (T_L ≫ Tpow m)).val =
        e.hom.1.left.hom.app (op thick) (v ≫ (φ ^ (m + 1)).asIso.hom)
      rw [← hstep (Tpow m), ih]
      have hconj : e.hom.1.left.hom ≫ arrow = yoneda.map φ.asIso.hom ≫ e.hom.1.left.hom := by
        rw [hφ_yoneda, Category.assoc, Category.assoc]
        have hcancel : e.inv.1.left.hom ≫ e.hom.1.left.hom = 𝟙 _ := by
          rw [← MarkedCurveFamily.comp_left_hom, e.inv_hom_id, MarkedCurveFamily.id_left_hom]
        rw [hcancel, Category.comp_id]
      have happ := congrArg (fun η => η.app (op thick) (v ≫ (φ ^ m).asIso.hom)) hconj
      have hpow : (φ ^ (m + 1)).asIso.hom = (φ ^ m).asIso.hom ≫ φ.asIso.hom := by
        rw [pow_succ']
        rfl
      rw [hpow, ← Category.assoc]
      exact happ
  have hTM_val : (eRep (CommRingCat.of K) x sectionsX (Tpow M)).val =
      (eRep (CommRingCat.of K) x sectionsX (𝟙 sectionsX)).val := by
    rw [hind M, hv_fix]
    exact he_hom_inv wLift.val
  have hTM : Tpow M = 𝟙 sectionsX :=
    (eRep (CommRingCat.of K) x sectionsX).injective (Subtype.ext hTM_val)
  have huM : u ^ M = 1 := by
    have hv0_eq : Tpow M v0s = v0s := by
      rw [hTM]; rfl
    rw [hTpow_apply M v0s] at hv0_eq
    have hsub : (u ^ M - 1) • v0s = 0 := by
      rw [sub_smul, one_smul, hv0_eq, sub_self]
    rcases smul_eq_zero.mp hsub with h0 | hv0_zero
    · exact sub_eq_zero.mp h0
    · exact absurd hv0_zero hv0_ne
  exact ⟨u, huM, hu_all⟩

end

end HodgeAtoms.Stack
