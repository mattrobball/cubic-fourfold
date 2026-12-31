module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.genus_zero_node_edge_count_eq_components_sub_one
import TauCeti.AlgebraicGeometry.Curves.Normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
import Mathlib.Combinatorics.Graph.Subgraph
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.RiemannRoch.Finiteness

public section

open CategoryTheory AlgebraicGeometry Limits Opposite

namespace HodgeAtoms

/-- On a reducible genus-zero 2-marked prestable map over an algebraically closed ℂ-field with at
most one non-contracted component and ≥ 3 special points on every contracted component, some
contracted component carries both markings. -/
@[blueprint "degree_one_stable_map_field_irreducible_reducible_marks"]
theorem reducibleGenusZeroTwoMarks
    (Ω : Type) [Field Ω] [Algebra ℂ Ω] [IsAlgClosed Ω]
    {W : Scheme.{0}} {q : W ⟶ Spec (CommRingCat.of Ω)}
    (FΩ : TauCeti.AlgebraicGeometry.PrestableMap q 2)
    [IsReduced FΩ.curve.total] [ConnectedSpace FΩ.curve.total]
    (hDimD : ∀ Z ∈ irreducibleComponents FΩ.curve.total,
      topologicalKrullDim {x : FΩ.curve.total // x ∈ Z} = 1)
    (hCompletedD : ∀ (x : FΩ.curve.total), IsClosed ({x} : Set FΩ.curve.total) →
      ∀ [_hPrime : (FΩ.curve.toBase x).asIdeal.IsPrime]
        [A : Algebra Ω (FΩ.curve.total.presheaf.stalk x)],
      A = RingHom.toAlgebra ((FΩ.curve.toBase.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of Ω) (FΩ.curve.toBase x)).inv.hom.comp
          (algebraMap Ω (Localization.AtPrime (FΩ.curve.toBase x).asIdeal)))) →
      (Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x)) (PowerSeries Ω)) ∨
        Nonempty (AlgEquiv Ω
          (AdicCompletion (IsLocalRing.maximalIdeal (FΩ.curve.total.presheaf.stalk x))
            (FΩ.curve.total.presheaf.stalk x))
          (MvPowerSeries (Fin 2) Ω ⧸
            Ideal.span
              ({MvPowerSeries.X (σ := Fin 2) (R := Ω) 0 *
                MvPowerSeries.X (σ := Fin 2) (R := Ω) 1} :
                Set (MvPowerSeries (Fin 2) Ω))))))
    (hH1 : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology
      (SheafOfModules.unit FΩ.curve.total.ringCatSheaf) 1))
    (hStab : ∀ (E : Set FΩ.curve.total) (hE : FΩ.IsContractedComponent E),
      3 ≤ specialPointCount FΩ.curve hE.mem_irreducibleComponents.1.genericPoint)
    (s : Finset (TopologicalSpace.Closeds FΩ.curve.total))
    (hs_mem : ∀ E : TopologicalSpace.Closeds FΩ.curve.total,
      E ∈ s ↔ (E : Set FΩ.curve.total) ∈ irreducibleComponents FΩ.curve.total)
    (E₀ : TopologicalSpace.Closeds FΩ.curve.total) (hE₀s : E₀ ∈ s)
    (hE₀rest : ∀ E ∈ s, E ≠ E₀ → FΩ.IsContractedComponent (E : Set FΩ.curve.total))
    (hcard2 : 2 ≤ s.card) :
    ∃ E₁ ∈ s, FΩ.IsContractedComponent (E₁ : Set FΩ.curve.total) ∧
      ∀ j : Fin 2, FΩ.curve.marking j default ∈ (E₁ : Set FΩ.curve.total) := by
  classical
  let D : Scheme.{0} := FΩ.curve.total
  let ρ : D ⟶ Spec (CommRingCat.of Ω) := FΩ.curve.toBase
  let _ : D.Over (Spec (CommRingCat.of Ω)) := ⟨ρ⟩
  have hProperρ : IsProper (D ↘ Spec (CommRingCat.of Ω)) := by
    change IsProper ρ
    infer_instance
  have : Nonempty D := ρ.surjective.nonempty
  have : IsLocallyNoetherian (Spec (CommRingCat.of Ω)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of Ω)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian D := {}
  have hD_pure : TauCeti.IsPureDimensional 1 D :=
    TauCeti.isPureDimensional_iff.mpr hDimD
  have hpa : arithmeticGenus Ω D (pure_dimension_one_bound D hD_pure) = 0 :=
    (arithmetic_genus_formula Ω D hD_pure).2.2.mpr hH1
  let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» Ω D ρ
  let G := dualGraph Ω D ρ hDimD hCompletedD
  letI : CharZero Ω :=
    charZero_of_injective_algebraMap (RingHom.injective (algebraMap ℂ Ω))
  have hCardEdge : Nat.card G.edgeSet + 1 = Nat.card G.vertexSet :=
    genusZeroNodeEdgeCountEqComponentsSubOne Ω D hD_pure hDimD hCompletedD hpa
  have hDualConn := dualGraphConnected Ω D ρ inferInstance isConnected_univ hDimD hCompletedD
  have : Finite (irreducibleComponents D) := Finite.of_finite_univ hDualConn.1
  have : Finite Q := Finite.of_finite_univ hDualConn.2.1
  let _ : Fintype (irreducibleComponents D) := Fintype.ofFinite _
  let _ : Fintype Q := Fintype.ofFinite _
  have hs_card_eq : s.card = Fintype.card (irreducibleComponents D) := by
    let eS : s ≃ irreducibleComponents D :=
      { toFun := fun E => ⟨E.1.1, (hs_mem E.1).mp E.2⟩
        invFun := fun Z => ⟨⟨Z.1, isClosed_of_mem_irreducibleComponents Z.1 Z.2⟩,
          (hs_mem _).mpr Z.2⟩
        left_inv := fun E => by ext; rfl
        right_inv := fun Z => by ext; rfl }
    rw [← Fintype.card_coe s]
    exact Fintype.card_congr eS
  have hQ_card : Fintype.card Q + 1 = s.card := by
    have hV : Nat.card G.vertexSet = Fintype.card (irreducibleComponents D) := by
      have hv : G.vertexSet = Set.univ := rfl
      rw [hv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    have hE : Nat.card G.edgeSet = Fintype.card Q := by
      have he : G.edgeSet = Set.univ := rfl
      rw [he, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [hV, hE, ← hs_card_eq] at hCardEdge
    exact hCardEdge
  have hgeom :=
    HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry
      Ω D ρ hDimD hCompletedD
  rcases hgeom with ⟨hQfin, _, hQcompl, hqc, hqs, hN, hfin, hsurj, hbij, hiso, hopen, _, _, _, _, _, hcomp_uniq⟩
  let gN := Limits.Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  have : QuasiCompact gN := hqc
  have : QuasiSeparated gN := hqs
  have : IsNoetherian gN.normalization := hN
  have : IsFinite gN.fromNormalization := hfin
  let N := gN.normalization
  let ν : N ⟶ D := gN.fromNormalization
  -- Helper: ν is injective over ρ.smoothLocus.
  have hν_inj_smooth : ∀ y₁ y₂ : N, ν y₁ = ν y₂ → ν y₁ ∈ ρ.smoothLocus → y₁ = y₂ := by
    intro y₁ y₂ hEq hsm
    let eSm := asIso (morphismRestrict ν ρ.smoothLocus)
    have hinj : Function.Injective eSm.hom := by
      intro a b hab
      have ha : (eSm.hom ≫ eSm.inv) a = a := by rw [eSm.hom_inv_id]; rfl
      have hb : (eSm.hom ≫ eSm.inv) b = b := by rw [eSm.hom_inv_id]; rfl
      change eSm.inv (eSm.hom a) = a at ha
      change eSm.inv (eSm.hom b) = b at hb
      rw [← ha, ← hb, hab]
    have hval : ∀ z (hz : z ∈ ν ⁻¹ᵁ ρ.smoothLocus), (eSm.hom ⟨z, hz⟩ : ρ.smoothLocus.toScheme).1 = ν z := by
      intro z hz
      exact congrArg (fun (φ : (ν ⁻¹ᵁ ρ.smoothLocus).toScheme ⟶ D) => φ ⟨z, hz⟩)
        (morphismRestrict_ι ν ρ.smoothLocus)
    have hy₁ : y₁ ∈ ν ⁻¹ᵁ ρ.smoothLocus := hsm
    have hy₂ : y₂ ∈ ν ⁻¹ᵁ ρ.smoothLocus := show ν y₂ ∈ ρ.smoothLocus from hEq ▸ hsm
    exact congrArg Subtype.val
      (hinj (a₁ := ⟨y₁, hy₁⟩) (a₂ := ⟨y₂, hy₂⟩) (Subtype.ext (by rw [hval y₁ hy₁, hval y₂ hy₂, hEq])))
  have hPointToComp : ∀ y : N, ∃! E : TopologicalSpace.Closeds D,
      E ∈ s ∧ ∃ C ∈ irreducibleComponents N, y ∈ C ∧ (E : Set D) = closure (ν '' C) := by
    intro y
    obtain ⟨Y, ⟨hY, C, hC, hyC, hYeq⟩, huniq⟩ := hcomp_uniq y
    let Yc : TopologicalSpace.Closeds D := ⟨Y, isClosed_of_mem_irreducibleComponents Y hY⟩
    refine ⟨Yc, ⟨(hs_mem Yc).mpr hY, C, hC, hyC, hYeq⟩, ?_⟩
    rintro E' ⟨hE's, C', hC', hyC', hE'eq⟩
    apply TopologicalSpace.Closeds.ext
    exact huniq E'.1 ⟨(hs_mem E').mp hE's, C', hC', hyC', hE'eq⟩
  have hTwoBr := two_branches_and_residue_maps Ω D ρ
  let branchType := Σ q : Q,
    «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch»
      gN q.1
  let _ : ∀ q : Q, Fintype
      («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch»
        gN q.1) := fun q => Fintype.ofEquiv (Fin 2) (hTwoBr q).2.1.some
  have hBrCard : Fintype.card branchType = 2 * Fintype.card Q := by
    rw [Fintype.card_sigma]
    have h2 : ∀ q : Q, Fintype.card
        («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch»
          gN q.1) = 2 := fun q => by
      rw [Fintype.card_congr (hTwoBr q).2.1.some.symm, Fintype.card_fin]
    simp [h2, mul_comm]
  let branchComp : branchType → TopologicalSpace.Closeds D :=
    fun b => (hPointToComp b.2.1).choose
  have hbranchComp_mem : ∀ b : branchType, branchComp b ∈ s :=
    fun b => (hPointToComp b.2.1).choose_spec.1.1
  let nodeCount : TopologicalSpace.Closeds D → ℕ :=
    fun E => (Finset.univ.filter fun b : branchType => branchComp b = E).card
  let markCount : TopologicalSpace.Closeds D → ℕ :=
    fun E => (Finset.univ.filter fun j : Fin 2 => FΩ.curve.marking j default ∈ (E : Set D)).card
  have h_sum_node : ∑ E ∈ s, nodeCount E = 2 * Fintype.card Q := by
    rw [← hBrCard]
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset branchType)) (t := s)
      (f := branchComp) (fun b _ => hbranchComp_mem b)
    simpa [nodeCount] using this.symm
  have h_node_E0 : 1 ≤ nodeCount E₀ := by
    have hne_ex : ∃ E' ∈ s, E' ≠ E₀ := by
      have h1 : 0 < (s.erase E₀).card := by
        rw [Finset.card_erase_of_mem hE₀s]
        omega
      obtain ⟨E', hE'⟩ := Finset.card_pos.mp h1
      exact ⟨E', Finset.mem_of_mem_erase hE', (Finset.mem_erase.mp hE').1⟩
    obtain ⟨E', hE's, hE'ne⟩ := hne_ex
    let v₀ : irreducibleComponents D := ⟨E₀.1, (hs_mem E₀).mp hE₀s⟩
    let v' : irreducibleComponents D := ⟨E'.1, (hs_mem E').mp hE's⟩
    have hv_ne : v₀ ≠ v' := fun h => hE'ne (TopologicalSpace.Closeds.ext (congrArg Subtype.val h).symm)
    have hstep_of_path : ∀ a b : irreducibleComponents D,
        Relation.ReflTransGen G.Adj a b → a ≠ b → ∃ w : irreducibleComponents D, G.Adj a w := by
      intro a b hpath
      induction hpath using Relation.ReflTransGen.head_induction_on with
      | refl => intro h; exact absurd rfl h
      | head hstep _ _ => intro _; exact ⟨_, hstep⟩
    obtain ⟨w, q, hlink⟩ := hstep_of_path v₀ v' (hDualConn.2.2.2 v₀ v') hv_ne
    have hinc := (dualGraph_isLink_iff Ω D ρ hDimD hCompletedD).mp hlink
    rcases hinc with ⟨b₀, _, _, Z₀, _, hZ₀, _, hb₀, _, hv₀eq, _⟩
    let br : branchType := ⟨q, b₀⟩
    have hbr_eq : branchComp br = E₀ :=
      ((hPointToComp br.2.1).choose_spec.2 E₀ ⟨hE₀s, Z₀, hZ₀, hb₀, hv₀eq⟩).symm
    exact Finset.card_pos.mpr ⟨br, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbr_eq⟩⟩
  have h_mark_uniq : ∀ j : Fin 2, ∃! E ∈ s, FΩ.curve.marking j default ∈ (E : Set D) := by
    intro j
    let x := FΩ.curve.marking j default
    have hxsm : x ∈ ρ.smoothLocus := FΩ.curve.range_marking_subset_smoothLocus j ⟨default, rfl⟩
    obtain ⟨y, hy⟩ := hsurj x
    obtain ⟨E, ⟨hEs, C, hC, hyC, hEeq⟩, huniq⟩ := hPointToComp y
    refine ⟨E, ⟨hEs, ?_⟩, ?_⟩
    · rw [hEeq]
      exact subset_closure ⟨y, hyC, hy⟩
    · rintro E' ⟨hE's, hxE'⟩
      have hE'irr := (hs_mem E').mp hE's
      obtain ⟨C', hC', hC'eq⟩ := hbij.2.2 hE'irr
      have hC'cl : ν '' C' = (E' : Set D) := by
        rw [← hC'eq]
        exact ((ν.isClosedMap _ (isClosed_of_mem_irreducibleComponents C' hC')).closure_eq).symm
      obtain ⟨y', hy'C', hy'x⟩ := hC'cl.symm ▸ hxE'
      have hyy' : y' = y := hν_inj_smooth y' y (hy'x.trans hy.symm) (hy'x.symm ▸ hxsm)
      subst hyy'
      exact huniq E' ⟨hE's, C', hC', hy'C', hC'eq.symm⟩
  have h_sum_mark : ∑ E ∈ s, markCount E = 2 := by
    let markComp : Fin 2 → TopologicalSpace.Closeds D := fun j => (h_mark_uniq j).choose
    have hmc_mem : ∀ j : Fin 2, markComp j ∈ s := fun j => (h_mark_uniq j).choose_spec.1.1
    have hmc_iff : ∀ E ∈ s, ∀ j : Fin 2,
        FΩ.curve.marking j default ∈ (E : Set D) ↔ markComp j = E := by
      intro E hEs j
      constructor
      · intro hmem; exact ((h_mark_uniq j).choose_spec.2 E ⟨hEs, hmem⟩).symm
      · rintro rfl; exact (h_mark_uniq j).choose_spec.1.2
    have hsum : ∑ E ∈ s, markCount E =
        ∑ E ∈ s, (Finset.univ.filter fun j : Fin 2 => markComp j = E).card := by
      refine Finset.sum_congr rfl fun E hEs => ?_
      refine congrArg Finset.card ?_
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmc_iff E hEs j
    rw [hsum]
    have := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin 2))) (t := s)
      (f := markComp) (fun j _ => hmc_mem j)
    simpa using this.symm
  have h_stab_le : ∀ E ∈ s, FΩ.IsContractedComponent (E : Set D) →
      3 ≤ nodeCount E + markCount E := by
    intro E hEs hEc
    have hEirr := (hs_mem E).mp hEs
    have h3 : 3 ≤ specialPointCount FΩ.curve hEirr.1.genericPoint := hStab E hEc
    let vE : irreducibleComponents D := ⟨E.1, hEirr⟩
    let Vrest := {w : irreducibleComponents D // w ≠ vE}
    let _ : Fintype Vrest := Fintype.ofFinite _
    let fam : irreducibleComponents D → Scheme.{0} :=
      fun w => Spec (D.residueField w.property.1.genericPoint)
    let X1 : Scheme.{0} := fam vE
    let X2 : Scheme.{0} := ∐ fun w : Vrest => fam w.1
    let Xall : Scheme.{0} := ∐ fam
    let iU : X1 ⟶ Xall := Limits.Sigma.ι fam vE
    let iV : X2 ⟶ Xall := Limits.Sigma.desc (fun w : Vrest => Limits.Sigma.ι fam w.1)
    have hColim : IsColimit (BinaryCofan.mk iU iV) :=
      BinaryCofan.isColimitMk
        (fun c => Limits.Sigma.desc fun w =>
          if h : w = vE then eqToHom (by subst h; rfl) ≫ c.inl
          else Limits.Sigma.ι (fun w' : Vrest => fam w'.1) ⟨w, h⟩ ≫ c.inr)
        (fun c => by
          change Limits.Sigma.ι fam vE ≫ _ = c.inl
          rw [Limits.Sigma.ι_comp_desc]
          simp)
        (fun c => by
          apply Limits.Sigma.hom_ext
          intro w
          change (Limits.Sigma.ι (fun w' : Vrest => fam w'.1) w ≫ iV) ≫ _ = _
          dsimp only [iV]
          rw [Limits.Sigma.ι_comp_desc, Limits.Sigma.ι_comp_desc]
          simp [w.2]
          rfl)
        (fun c m hm1 hm2 => by
          apply Limits.Sigma.hom_ext
          intro w
          rw [Limits.Sigma.ι_comp_desc]
          by_cases hw : w = vE
          · subst hw
            simpa [iU] using hm1
          · have h2 := congrArg (fun (φ : X2 ⟶ c.pt) =>
              Limits.Sigma.ι (fun w' : Vrest => fam w'.1) ⟨w, hw⟩ ≫ φ) hm2
            dsimp only [iV] at h2
            rw [← Category.assoc, Limits.Sigma.ι_comp_desc] at h2
            simpa [hw] using h2)
    have : CompactSpace X1 := inferInstance
    have : CompactSpace X2 := inferInstance
    have : CompactSpace Xall := inferInstance
    have : QuasiSeparatedSpace X1 := inferInstance
    have : QuasiSeparatedSpace X2 := inferInstance
    have : QuasiSeparatedSpace Xall := inferInstance
    have : QuasiCompact iU := (quasiCompact_iff_compactSpace iU).mpr inferInstance
    have : QuasiSeparated iU := inferInstance
    have : QuasiCompact iV := (quasiCompact_iff_compactSpace iV).mpr inferInstance
    have : QuasiSeparated iV := inferInstance
    let eNorm : (iU ≫ gN).normalization ⨿ (iV ≫ gN).normalization ≅ N :=
      Scheme.Hom.normalizationCoprodIso (f := gN) hColim
    have hiUgN : iU ≫ gN = D.fromSpecResidueField hEirr.1.genericPoint := by
      dsimp only [iU, gN]
      exact Limits.Sigma.ι_comp_desc _ vE
    -- Abstract over φ = iU ≫ gN to avoid dependent elimination issues.
    have hBound : ∀ (φ : X1 ⟶ D) [QuasiCompact φ] [QuasiSeparated φ]
        (hφ : φ = iU ≫ gN),
        {x : φ.normalization | φ.fromNormalization x ∉ ρ.smoothLocus ∨
          ∃ j : Fin 2, φ.fromNormalization x ∈ Set.range (FΩ.curve.marking j)}.ncard ≤
          nodeCount E + markCount E := by
      rintro φ _ _ rfl
      let ψE : (iU ≫ gN).normalization ⟶ N := coprod.inl ≫ eNorm.hom
      have hψE_comp : ψE ≫ ν = (iU ≫ gN).fromNormalization := by
        dsimp only [ψE, eNorm, ν, Scheme.Hom.normalizationCoprodIso]
        rw [Category.assoc, coprod.inl_desc_assoc, Scheme.Hom.normalizationDesc_comp]
      have hψE_open : AlgebraicGeometry.IsOpenImmersion ψE := inferInstance
      have hψE_inj : Function.Injective ψE := hψE_open.base_open.injective
      have hIrrFE : IrreducibleSpace (iU ≫ gN).normalization := by
        have hdom : DenseRange (iU ≫ gN).toNormalization :=
          (inferInstance : AlgebraicGeometry.IsDominant (iU ≫ gN).toNormalization).denseRange
        have hIrrSrc : IrreducibleSpace X1 := inferInstance
        refine @IrreducibleSpace.mk _ _ ⟨?_⟩ ⟨(iU ≫ gN).toNormalization default⟩
        rw [← hdom.closure_range]
        have hpre : IsPreirreducible (Set.range (iU ≫ gN).toNormalization) := by
          rw [← Set.image_univ]
          exact hIrrSrc.isPreirreducible_univ.image _ (iU ≫ gN).toNormalization.continuous.continuousOn
        exact hpre.closure
      have hRange_irr : IsIrreducible (Set.range ψE) := by
        rw [← Set.image_univ]
        exact (IrreducibleSpace.isIrreducible_univ _).image _ ψE.continuous.continuousOn
      obtain ⟨CE, hCE, hRange_sub⟩ :=
        exists_mem_irreducibleComponents_subset_of_isIrreducible _ hRange_irr
      have hCE_img : closure (ν '' CE) = (E : Set D) := by
        have hImgIrr : closure (ν '' CE) ∈ irreducibleComponents D := hbij.1 hCE
        have hE_le : (E : Set D) ⊆ closure (ν '' CE) := by
          have hη : hEirr.1.genericPoint ∈ ν '' CE := by
            refine ⟨ψE ((iU ≫ gN).toNormalization default), hRange_sub ⟨_, rfl⟩, ?_⟩
            have h1 : ν (ψE ((iU ≫ gN).toNormalization default)) =
                (iU ≫ gN).fromNormalization ((iU ≫ gN).toNormalization default) := by
              have := congrArg (fun (α : (iU ≫ gN).normalization ⟶ D) =>
                α ((iU ≫ gN).toNormalization default)) hψE_comp
              exact this
            have h2 : (iU ≫ gN).fromNormalization ((iU ≫ gN).toNormalization default) =
                (iU ≫ gN) default := by
              have := congrArg (fun (α : X1 ⟶ D) => α default)
                (iU ≫ gN).toNormalization_fromNormalization
              exact this
            rw [h1, h2, hiUgN]
            exact D.fromSpecResidueField_apply hEirr.1.genericPoint default
          have hclE : closure {hEirr.1.genericPoint} = (E : Set D) :=
            IsIrreducible.isGenericPoint_genericPoint hEirr.1 E.isClosed
          rw [← hclE]
          exact closure_minimal (Set.singleton_subset_iff.mpr (subset_closure hη)) isClosed_closure
        exact (hEirr.eq_of_le hImgIrr.1 hE_le).symm
      let Snode : Set (iU ≫ gN).normalization := {x | (iU ≫ gN).fromNormalization x ∉ ρ.smoothLocus}
      let Smark : Set (iU ≫ gN).normalization :=
        {x | ∃ j : Fin 2, (iU ≫ gN).fromNormalization x ∈ Set.range (FΩ.curve.marking j)}
      have hSnode_le : Snode.ncard ≤ nodeCount E := by
        let Bset : Finset branchType := Finset.univ.filter fun b : branchType => branchComp b = E
        have hcardB : (Bset : Set branchType).ncard = nodeCount E := Set.ncard_coe_finset Bset
        rw [← hcardB]
        have hmap : ∀ x : Snode, ∃ b : branchType, b ∈ Bset ∧ b.2.1 = ψE x.1 := by
          intro ⟨x, hx⟩
          have hνx : ν (ψE x) = (iU ≫ gN).fromNormalization x :=
            congrArg (fun (α : (iU ≫ gN).normalization ⟶ D) => α x) hψE_comp
          have hmemQ : (iU ≫ gN).fromNormalization x ∈ Set.range (fun q : Q => (q.1 : D)) := by
            have : (iU ≫ gN).fromNormalization x ∈ (ρ.smoothLocus : Set D)ᶜ := hx
            rwa [← hQcompl, compl_compl] at this
          obtain ⟨q, hq⟩ := hmemQ
          let br : branchType := ⟨q, ⟨ψE x, hνx.trans hq.symm⟩⟩
          refine ⟨br, ?_, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          exact ((hPointToComp br.2.1).choose_spec.2 E
            ⟨hEs, CE, hCE, hRange_sub ⟨x, rfl⟩, hCE_img.symm⟩).symm
        let fMap : Snode → Bset := fun x => ⟨(hmap x).choose, (hmap x).choose_spec.1⟩
        have hfInj : Function.Injective fMap := by
          intro x y hxy
          apply Subtype.ext
          apply hψE_inj
          have hx' := (hmap x).choose_spec.2
          have hy' := (hmap y).choose_spec.2
          have hEq : (hmap x).choose = (hmap y).choose := congrArg Subtype.val hxy
          rw [← hx', ← hy', hEq]
        have : Finite Snode := Finite.of_injective fMap hfInj
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective fMap hfInj
      have hSmark_le : Smark.ncard ≤ markCount E := by
        let Mset : Finset (Fin 2) :=
          Finset.univ.filter fun j : Fin 2 => FΩ.curve.marking j default ∈ (E : Set D)
        have hcardM : (Mset : Set (Fin 2)).ncard = markCount E := Set.ncard_coe_finset Mset
        rw [← hcardM]
        have hmap : ∀ x : Smark, ∃ j : Fin 2, j ∈ Mset ∧
            (iU ≫ gN).fromNormalization x.1 = FΩ.curve.marking j default := by
          intro ⟨x, j, t, ht⟩
          have htdef : t = default := Subsingleton.elim _ _
          subst htdef
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ht.symm⟩
          rw [← hCE_img]
          have hνx : ν (ψE x) = (iU ≫ gN).fromNormalization x :=
            congrArg (fun (α : (iU ≫ gN).normalization ⟶ D) => α x) hψE_comp
          exact subset_closure ⟨ψE x, hRange_sub ⟨x, rfl⟩, hνx.trans ht.symm⟩
        let fMap : Smark → Mset := fun x => ⟨(hmap x).choose, (hmap x).choose_spec.1⟩
        have hfInj : Function.Injective fMap := by
          intro x y hxy
          apply Subtype.ext
          apply hψE_inj
          have hEq : (hmap x).choose = (hmap y).choose := congrArg Subtype.val hxy
          have hfx := (hmap x).choose_spec.2
          have hfy := (hmap y).choose_spec.2
          have hνx : ν (ψE x.1) = (iU ≫ gN).fromNormalization x.1 :=
            congrArg (fun (α : (iU ≫ gN).normalization ⟶ D) => α x.1) hψE_comp
          have hνy : ν (ψE y.1) = (iU ≫ gN).fromNormalization y.1 :=
            congrArg (fun (α : (iU ≫ gN).normalization ⟶ D) => α y.1) hψE_comp
          have hνeq : ν (ψE x.1) = ν (ψE y.1) := by rw [hνx, hνy, hfx, hfy, hEq]
          have hxsm : ν (ψE x.1) ∈ ρ.smoothLocus := by
            rw [hνx, hfx]
            exact FΩ.curve.range_marking_subset_smoothLocus _ ⟨default, rfl⟩
          exact hν_inj_smooth (ψE x.1) (ψE y.1) hνeq hxsm
        have : Finite Smark := Finite.of_injective fMap hfInj
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective fMap hfInj
      exact le_trans (Set.ncard_union_le Snode Smark) (Nat.add_le_add hSnode_le hSmark_le)
    exact le_trans h3 (hBound (D.fromSpecResidueField hEirr.1.genericPoint) hiUgN.symm)
  -- Pure counting finale: forces s.card = 2 and the unique E₁ ≠ E₀ to carry both markings.
  have hlow : 3 * (s.card - 1) ≤ ∑ E ∈ s.erase E₀, (nodeCount E + markCount E) := by
    have hcard_er : (s.erase E₀).card = s.card - 1 := Finset.card_erase_of_mem hE₀s
    calc 3 * (s.card - 1)
        = ∑ _ ∈ s.erase E₀, 3 := by simp [hcard_er, mul_comm]
      _ ≤ ∑ E ∈ s.erase E₀, (nodeCount E + markCount E) := Finset.sum_le_sum fun E hE =>
          h_stab_le E (Finset.mem_of_mem_erase hE)
            (hE₀rest E (Finset.mem_of_mem_erase hE) (Finset.mem_erase.mp hE).1)
  have hsum_er_node : ∑ E ∈ s.erase E₀, nodeCount E + nodeCount E₀ = 2 * Fintype.card Q := by
    rw [add_comm, Finset.add_sum_erase s nodeCount hE₀s, h_sum_node]
  have hsum_er_mark : ∑ E ∈ s.erase E₀, markCount E ≤ 2 :=
    (Finset.sum_le_sum_of_subset (Finset.erase_subset E₀ s)).trans_eq h_sum_mark
  rw [Finset.sum_add_distrib] at hlow
  have hcard_eq2 : s.card = 2 := by omega
  have hcard_er1 : (s.erase E₀).card = 1 := by
    rw [Finset.card_erase_of_mem hE₀s, hcard_eq2]
  obtain ⟨E₁, hE₁eq⟩ := Finset.card_eq_one.mp hcard_er1
  have hE₁er : E₁ ∈ s.erase E₀ := by rw [hE₁eq]; exact Finset.mem_singleton_self E₁
  have hE₁s : E₁ ∈ s := Finset.mem_of_mem_erase hE₁er
  have hE₁ne : E₁ ≠ E₀ := (Finset.mem_erase.mp hE₁er).1
  have hmarkE₁ : 2 ≤ markCount E₁ := by
    simp only [hE₁eq, Finset.sum_singleton] at hlow hsum_er_node
    omega
  refine ⟨E₁, hE₁s, hE₀rest E₁ hE₁s hE₁ne, fun j => ?_⟩
  have hfilt : (Finset.univ.filter fun k : Fin 2 => FΩ.curve.marking k default ∈ (E₁ : Set D)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
    simpa [markCount] using hmarkE₁
  have hj : j ∈ Finset.univ.filter (fun k : Fin 2 => FΩ.curve.marking k default ∈ (E₁ : Set D)) := by
    rw [hfilt]; exact Finset.mem_univ j
  exact (Finset.mem_filter.mp hj).2

end HodgeAtoms
