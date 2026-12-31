module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph
public import Mathlib.Combinatorics.Graph.Basic
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.base_ring_to_stalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.branch_difference_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.generic_point_scheme_normalization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula.component_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula.skyscraper_euler
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected_finite_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected_path_connected
import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Affine
import TauCeti.Combinatorics.Graph.Connectivity.Component
import Mathlib.Combinatorics.SimpleGraph.Acyclic

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence

namespace HodgeAtoms

@[blueprint "genus_zero_node_edge_count_eq_components_sub_one"]
theorem genusZeroNodeEdgeCountEqComponentsSubOne
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))] [ConnectedSpace D] [Nonempty D] [IsReduced D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hDim : ∀ Z ∈ irreducibleComponents D, topologicalKrullDim {x : D // x ∈ Z} = 1)
    (hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : ((D ↘ Spec (CommRingCat.of K)) x).asIdeal.IsPrime]
        [A : Algebra K (D.presheaf.stalk x)],
      A = RingHom.toAlgebra (((D ↘ Spec (CommRingCat.of K)).stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) ((D ↘ Spec (CommRingCat.of K)) x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime ((D ↘ Spec (CommRingCat.of K)) x).asIdeal)))) →
      Nonempty (AlgEquiv K
        (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x)) (D.presheaf.stalk x))
        (PowerSeries K)) ∨
      Nonempty (AlgEquiv K
        (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x)) (D.presheaf.stalk x))
        (MvPowerSeries (Fin 2) K ⧸ Ideal.span
          ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
            MvPowerSeries.X (σ := Fin 2) (R := K) 1} : Set (MvPowerSeries (Fin 2) K))))) :
    arithmeticGenus K D (pure_dimension_one_bound D hD) = 0 →
      let G := dualGraph K D (D ↘ Spec (CommRingCat.of K)) hDim hCompleted
      Nat.card G.edgeSet + 1 = Nat.card G.vertexSet := by
  classical
  intro hgenus G
  let ρ : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
  have hgeom := finite_normalization_geometry K D ρ hDim hCompleted
  let hdim := pure_dimension_one_bound D hD
  let V := irreducibleComponents D
  let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
  -- Step 1: Graph connectedness gives |V| ≤ |Q| + 1
  have hCompleted' : ∀ (x : D), IsClosed ({x} : Set D) →
      letI : Algebra K (D.presheaf.stalk x) :=
        AlgebraicGeometry.Scheme.Hom.stalkAlgebra ρ x
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K))))) := fun x hx => by
    let : (ρ x).asIdeal.IsPrime := (ρ x).isPrime
    let : Algebra K (D.presheaf.stalk x) := AlgebraicGeometry.Scheme.Hom.stalkAlgebra ρ x
    refine hCompleted x hx ?_
    apply Algebra.algebra_ext
    intro r
    rw [AlgebraicGeometry.Scheme.Hom.algebraMap_stalkAlgebra]
    have hcomp :
        CommRingCat.ofHom (algebraMap K (Localization.AtPrime (ρ x).asIdeal)) ≫
          (Spec.stalkIso (CommRingCat.of K) (ρ x)).inv ≫ ρ.stalkMap x =
        (Scheme.ΓSpecIso (.of K)).inv ≫ ρ.app ⊤ ≫
          D.presheaf.germ (ρ ⁻¹ᵁ ⊤) x trivial :=
      (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of K) (ρ x)
        (ρ.stalkMap x)).trans
        (congrArg ((Scheme.ΓSpecIso (.of K)).inv ≫ ·)
          (Scheme.Hom.germ_stalkMap ρ ⊤ x trivial))
    exact (congrArg (fun f => f.hom r) hcomp).symm
  have hData := dualGraphConnected_finiteData K D ρ (inferInstance : Nonempty D) hDim hCompleted'
  have hreach := dualGraphConnected_pathConnected K D ρ (inferInstance : Nonempty D)
    isConnected_univ hD hCompleted'
  obtain ⟨hVfinite, hQfinite, hVnonempty⟩ := hData
  have hGconn : G.Connected := by
    apply (Graph.connected_iff_forall_reachable).2
    refine ⟨?_, ?_⟩
    · rcases hVnonempty with ⟨v⟩
      exact ⟨v, Set.mem_univ v⟩
    · have walk_of_reach : ∀ {x y : irreducibleComponents D},
          Relation.ReflTransGen G.Adj x y → Nonempty (G.Walk x y) := by
        intro x y hxy
        induction hxy with
        | refl => exact ⟨Graph.Walk.nil⟩
        | tail _ hyz ih =>
          rcases ih with ⟨p⟩
          rcases hyz with ⟨e, he⟩
          exact ⟨Graph.Walk.append p (Graph.IsLink.toWalk he)⟩
      intro x y hx _
      exact (Graph.reachable_def).2 ⟨hx, walk_of_reach (hreach x y)⟩
  have hSconn := (Graph.connected_iff_toSimpleGraph_connected).mp hGconn
  have : Finite Q := Set.finite_univ_iff.mp hQfinite
  have hcardE : Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card Q := by
    let E₀ := {e : G.edgeSet // ¬ (G.edgeEnds e).IsDiag}
    let f : E₀ → G.toSimpleGraph.edgeSet := fun e => by
      have hxys := G.exists_isLink_of_mem_edgeSet e.1.property
      let x := Classical.choose hxys
      let y := Classical.choose (Classical.choose_spec hxys)
      have hxy := Classical.choose_spec (Classical.choose_spec hxys)
      let vx : G.vertexSet := ⟨x, hxy.left_mem⟩
      let vy : G.vertexSet := ⟨y, hxy.right_mem⟩
      have heq : G.edgeEnds e.1 = s(vx, vy) :=
        (Graph.edgeEnds_eq_iff_isLink (G := G) e.1 vx vy).2 hxy
      have hne : vx ≠ vy := by
        intro h
        apply e.2
        rw [heq, h]
        exact Sym2.diag_isDiag vy
      refine ⟨G.edgeEnds e.1, ?_⟩
      rw [heq]
      exact (SimpleGraph.mem_edgeSet (G := G.toSimpleGraph)).2 ⟨hne, ⟨e.1.val, hxy⟩⟩
    have hf : Function.Surjective f := by
      intro e
      let x := e.1.out.1
      let y := e.1.out.2
      have hrep : s(x, y) = e.1 := Sym2.mk_fst_out_snd_out e.1
      have hmem : s(x, y) ∈ G.toSimpleGraph.edgeSet := by simp [hrep]
      have hadj : G.toSimpleGraph.Adj x y := (SimpleGraph.mem_edgeSet (G := G.toSimpleGraph)).1 hmem
      change x ≠ y ∧ G.Adj x.val y.val at hadj
      rcases hadj with ⟨hne, ⟨q, hlink⟩⟩
      let qe : G.edgeSet := ⟨q, hlink.edge_mem⟩
      have heq : G.edgeEnds qe = s(x, y) :=
        (Graph.edgeEnds_eq_iff_isLink (G := G) qe x y).2 hlink
      have hnd : ¬ (G.edgeEnds qe).IsDiag := by
        rw [heq]
        intro hd
        exact hne (Sym2.mk_isDiag_iff.mp hd)
      refine ⟨⟨qe, hnd⟩, Subtype.ext ?_⟩
      exact heq.trans hrep
    have : Finite E₀ := Finite.of_injective (fun e : E₀ => (e.1.1 : Q)) (fun _ _ h =>
      Subtype.ext (Subtype.ext h))
    calc
      Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card E₀ := Nat.card_le_card_of_surjective f hf
      _ ≤ Nat.card Q := Nat.card_le_card_of_injective (fun e : E₀ => (e.1.1 : Q)) (fun _ _ h =>
        Subtype.ext (Subtype.ext h))
  have eV : V ≃ G.vertexSet :=
    { toFun := fun v => ⟨v, Set.mem_univ v⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have eE : Q ≃ G.edgeSet :=
    { toFun := fun q => ⟨q, Set.mem_univ q⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.ext rfl }
  have hV_le : Nat.card V ≤ Nat.card Q + 1 := calc
    Nat.card V = Nat.card G.vertexSet := Nat.card_congr eV
    _ ≤ Nat.card G.toSimpleGraph.edgeSet + 1 := hSconn.card_vert_le_card_edgeSet_add_one
    _ ≤ Nat.card Q + 1 := Nat.add_le_add_right hcardE 1
  -- Step 2: Normalization exact sequence Euler characteristic gives |Q| + 1 ≤ |V|
  have : IsLocallyNoetherian (Spec (CommRingCat.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (CommRingCat.of K)))
  have : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  have : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  have : IsNoetherian D := {}
  have : Finite V := finite_irreducibleComponents_of_isNoetherian
  obtain ⟨hqc, hqs, hNoeth, hνFinite, _, hbij, _, hopen, _, hcomponent, _, hdisjoint, _⟩ :=
    hgeom.2.2.2
  let g := Sigma.desc (fun Z : V => D.fromSpecResidueField Z.property.1.genericPoint)
  have : QuasiCompact g := hqc
  have : QuasiSeparated g := hqs
  let N := Scheme.Hom.normalization g
  let ν := Scheme.Hom.fromNormalization g
  have : IsNoetherian N := hNoeth
  let : N.Over (Spec (.of K)) := ⟨ν ≫ ρ⟩
  have : ν.IsOver (Spec (.of K)) := ⟨rfl⟩
  have : IsFinite ν := hνFinite
  let W := {Z : Set N // Z ∈ irreducibleComponents N}
  have : Finite W := finite_irreducibleComponents_of_isNoetherian
  let : Fintype W := Fintype.ofFinite W
  let : Fintype Q := Fintype.ofFinite Q
  let : HasFiniteBiproducts D.Modules := Abelian.hasFiniteBiproducts
  have hNcoh := clopen_components_structure_cohomology K N
    (fun z => hopen z.1 z.2)
    (fun z => (hcomponent z.1 z.2).1)
    (fun z => (hcomponent z.1 z.2).2)
    (fun z z' h => hdisjoint z.1 z'.1 z.2 z'.2 (fun e => h (Subtype.ext e)))
  have hcardWV : Nat.card W = Nat.card V := Nat.card_congr hbij.equiv
  have hnodal' : ∀ q : D, IsClosed ({q} : Set D) →
      Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q))
          (D.presheaf.stalk q) ≃ₐ[K] PowerSeries K) ∨
        q ∈ Set.range (fun p : Q => (p.1 : D)) := by
    intro q hq
    have : (ρ q).asIdeal.IsPrime := (ρ q).isPrime
    let : Algebra K (D.presheaf.stalk q) :=
      RingHom.toAlgebra ((ρ.stalkMap q).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (ρ q)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (ρ q).asIdeal))))
    refine (hCompleted q hq rfl).imp (fun h => ?_) (fun h => ⟨⟨q, hq, h⟩, rfl⟩)
    rw [stalkMap_comp_stalkIso_inv_comp_algebraMap] at h
    exact h
  have : HasBiproduct (fun q : Q => D.skyscraperResidueField q.1) := HasBiproduct.of_hasProduct _
  obtain ⟨_, hseq⟩ := individual_curve_normalization_exact_sequence K D hD hnodal'
  have : QuasiCompact D.fromGenericPointScheme := fromGenericPointScheme_quasiCompact D
  have : QuasiSeparated D.fromGenericPointScheme := fromGenericPointScheme_quasiSeparated D
  obtain ⟨φ, hφ⟩ := exists_fromGenericPointScheme_normalization_iso D
  let e : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» g q.1 :=
    fun q => Classical.choice ((two_branches_and_residue_maps K D ρ q).2.1)
  let e' : ∀ q : Q, Fin 2 ≃ «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_normalization_branch» D.fromGenericPointScheme q.1 := fun q =>
    (e q).trans ((Scheme.homeoOfIso φ).toEquiv.subtypeEquiv fun x => by
      change D.fromGenericPointScheme.fromNormalization x = q.1 ↔ ν (φ.hom x) = q.1
      rw [← hφ]
      rfl).symm
  obtain ⟨_, w, hS⟩ := branchDifference_shortExact_of_iso
    D.fromGenericPointScheme.fromNormalization ν φ.symm
    ((Iso.inv_comp_eq φ).mpr hφ.symm) (fun q : Q => q.1) (fun q j => (e q j).val)
    (fun q j => (e' q j).property) (fun q j => (e q j).property) (hseq e')
  let S : ShortComplex D.Modules := ShortComplex.mk _ _ w
  have hExact : S.ShortExact := hS
  let M : N.Modules := SheafOfModules.unit N.ringCatSheaf
  have compare (i : ℕ) : Cohomology S.X₂ i ≃ₗ[K] Cohomology M i :=
    ν.cohomologyPushforwardBaseLinearEquivOfIsAffineHom K M i
  have hfinite (i : ℕ) (_ : i < 2) : FiniteDimensional K (Cohomology S.X₂ i) := by
    have : FiniteDimensional K (Cohomology M i) := hNcoh.1 i
    exact Module.Finite.equiv (compare i).symm
  have hcohD := native_structure_cohomology K D hdim
  have hvan : Subsingleton (Cohomology S.X₁ 2) := hcohD.2 2 (by omega)
  have hEuler := Scheme.Modules.eulerCharBelow_eq_add K hExact 2
    (fun i _ _ => hcohD.1 i) hfinite hvan
  have hNorm : Scheme.Modules.eulerCharBelow K D S.X₂ 2 = Scheme.Modules.eulerCharBelow K N M 2 := by
    simp only [Scheme.Modules.eulerCharBelow_two, (compare 0).finrank_eq,
      (compare 1).finrank_eq]
  have hQ : Scheme.Modules.eulerCharBelow K D S.X₃ 2 = (Nat.card Q : ℤ) :=
    finite_closed_point_skyscraper_euler K D Q Subtype.val (fun q => q.2.1)
  rw [hNorm, hNcoh.2, hcardWV, hQ] at hEuler
  have hEq0 : 1 - Scheme.Modules.eulerCharBelow K D S.X₁ 2 = 0 := hgenus
  have hle : ∀ (s : ℤ), 0 ≤ s →
      (Nat.card V : ℤ) - s = Scheme.Modules.eulerCharBelow K D S.X₁ 2 + (Nat.card Q : ℤ) →
      Nat.card Q + 1 ≤ Nat.card V := fun s hs h1 => by omega
  have hQ_le : Nat.card Q + 1 ≤ Nat.card V :=
    hle _ (Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _) hEuler
  rw [← Nat.card_congr eE, ← Nat.card_congr eV]
  omega

end HodgeAtoms
