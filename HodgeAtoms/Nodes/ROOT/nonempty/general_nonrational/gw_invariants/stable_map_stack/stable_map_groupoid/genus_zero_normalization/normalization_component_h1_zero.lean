module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.arithmetic_genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.finite_normalization_geometry.normalization_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_genus_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.dual_graph_connected
import TauCeti.Combinatorics.Graph.Connectivity.Component
import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.QuasiAffine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_component_h1_zero.finrank_sum_from_cycle_excess
public import Hironaka.AnalyticSpace.KSpace
public import TauCeti.AlgebraicGeometry.ResidueField
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.Idempotents.Connected.Spectrum
public import Mathlib.RingTheory.AdicCompletion.Algebra


@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_component_h1_zero"]
theorem normalization_component_h1_zero
    (K : Type) [Field K] [Algebra ℂ K] [IsAlgClosed K]
    (D : Scheme.{0}) [D.Over (Spec (CommRingCat.of K))]
    [IsProper (D ↘ Spec (CommRingCat.of K))]
    [ConnectedSpace D] [IsReduced D] [Nonempty D]
    (hD : TauCeti.IsPureDimensional 1 D)
    (hnodal : ∀ q : D, IsClosed ({q} : Set D) →
      let R := D.presheaf.stalk q
      letI : ((D ↘ Spec (CommRingCat.of K)) q).asIdeal.IsPrime :=
        ((D ↘ Spec (CommRingCat.of K)) q).isPrime
      letI : Algebra K R :=
        RingHom.toAlgebra (((D ↘ Spec (CommRingCat.of K)).stalkMap q).hom.comp
          ((Spec.stalkIso (CommRingCat.of K)
              ((D ↘ Spec (CommRingCat.of K)) q)).inv.hom.comp
            (algebraMap K (Localization.AtPrime
              ((D ↘ Spec (CommRingCat.of K)) q).asIdeal))))
      let C := AdicCompletion (IsLocalRing.maximalIdeal R) R
      Nonempty (AlgEquiv K C (PowerSeries K)) ∨
        Nonempty
          (AlgEquiv K C
            (MvPowerSeries (Fin 2) K ⧸
              Ideal.span
                ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
                  MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
                  Set (MvPowerSeries (Fin 2) K)))))
    (hgenus : arithmeticGenus K D (pure_dimension_one_bound D hD) = 0) :
    let I := {Z : Set D // Z ∈ irreducibleComponents D}
    let g := Sigma.desc
      (fun Z : I => D.fromSpecResidueField
        (IsIrreducible.genericPoint Z.property.1))
    letI : QuasiCompact g :=
      generic_residue_field_coproduct_quasi_compact K D
        (D ↘ Spec (CommRingCat.of K))
    letI : QuasiSeparated g :=
      generic_residue_field_coproduct_quasi_separated K D
        (D ↘ Spec (CommRingCat.of K))
    let N := Scheme.Hom.normalization g
    let nu := Scheme.Hom.fromNormalization g
    letI : IsFinite nu := normalization_finite_at_generic_residue_field_coproduct K D
      (D ↘ Spec (CommRingCat.of K))
    letI : IsNoetherian N := {
      __ := LocallyOfFiniteType.isLocallyNoetherian
        (nu ≫ (D ↘ Spec (CommRingCat.of K)))
      __ := QuasiCompact.compactSpace_of_compactSpace
        (nu ≫ (D ↘ Spec (CommRingCat.of K))) }
    ∀ (v : I) (Z : Set N) (hZ : Z ∈ irreducibleComponents N),
      closure (nu '' Z) = v.1 →
        let C_v := (N.irreducibleComponentOpen Z).toScheme
        Subsingleton
          (Cohomology (X := C_v)
            (SheafOfModules.unit C_v.ringCatSheaf) 1) := by
  dsimp only
  let oldOver : D.Over (Spec (CommRingCat.of K)) := inferInstance
  let ρOld : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
  let oldProper : IsProper (CategoryTheory.over D _ oldOver) := inferInstance
  have hOverHom : oldOver.hom = ρOld := rfl
  let newOver : D.Over (Spec (CommRingCat.of K)) := ⟨ρOld⟩
  have hOverEq : oldOver = newOver := by
    exact congrArg OverClass.ofHom hOverHom
  have hArrowEq : CategoryTheory.over D (Spec (CommRingCat.of K)) oldOver =
      CategoryTheory.over D (Spec (CommRingCat.of K)) newOver := by
    change oldOver.hom = newOver.hom
    exact congrArg
      (fun o : D.Over (Spec (CommRingCat.of K)) =>
        @OverClass.hom _ _ D (Spec (CommRingCat.of K)) o) hOverEq
  letI : D.Over (Spec (CommRingCat.of K)) := newOver
  let ρ : D ⟶ Spec (CommRingCat.of K) := D ↘ Spec (CommRingCat.of K)
  let newProper : IsProper (D ↘ Spec (CommRingCat.of K)) :=
    hArrowEq ▸ oldProper
  letI : IsProper (D ↘ Spec (CommRingCat.of K)) := newProper
  let hdim := pure_dimension_one_bound D hD
  have hgenusOrig : @arithmeticGenus K _ D oldOver oldProper hdim = 0 := by
    exact hgenus
  have hgenusLocal : arithmeticGenus K D hdim = 0 := by
    change @arithmeticGenus K _ D newOver newProper hdim = 0
    cases hOverEq
    exact hgenusOrig
  have hformula := normalization_genus_formula K D hD hnodal
  let hDim : ∀ Z ∈ irreducibleComponents D,
      topologicalKrullDim {x : D // x ∈ Z} = 1 := by
    intro Z hZ
    change topologicalKrullDim Z = 1
    exact (TauCeti.isPureDimensional_iff.mp hD) Z hZ
  let hCompleted : ∀ (x : D), IsClosed ({x} : Set D) →
      ∀ [_hPrime : (ρ x).asIdeal.IsPrime]
        [A : Algebra K (D.presheaf.stalk x)],
      A = RingHom.toAlgebra ((ρ.stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of K) (ρ x)).inv.hom.comp
          (algebraMap K (Localization.AtPrime (ρ x).asIdeal)))) →
      (Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x)) (PowerSeries K)) ∨
        Nonempty (AlgEquiv K
          (AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk x))
            (D.presheaf.stalk x))
          (MvPowerSeries (Fin 2) K ⧸ Ideal.span
            ({MvPowerSeries.X (σ := Fin 2) (R := K) 0 *
              MvPowerSeries.X (σ := Fin 2) (R := K) 1} :
              Set (MvPowerSeries (Fin 2) K))))) := by
    intro x hx _ A hA
    subst hA
    exact hnodal x hx
  have hgeom := finite_normalization_geometry K D ρ hDim hCompleted
  let I := {Z : Set D // Z ∈ irreducibleComponents D}
  let V := irreducibleComponents D
  let g := Sigma.desc
    (fun Z : I => D.fromSpecResidueField
      (IsIrreducible.genericPoint Z.property.1))
  letI : QuasiCompact g :=
    generic_residue_field_coproduct_quasi_compact K D ρ
  letI : QuasiSeparated g :=
    generic_residue_field_coproduct_quasi_separated K D ρ
  let N := Scheme.Hom.normalization g
  let nu := Scheme.Hom.fromNormalization g
  letI : IsFinite nu := normalization_finite_at_generic_residue_field_coproduct K D ρ
  letI : IsNoetherian N := by
    rcases hgeom.2.2.2 with ⟨_, _, hNtilde, _⟩
    exact hNtilde
  let G := dualGraph K D ρ hDim hCompleted
  have hconnected := dualGraphConnected K D ρ (inferInstance : Nonempty D)
    isConnected_univ hDim hCompleted
  obtain ⟨hVfinite, hQfinite, hVnonempty, hreach⟩ := hconnected
  have hGconn : G.Connected := by
    apply (Graph.connected_iff_forall_reachable).2
    refine ⟨?_, ?_⟩
    · rcases hVnonempty with ⟨v⟩
      refine ⟨v, ?_⟩
      change v ∈ Set.univ
      simp
    · have walk_of_reach : ∀ {x y : irreducibleComponents D},
          Relation.ReflTransGen G.Adj x y → Nonempty (G.Walk x y) := by
        intro x y hxy
        induction hxy with
        | refl => exact ⟨Graph.Walk.nil⟩
        | tail hpath hyz ih =>
          rcases ih with ⟨p⟩
          rcases hyz with ⟨e, he⟩
          exact ⟨Graph.Walk.append p (Graph.IsLink.toWalk he)⟩
      intro x y hx hy
      apply (Graph.reachable_def).2
      refine ⟨hx, ?_⟩
      exact walk_of_reach (hreach x y)
  have hSconn := (Graph.connected_iff_toSimpleGraph_connected).mp hGconn
  have hcardE : Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card
      («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ) := by
    let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
    letI : Finite Q := Set.finite_univ_iff.mp hQfinite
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
      apply (SimpleGraph.mem_edgeSet (G := G.toSimpleGraph)).2
      change vx ≠ vy ∧ G.Adj x y
      exact ⟨hne, ⟨e.1.val, hxy⟩⟩
    have hf : Function.Surjective f := by
      intro e
      let x := e.1.out.1
      let y := e.1.out.2
      have hrep : s(x, y) = e.1 := Sym2.mk_fst_out_snd_out e.1
      have hmem : s(x, y) ∈ G.toSimpleGraph.edgeSet := by
        simpa [hrep] using e.2
      have hadj : G.toSimpleGraph.Adj x y := by
        exact (SimpleGraph.mem_edgeSet (G := G.toSimpleGraph)).1 hmem
      change x ≠ y ∧ G.Adj x.val y.val at hadj
      rcases hadj with ⟨hne, ⟨q, hlink⟩⟩
      let qe : G.edgeSet := ⟨q, hlink.edge_mem⟩
      have heq : G.edgeEnds qe = s(x, y) :=
        (Graph.edgeEnds_eq_iff_isLink (G := G) qe x y).2 hlink
      have hnd : ¬ (G.edgeEnds qe).IsDiag := by
        rw [heq]
        intro hd
        exact hne (Sym2.mk_isDiag_iff.mp hd)
      let qe₀ : E₀ := ⟨qe, hnd⟩
      refine ⟨qe₀, ?_⟩
      apply Subtype.ext
      change G.edgeEnds qe = e.1
      exact heq.trans hrep
    letI : Finite E₀ := Finite.of_injective (fun e : E₀ => (e.1.1 : Q)) (by
      intro e e' h
      apply Subtype.ext
      apply Subtype.ext
      exact h)
    calc
      Nat.card G.toSimpleGraph.edgeSet ≤ Nat.card E₀ := Nat.card_le_card_of_surjective f hf
      _ ≤ Nat.card Q := Nat.card_le_card_of_injective (fun e : E₀ => (e.1.1 : Q)) (by
        intro e e' h
        apply Subtype.ext
        apply Subtype.ext
        exact h)
  have hVbound : Nat.card (irreducibleComponents D) ≤ Nat.card
      («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ) + 1 := by
    let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
    let e : (irreducibleComponents D) ≃ G.vertexSet := {
      toFun := fun v => ⟨v, by change v ∈ Set.univ; simp⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := by intro v; apply Subtype.ext; rfl }
    calc
      Nat.card (irreducibleComponents D) = Nat.card G.vertexSet := Nat.card_congr e
      _ ≤ Nat.card G.toSimpleGraph.edgeSet + 1 := hSconn.card_vert_le_card_edgeSet_add_one
      _ ≤ Nat.card Q + 1 := Nat.add_le_add_right hcardE 1
  intro v targetComp targetComp_mem hcomponent
  obtain ⟨_, _, _, _, _, hbij, _, hopen, hsmooth, hcomponentGeom, _, hdisjoint, hrest⟩ :=
    hgeom.2.2.2
  have huniqueN := hrest.1
  classical
  let W := {Z : Set N // Z ∈ irreducibleComponents N}
  let Q := «def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D ρ
  letI : IsLocallyNoetherian D := LocallyOfFiniteType.isLocallyNoetherian ρ
  letI : CompactSpace D := QuasiCompact.compactSpace_of_compactSpace ρ
  letI : IsNoetherian D := by exact {}
  letI : Finite V := finite_irreducibleComponents_of_isNoetherian
  letI : Finite W := finite_irreducibleComponents_of_isNoetherian
  letI : Fintype W := Fintype.ofFinite W
  letI : Finite Q := Set.finite_univ_iff.mp hQfinite
  letI : Fintype Q := Fintype.ofFinite Q
  letI : Fintype V := Fintype.ofFinite V
  let d : W → ℕ := fun z =>
    let componentInclusion := N.irreducibleComponentι z.1 z.2
    letI : IsOpenImmersion componentInclusion := hopen z.1 z.2
    let componentOpen := componentInclusion.opensRange
    let C := componentOpen.toScheme
    let ρC := componentOpen.ι ≫ nu ≫ ρ
    let componentIso := componentInclusion.isoOpensRange
    letI : C.Over (Spec (CommRingCat.of K)) := ⟨ρC⟩
    letI : SmoothOfRelativeDimension 1 ρC := by
      have hsmooth' : SmoothOfRelativeDimension 1 (componentIso.hom ≫ ρC) := by
        change SmoothOfRelativeDimension 1
          (componentInclusion.isoOpensRange.hom ≫
            componentInclusion.opensRange.ι ≫ nu ≫ ρ)
        rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
        exact hsmooth z.1 z.2
      have hcancel : SmoothOfRelativeDimension (0 + 1)
          (componentIso.inv ≫ (componentIso.hom ≫ ρC)) := inferInstance
      simpa only [Iso.inv_hom_id_assoc] using hcancel
    letI : IsProper (C ↘ Spec (CommRingCat.of K)) := by
      change IsProper ρC
      have hproper' : IsProper (componentIso.hom ≫ ρC) := by
        change IsProper
          (componentInclusion.isoOpensRange.hom ≫
            componentInclusion.opensRange.ι ≫ nu ≫ ρ)
        rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
        exact (hcomponentGeom z.1 z.2).1
      exact (MorphismProperty.cancel_left_of_respectsIso
        (P := @IsProper) componentIso.hom ρC).mp hproper'
    let hdimC : topologicalKrullDim C ≤ 1 := by
      have hCIntegral : IsIntegral C := by
        let hIntegral : IsIntegral (N.irreducibleComponent z.1 z.2) :=
          (hcomponentGeom z.1 z.2).2
        exact @IsIntegral.of_isIso _ _ hIntegral componentIso.hom
          componentIso.isIso_hom
      have hCNonempty : Nonempty C := hCIntegral.nonempty
      have hdimCeq : topologicalKrullDim C = 1 :=
        @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
          K inferInstance C ρC hCNonempty 1 inferInstance
      exact le_of_eq hdimCeq
    letI : Module K (Cohomology (X := C) (SheafOfModules.unit C.ringCatSheaf) 1) :=
      Scheme.Modules.cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
    letI : FiniteDimensional K (Cohomology (X := C) (SheafOfModules.unit C.ringCatSheaf) 1) :=
      (native_structure_cohomology K C hdimC).1 1
    Module.finrank K (Cohomology (X := C) (SheafOfModules.unit C.ringCatSheaf) 1)
  have hcardVW : Fintype.card W = Fintype.card V := Fintype.card_congr hbij.equiv
  have hcount : Fintype.card W ≤ Fintype.card Q + 1 := by
    have hcard : Nat.card W = Nat.card V := Nat.card_congr hbij.equiv
    have hbound : Nat.card W ≤ Nat.card Q + 1 := by
      rw [hcard]
      exact hVbound
    simpa only [Nat.card_eq_fintype_card] using hbound
  have hsum : (∑ z : W, (d z : ℤ)) + (Fintype.card Q : ℤ) -
      (Fintype.card W : ℤ) + 1 = 0 := by
    have hsumNat : (∑ z : W, (d z : ℤ)) +
        (Nat.card («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D (D ↘ Spec (CommRingCat.of K))) : ℤ) -
        (Nat.card V : ℤ) + 1 = 0 := by
      calc
        _ = arithmeticGenus K D hdim := by
          dsimp only at hformula
          change @arithmeticGenus K _ D newOver newProper hdim = _ at hformula
          convert hformula.symm using 1 <;>
            simp only [d, N, g, I, W, V, nu, Scheme.Spec, Set.Elem]
          rfl
        _ = 0 := hgenusLocal
    have hQcard : Nat.card
        («def.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.concept_ordinary_node_locus» K D (D ↘ Spec (CommRingCat.of K))) = Fintype.card Q := by
      change Nat.card Q = Fintype.card Q
      exact Nat.card_eq_fintype_card
    have hVcard : Nat.card V = Fintype.card W := by
      rw [Nat.card_eq_fintype_card, hcardVW.symm]
    simpa only [hQcard, hVcard] using hsumNat
  have hzero := finrank_sum_from_cycle_excess d hcount hsum
  let componentInclusion := N.irreducibleComponentι targetComp targetComp_mem
  letI : IsOpenImmersion componentInclusion := hopen targetComp targetComp_mem
  have hrange : Set.range (N.irreducibleComponentι targetComp targetComp_mem) = targetComp := by
    rw [Scheme.irreducibleComponentι]
    refine (Scheme.IdealSheafData.range_subschemeι
      (I := N.irreducibleComponentIdeal targetComp targetComp_mem)).trans ?_
    rfl
  have hOpenEq : componentInclusion.opensRange =
      N.irreducibleComponentOpen targetComp := by
    apply SetLike.ext
    intro x
    change x ∈ Set.range componentInclusion ↔ _
    rw [hrange]
    change x ∈ targetComp ↔
      x ∉ ⋃₀ (irreducibleComponents N \ {targetComp})
    constructor
    · intro hxZ hxOther
      obtain ⟨Z', hZ', hxZ'⟩ := Set.mem_sUnion.mp hxOther
      have hne : Z' ≠ targetComp := by
        simpa only [Set.mem_sdiff, Set.mem_singleton_iff] using hZ'.2
      exact (Set.disjoint_left.mp
        (hdisjoint Z' targetComp hZ'.1 targetComp_mem hne)) hxZ' hxZ
    · intro hxOpen
      obtain ⟨Z', ⟨hZ', hxZ'⟩, _⟩ := huniqueN x
      by_cases heq : Z' = targetComp
      · simpa [heq] using hxZ'
      · have hxOther : x ∈ ⋃₀ (irreducibleComponents N \ {targetComp}) := by
          apply Set.mem_sUnion.mpr
          refine ⟨Z', ⟨hZ', ?_⟩, hxZ'⟩
          simp only [Set.mem_sdiff, Set.mem_singleton_iff]
          exact heq
        exact (hxOpen hxOther).elim
  let C_open := componentInclusion.opensRange.toScheme
  let ρC_open := componentInclusion.opensRange.ι ≫ nu ≫ ρ
  let componentIso := componentInclusion.isoOpensRange
  letI : C_open.Over (Spec (CommRingCat.of K)) := ⟨ρC_open⟩
  letI : SmoothOfRelativeDimension 1 ρC_open := by
    have hsmooth' : SmoothOfRelativeDimension 1 (componentIso.hom ≫ ρC_open) := by
      change SmoothOfRelativeDimension 1
        (componentInclusion.isoOpensRange.hom ≫
          componentInclusion.opensRange.ι ≫ nu ≫ ρ)
      rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
      exact hsmooth targetComp targetComp_mem
    have hcancel : SmoothOfRelativeDimension (0 + 1)
        (componentIso.inv ≫ (componentIso.hom ≫ ρC_open)) := inferInstance
    simpa only [Iso.inv_hom_id_assoc] using hcancel
  letI : IsProper (C_open ↘ Spec (CommRingCat.of K)) := by
    change IsProper ρC_open
    have hproper' : IsProper (componentIso.hom ≫ ρC_open) := by
      change IsProper
        (componentInclusion.isoOpensRange.hom ≫
          componentInclusion.opensRange.ι ≫ nu ≫ ρ)
      rw [Scheme.Hom.isoOpensRange_hom_ι_assoc]
      exact (hcomponentGeom targetComp targetComp_mem).1
    exact (MorphismProperty.cancel_left_of_respectsIso
      (P := @IsProper) componentIso.hom ρC_open).mp hproper'
  let hdimC : topologicalKrullDim C_open ≤ 1 := by
    have hCIntegral : IsIntegral C_open := by
      let hIntegral : IsIntegral (N.irreducibleComponent targetComp targetComp_mem) :=
        (hcomponentGeom targetComp targetComp_mem).2
      exact @IsIntegral.of_isIso _ _ hIntegral componentIso.hom
        componentIso.isIso_hom
    have hCNonempty : Nonempty C_open := hCIntegral.nonempty
    have hdimCeq : topologicalKrullDim C_open = 1 :=
      @TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension
        K inferInstance C_open ρC_open hCNonempty 1 inferInstance
    exact le_of_eq hdimCeq
  letI : Module K
      (Cohomology (X := C_open) (SheafOfModules.unit C_open.ringCatSheaf) 1) :=
    Scheme.Modules.cohomologyBaseModule K C_open
      (SheafOfModules.unit C_open.ringCatSheaf) 1
  letI : FiniteDimensional K (Cohomology (X := C_open)
      (SheafOfModules.unit C_open.ringCatSheaf) 1) :=
    (native_structure_cohomology K C_open hdimC).1 1
  have hschemeEq : C_open = (N.irreducibleComponentOpen targetComp).toScheme :=
    congrArg (fun U : N.Opens => U.toScheme) hOpenEq
  have hfinrank : Module.finrank K
      (Cohomology (X := C_open)
        (SheafOfModules.unit C_open.ringCatSheaf) 1) = 0 := by
    have hz := hzero ⟨targetComp, targetComp_mem⟩
    change Module.finrank K
      (Cohomology (X := C_open)
        (SheafOfModules.unit C_open.ringCatSheaf) 1) = 0 at hz
    exact hz
  have hsubOpen : Subsingleton (Cohomology (X := C_open)
      (SheafOfModules.unit C_open.ringCatSheaf) 1) :=
    (Module.finrank_eq_zero_iff_of_free K
      (Cohomology (X := C_open) (SheafOfModules.unit C_open.ringCatSheaf) 1)).mp hfinrank
  rw [← hschemeEq]
  exact hsubOpen

end HodgeAtoms
