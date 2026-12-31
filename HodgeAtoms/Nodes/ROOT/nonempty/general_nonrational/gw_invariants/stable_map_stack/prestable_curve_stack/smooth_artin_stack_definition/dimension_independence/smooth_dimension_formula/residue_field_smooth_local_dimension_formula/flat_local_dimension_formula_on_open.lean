module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.space_dimension_any_presentation.etale_scheme_local_dimension

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import all TauCeti.Topology.PureDimension
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.open_local_dimension_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.local_dimension.local_dim_bridge

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.SmoothArtin

/-- The infimum defining local dimension is attained inside any prescribed open neighborhood.
This uses the well-founded order of extended natural dimensions, not local-ring dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.open_neighborhood_dimension_minimum"]
theorem open_neighborhood_dimension_minimum {T : Type*} [TopologicalSpace T]
    (x : T) (V : TopologicalSpace.Opens T) (hxV : x ∈ V) :
    ∃ U : TopologicalSpace.Opens T, x ∈ U ∧ U ≤ V ∧
      topologicalKrullDim U = TauCeti.topologicalKrullDimAt _ x := by
  classical
  let I := {U : TopologicalSpace.Opens T // x ∈ U}
  have : Nonempty I := ⟨⟨⊤, by simp⟩⟩
  let D : I → WithBot ℕ∞ := fun U => topologicalKrullDim U.1
  obtain ⟨U, hU⟩ := csInf_mem (Set.range_nonempty D)
  have hmin : topologicalKrullDim U.1 = TauCeti.topologicalKrullDimAt _ x := by
    have hd : sInf (Set.range D) = TauCeti.topologicalKrullDimAt _ x := by
      rw [sInf_range]
      dsimp only [D, I]
      rw [iInf_subtype]
      exact openNeighbourhoodKrullDimension_eq_TauCeti x
    exact hU.trans hd
  let W := U.1 ⊓ V
  have hxW : x ∈ W := ⟨U.2, hxV⟩
  refine ⟨W, hxW, inf_le_right, le_antisymm ?_ ?_⟩
  · rw [← hmin]
    exact (Topology.IsEmbedding.inclusion
      (show (W : Set T) ⊆ U.1 from inf_le_left)).isInducing.topologicalKrullDim_le
  · simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
    exact iInf_le_of_le W (iInf_le_of_le hxW le_rfl)

/-- In a quasi-sober topological space, a pointwise bound on neighborhood local dimensions also
bounds the global Krull dimension after adding the same extended-natural offset. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.flat_image_dimension_lower_bound.topological_local_dimension_bound"]
theorem topologicalKrullDim_add_le_of_localDim_add_le
    {T : Type*} [TopologicalSpace T] [QuasiSober T] (c B : WithBot ℕ∞)
    (h : ∀ x : T, TauCeti.topologicalKrullDimAt _ x + c ≤ B) :
    topologicalKrullDim T + c ≤ B := by
  classical
  by_cases hT : Nonempty T
  · obtain ⟨t⟩ := hT
    let z : TopologicalSpace.IrreducibleCloseds T :=
      ⟨closure ({t} : Set T), isIrreducible_singleton.closure, isClosed_closure⟩
    have hα : Nonempty (TopologicalSpace.IrreducibleCloseds T) := ⟨z⟩
    have hseries : Nonempty (LTSeries (TopologicalSpace.IrreducibleCloseds T)) :=
      ⟨RelSeries.singleton _ z⟩
    have hdimEq : Order.krullDim (TopologicalSpace.IrreducibleCloseds T) =
        ⨆ p : LTSeries (TopologicalSpace.IrreducibleCloseds T), (p.length : ℕ∞) :=
      @Order.krullDim_eq_iSup_length (TopologicalSpace.IrreducibleCloseds T) inferInstance hα
    have hchain : ∀ p : LTSeries (TopologicalSpace.IrreducibleCloseds T), p.length + c ≤ B := by
      intro p
      let x : T := p.head.2.genericPoint
      have hxhead : x ∈ (p.head : Set T) := by
        exact (p.head.2.isGenericPoint_genericPoint p.head.3).mem
      have hlocal : p.length ≤ TauCeti.topologicalKrullDimAt _ x := by
        simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
        refine le_iInf fun U => le_iInf fun hxU => ?_
        let f : U → T := Subtype.val
        have hf : Topology.IsOpenEmbedding f := U.2.isOpenEmbedding_subtypeVal
        let e := TopologicalSpace.IrreducibleCloseds.orderIsoOfIsOpenEmbedding f hf
        let β := {z : TopologicalSpace.IrreducibleCloseds T // p.head ≤ z}
        let γ := {z : TopologicalSpace.IrreducibleCloseds T // (f ⁻¹' (z : Set T)).Nonempty}
        let q : LTSeries β :=
          ⟨p.length, fun i => ⟨p i, p.head_le i⟩, fun i => p.strictMono Fin.castSucc_lt_succ⟩
        let g : β → γ := fun z =>
          ⟨z.1, ⟨⟨x, hxU⟩, z.2 hxhead⟩⟩
        have hg : StrictMono g := by
          intro a b hab
          exact hab
        let q' : LTSeries γ := q.map g hg
        let q'' : LTSeries (TopologicalSpace.IrreducibleCloseds U) := q'.map e.symm e.symm.strictMono
        have hlen : q''.length = p.length := by simp [q'', q', q]
        simpa [topologicalKrullDim, hlen] using
          (Order.LTSeries.length_le_krullDim q'' :
            q''.length ≤ Order.krullDim (TopologicalSpace.IrreducibleCloseds U))
      calc
        p.length + c ≤ TauCeti.topologicalKrullDimAt _ x + c := by
          simpa [add_comm] using (add_le_add_right hlocal c)
        _ ≤ B := h x
    cases c with
    | bot => simp [topologicalKrullDim, Order.krullDim]
    | coe c =>
      cases B with
      | bot =>
        have hp := hchain (Classical.choice hseries)
        simp at hp
      | coe b =>
        change (Order.krullDim (TopologicalSpace.IrreducibleCloseds T) + ↑c) ≤ ↑b
        rw [hdimEq]
        rw [← WithBot.coe_add, WithBot.coe_le_coe,
          @ENat.iSup_add (ι := LTSeries (TopologicalSpace.IrreducibleCloseds T))
            (f := fun p => (p.length : ℕ∞)) (a := c) hseries]
        exact iSup_le fun p => WithBot.coe_le_coe.mp (by simpa using hchain p)
  · have hα : IsEmpty (TopologicalSpace.IrreducibleCloseds T) := ⟨fun s => by
      obtain ⟨x, _⟩ := s.isIrreducible.nonempty
      exact hT ⟨x⟩⟩
    have hdim : topologicalKrullDim T = ⊥ := by
      rw [topologicalKrullDim]
      exact Order.krullDim_eq_bot_iff.mpr hα
    simp [hdim]

/-- Constant open-neighborhood dimensions at the canonical residue-field fiber points give
pure relative dimension for the restriction to an open subscheme. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.pure_relative_dimension_of_canonical_fiber_local_dimensions"]
theorem pure_relative_dimension_of_canonical_fiber_local_dimensions
    (X Y : Scheme) (f : X ⟶ Y) (hlft : LocallyOfFiniteType f)
    (V : X.Opens) (d : ℕ)
    (hfiber : ∀ z : V,
      let K := Y.residueField (f z)
      let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
      let P := pullback f s
      let z_y : P :=
        pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
          (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
          (default : Spec (X.residueField z))
      TauCeti.topologicalKrullDimAt _ z_y = ((d : ℕ∞) : WithBot ℕ∞)) :
    TauCeti.AlgebraicGeometry.PureRelativeDimension d (V.ι ≫ f) := by
  classical
  let : LocallyOfFiniteType f := hlft
  let g : V.toScheme ⟶ Y := V.ι ≫ f
  have hLFT : LocallyOfFiniteType g := by
    dsimp [g]
    infer_instance
  have hloc : ∀ (y : Y) (p : g.fiber y),
      TauCeti.topologicalKrullDimAt _ p = ((d : ℕ∞) : WithBot ℕ∞) := by
    intro y p
    obtain ⟨⟨v, hv⟩, rfl⟩ := (g.fiberHomeo y).symm.surjective p
    have hv' : f v.1 = y := hv
    subst hv'
    let k : g.fiber (f v.1) ⟶ f.fiber (f v.1) :=
      pullback.map (V.ι ≫ f) (Y.fromSpecResidueField (f v.1)) f
        (Y.fromSpecResidueField (f v.1)) V.ι (𝟙 _) (𝟙 _)
        (by simp) (by simp)
    have hVOpen : IsOpenImmersion V.ι := inferInstance
    have hSpecOpen : IsOpenImmersion (𝟙 (Spec (Y.residueField (f v.1)))) := inferInstance
    have hkOpen : IsOpenImmersion k := by
      exact AlgebraicGeometry.Scheme.pullback_map_isOpenImmersion
        (V.ι ≫ f) (Y.fromSpecResidueField (f v.1)) f
        (Y.fromSpecResidueField (f v.1)) V.ι (𝟙 _) (𝟙 _)
        (by simp) (by simp)
    have hkEtale : Etale k := by
      let : IsOpenImmersion k := hkOpen
      infer_instance
    let q : f.fiber (f v.1) := (f.fiberHomeo (f v.1)).symm ⟨v.1, rfl⟩
    have hkp : k ((g.fiberHomeo (f v.1)).symm ⟨v, rfl⟩) = q := by
      apply (f.fiberι (f v.1)).isEmbedding.injective
      change (k ≫ f.fiberι (f v.1)) ((g.fiberHomeo (f v.1)).symm ⟨v, rfl⟩) = _
      have hcomp : k ≫ f.fiberι (f v.1) = g.fiberι (f v.1) ≫ V.ι := by
        dsimp [k, Scheme.Hom.fiberι, Scheme.Hom.fiber]
        rw [pullback.lift_fst]
      rw [hcomp]
      simp [q, Scheme.Hom.fiberι_fiberHomeo_symm]
      rfl
    have ht := @HodgeAtoms.SmoothArtin.etale_scheme_local_dimension
      (g.fiber (f v.1)) (f.fiber (f v.1)) k hkEtale
      ((g.fiberHomeo (f v.1)).symm ⟨v, rfl⟩)
    have hz := hfiber v
    dsimp only at hz
    have hqz : q = pullback.lift (X.fromSpecResidueField v.1)
        (Spec.map (f.residueFieldMap v.1))
        (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f v.1).symm)
        (default : Spec (X.residueField v.1)) := by
      apply (f.fiberι (f v.1)).isEmbedding.injective
      have hfst := congrArg (fun φ : Spec (X.residueField v.1) ⟶ X => φ default)
        (pullback.lift_fst (X.fromSpecResidueField v.1) (Spec.map (f.residueFieldMap v.1))
          (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f v.1).symm)
      change (f.fiberHomeo (f v.1) q).1 = _
      calc
        (f.fiberHomeo (f v.1) q).1 = v.1 := by simp [q]
        _ = (X.fromSpecResidueField v.1) default :=
          (Scheme.fromSpecResidueField_apply v.1 (default : Spec (X.residueField v.1))).symm
        _ = (pullback.fst f (Y.fromSpecResidueField (f v.1)))
            (pullback.lift (X.fromSpecResidueField v.1) (Spec.map (f.residueFieldMap v.1))
              (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f v.1).symm
              (default : Spec (X.residueField v.1))) := hfst.symm
    rw [hkp, hqz] at ht
    exact ht.trans hz
  have hNoeth : ∀ y, IsLocallyNoetherian (g.fiber y) := fun y => by
    let : LocallyOfFiniteType g := hLFT
    unfold Scheme.Hom.fiber
    infer_instance
  have hdimle : ∀ y, topologicalKrullDim (g.fiber y) ≤ ((d : ℕ∞) : WithBot ℕ∞) := by
    intro y
    have hbound := @HodgeAtoms.SmoothArtin.topologicalKrullDim_add_le_of_localDim_add_le
      (g.fiber y) inferInstance inferInstance 0 ((d : ℕ∞) : WithBot ℕ∞)
      (fun x => by simp [hloc y x])
    simpa using hbound
  rw [TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber]
  refine ⟨⟨fun y => by exact_mod_cast hdimle y⟩, fun y C hC => ?_⟩
  have := hNoeth y
  apply le_antisymm
  · exact (topologicalKrullDim_subspace_le _ C).trans (by exact_mod_cast hdimle y)
  · let η := hC.1.genericPoint
    have hη : closure {η} = C :=
      hC.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents C hC)
    obtain ⟨A, hA, hηA, -⟩ := exists_isAffineOpen_mem_and_subset (x := η) (U := ⊤) trivial
    have : IsNoetherianRing Γ(g.fiber y, A) := IsLocallyNoetherian.component_noetherian ⟨A, hA⟩
    have hAN : TopologicalSpace.NoetherianSpace A := noetherianSpace_of_isAffineOpen A hA
    let ηA : A := ⟨η, hηA⟩
    let Z : Set A := ⋃₀ {D | D ∈ irreducibleComponents A ∧ ηA ∉ D}
    have hZparts : {D : Set A | D ∈ irreducibleComponents A ∧ ηA ∉ D}.Finite :=
      TopologicalSpace.NoetherianSpace.finite_irreducibleComponents.subset
        (fun D hD => hD.1)
    have hZ : IsClosed Z := hZparts.isClosed_sUnion
      (fun D hD => isClosed_of_mem_irreducibleComponents D hD.1)
    let Oo : TopologicalSpace.Opens (g.fiber y) :=
      ⟨Subtype.val '' Zᶜ, A.2.isOpenMap_subtype_val _ hZ.isOpen_compl⟩
    have hηO : η ∈ Oo := ⟨ηA, fun ⟨D, hD, hηD⟩ => hD.2 hηD, rfl⟩
    have hOC : (Oo : Set (g.fiber y)) ⊆ C := by
      rintro _ ⟨a, ha, rfl⟩
      have hηD : ηA ∈ irreducibleComponent a := by
        by_contra hcon
        exact ha ⟨_, ⟨irreducibleComponent_mem_irreducibleComponents a, hcon⟩,
          mem_irreducibleComponent⟩
      obtain ⟨C', hC', hDC'⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
        ((isIrreducible_irreducibleComponent (x := a)).image Subtype.val
          continuous_subtype_val.continuousOn)
      have hηC' : η ∈ C' := hDC' ⟨ηA, hηD, rfl⟩
      have hCC' : C ⊆ C' := by
        rw [← hη]
        exact (isClosed_of_mem_irreducibleComponents C' hC').closure_subset_iff.mpr
          (Set.singleton_subset_iff.mpr hηC')
      rw [hC.eq_of_le hC'.1 hCC']
      exact hDC' ⟨a, mem_irreducibleComponent, rfl⟩
    have hFiberLFT : LocallyOfFiniteType (g.fiberToSpecResidueField y) := by
      let : LocallyOfFiniteType g := hLFT
      exact inferInstanceAs (LocallyOfFiniteType
        (pullback.snd g (Y.fromSpecResidueField y)))
    have hηC : η ∈ C := (hC.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents C hC)).mem
    have hηOo : η ∈ Oo := hηO
    have hOoC : C ∩ (Oo : Set (g.fiber y)) = (Oo : Set (g.fiber y)) :=
      Set.inter_eq_right.mpr hOC
    have hdimCOo := @TauCeti.AlgebraicGeometry.topologicalKrullDim_inter_eq_of_locallyOfFiniteType
      (Y.residueField y) inferInstance (g.fiber y) (g.fiberToSpecResidueField y)
      hFiberLFT C (Oo : Set (g.fiber y)) hC.1
      (isClosed_of_mem_irreducibleComponents C hC) Oo.2 ⟨η, hηC, hηOo⟩
    have hdimOo : topologicalKrullDim ↥(Oo : Set (g.fiber y)) = topologicalKrullDim C := by
      rw [← hOoC]
      exact hdimCOo
    calc
      ((d : ℕ) : WithBot ℕ∞) = TauCeti.topologicalKrullDimAt _ η := by
        exact_mod_cast (hloc y η).symm
      _ ≤ topologicalKrullDim Oo := by
        simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
        exact iInf_le_of_le Oo (iInf_le_of_le hηOo le_rfl)
      _ = topologicalKrullDim C := hdimOo

/-- A continuous generalizing map between sober spaces, all of whose fibres have Krull dimension
at least `d`, raises Krull dimension by at least `d`: chains of generalizations in the target
lift, starting from the generic point of a chain of length `d` inside a fibre. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.flat_image_dimension_lower_bound.flat_relative_dimension_local_formula.topologicalKrullDim_add_le_of_generalizingMap"]
theorem topologicalKrullDim_add_le_of_generalizingMap
    {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    [QuasiSober S] [T0Space S] [QuasiSober T] [T0Space T]
    (g : S → T) (hg : Continuous g) (hgen : GeneralizingMap g) (d : ℕ)
    (hfib : ∀ t : T, ((d : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (g ⁻¹' {t})) :
    topologicalKrullDim T + ((d : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim S := by
  let : PartialOrder S := specializationOrder S
  let : PartialOrder T := specializationOrder T
  classical
  -- lifting chains of generalizations
  have hlift : ∀ (n : ℕ) (p : LTSeries T), p.length = n → ∀ s : S, g s = p.head →
      ∃ q : LTSeries S, q.length = n ∧ q.head = s := by
    intro n
    induction n with
    | zero =>
      intro p _ s _
      exact ⟨RelSeries.singleton _ s, rfl, rfl⟩
    | succ n ih =>
      intro p hp s hs
      have hpos : p.length ≠ 0 := by omega
      have hlt : p.head < p 1 := by
        have := p.strictMono (a := 0) (b := 1)
          (Fin.pos_iff_ne_zero.mpr (by simpa [Fin.one_eq_zero_iff] using hpos))
        simpa [RelSeries.head] using this
      have hspec : p 1 ⤳ g s := by
        rw [hs]
        exact hlt.le
      obtain ⟨s₁, hs₁, hgs₁⟩ := hgen hspec
      have hne : s ≠ s₁ := by
        intro h
        rw [← h, hs] at hgs₁
        exact hlt.ne hgs₁
      obtain ⟨q, hq, hqhead⟩ := ih (p.tail hpos) (by simp [hp]) s₁ (by
        rw [RelSeries.head_tail]; exact hgs₁)
      have hss₁ : s < s₁ := lt_of_le_of_ne hs₁ hne
      refine ⟨q.cons s (by rw [hqhead]; exact hss₁), by simp [hq], by simp⟩
  have hchain : ∀ p : LTSeries T, ∃ q : LTSeries S, q.length = p.length + d := by
    intro p
    obtain ⟨l, hl⟩ := Order.le_krullDim_iff.mp (hfib p.head)
    let i : g ⁻¹' {p.head} → S := Subtype.val
    have hi : Topology.IsInducing i := Topology.IsInducing.subtypeVal
    let φ : TopologicalSpace.IrreducibleCloseds (g ⁻¹' {p.head}) → S := fun C =>
      irreducibleSetEquivPoints (TopologicalSpace.IrreducibleCloseds.map i hi.continuous C)
    have hφ : StrictMono φ :=
      (irreducibleSetEquivPoints (α := S)).strictMono.comp
        (TopologicalSpace.IrreducibleCloseds.map_strictMono_of_isInducing hi)
    let q₁ : LTSeries S := l.map φ hφ
    let D := TopologicalSpace.IrreducibleCloseds.map i hi.continuous l.last
    have hD : closure ({q₁.last} : Set S) = closure (i '' (l.last : Set _)) := by
      have h1 : (irreducibleSetEquivPoints.symm (irreducibleSetEquivPoints D) : Set S) =
          closure {irreducibleSetEquivPoints D} := rfl
      rw [OrderIso.symm_apply_apply] at h1
      exact h1.symm
    have hglast : g q₁.last = p.head := by
      have hmem : q₁.last ∈ closure (i '' (l.last : Set _)) := by
        rw [← hD]; exact subset_closure rfl
      have h1 : p.head ⤳ g q₁.last := by
        rw [specializes_iff_mem_closure]
        have := map_mem_closure hg hmem (t := {p.head}) (by
          rintro _ ⟨c, _, rfl⟩
          exact c.2)
        exact this
      obtain ⟨c, hc⟩ := l.last.isIrreducible.nonempty
      have h2 : g q₁.last ⤳ p.head := by
        have hc' : i c ∈ closure ({q₁.last} : Set S) := by
          rw [hD]; exact subset_closure ⟨c, hc, rfl⟩
        have := (specializes_iff_mem_closure.mpr hc').map hg
        rwa [show g (i c) = p.head from c.2] at this
      exact (h2.antisymm h1).eq
    obtain ⟨q₂, hq₂, hq₂head⟩ := hlift p.length p rfl q₁.last hglast
    refine ⟨q₁.smash q₂ hq₂head.symm, ?_⟩
    simp [q₁, hq₂, hl, add_comm]
  rw [topologicalKrullDim, topologicalKrullDim,
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := T)),
    Order.krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := S))]
  rcases isEmpty_or_nonempty T with hT | hT
  · rw [Order.krullDim_eq_bot]
    simp
  · obtain ⟨q₀, -⟩ := hchain (RelSeries.singleton _ hT.some)
    have : Nonempty S := ⟨q₀.head⟩
    rw [Order.krullDim_eq_iSup_length, Order.krullDim_eq_iSup_length, ← WithBot.coe_add,
      WithBot.coe_le_coe, ENat.iSup_add]
    refine iSup_le fun p => ?_
    obtain ⟨q, hq⟩ := hchain p
    refine le_iSup_of_le q ?_
    rw [hq]
    simp

/-- A flat locally finite type morphism of locally Noetherian schemes with pure relative
dimension `d` has topological local dimension `TauCeti.topologicalKrullDimAt _ (f x) + d`
at every point `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.flat_image_dimension_lower_bound.flat_relative_dimension_local_formula"]
theorem flat_relative_dimension_local_formula
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (hflat : Flat f) (hlft : LocallyOfFiniteType f) (d : ℕ)
    (hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension d f) (x : X) :
    TauCeti.topologicalKrullDimAt _ x =
      TauCeti.topologicalKrullDimAt _ (f x) + ((d : ℕ∞) : WithBot ℕ∞) := by
  let : IsLocallyNoetherian X := hX
  let : IsLocallyNoetherian Y := hY
  let : Flat f := hflat
  let : LocallyOfFiniteType f := hlft
  let : TauCeti.AlgebraicGeometry.PureRelativeDimension d f := hpure
  apply le_antisymm
  · obtain ⟨W, hyW, _, hW⟩ :=
      HodgeAtoms.SmoothArtin.open_neighborhood_dimension_minimum (f x) ⊤ (by simp)
    let U : X.Opens := f ⁻¹ᵁ W
    have hxU : x ∈ U := hyW
    have hg : TauCeti.AlgebraicGeometry.PureRelativeDimension d (f ∣_ W) :=
      IsZariskiLocalAtTarget.restrict
        (P := @TauCeti.AlgebraicGeometry.PureRelativeDimension d) hpure W
    let := hg
    calc
      TauCeti.topologicalKrullDimAt _ x ≤ topologicalKrullDim U := by
        simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
        exact iInf_le_of_le U (iInf_le_of_le hxU le_rfl)
      _ ≤ topologicalKrullDim W + ((d : ℕ∞) : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE (f ∣_ W)
      _ = TauCeti.topologicalKrullDimAt _ (f x) + ((d : ℕ∞) : WithBot ℕ∞) := by
        exact congrArg (fun n : WithBot ℕ∞ => n + ((d : ℕ∞) : WithBot ℕ∞)) hW
  · rw [← openNeighbourhoodKrullDimension_eq_TauCeti x]
    change TauCeti.topologicalKrullDimAt _ (f x) + ((d : ℕ∞) : WithBot ℕ∞) ≤
      ⨅ (U : X.Opens), ⨅ (_ : x ∈ U), topologicalKrullDim U
    refine le_iInf fun U => le_iInf fun hxU => ?_
    let g : U.toScheme ⟶ Y := U.ι ≫ f
    have hgpure : TauCeti.AlgebraicGeometry.PureRelativeDimension d g := inferInstance
    have hgflat : Flat g := inferInstance
    have hLFP : LocallyOfFinitePresentation g :=
      (@LocallyOfFinitePresentation.iff_locallyOfFiniteType U.toScheme Y g hY).2 inferInstance
    have hOpenMap : IsOpenMap g :=
      @Scheme.Hom.isOpenMap _ _ g (@UniversallyOpen.of_flat _ _ g hgflat hLFP)
    let W : Y.Opens := ⟨Set.range g, hOpenMap.isOpen_range⟩
    have hyW : f x ∈ W := ⟨⟨x, hxU⟩, rfl⟩
    have hlocal : TauCeti.topologicalKrullDimAt _ (f x) ≤ topologicalKrullDim W := by
      simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
      exact iInf_le_of_le W (iInf_le_of_le hyW le_rfl)
    have hSober : QuasiSober W := W.2.isOpenEmbedding_subtypeVal.quasiSober
    let g' : U.toScheme → W := fun u => ⟨g u, u, rfl⟩
    have hg'cont : Continuous g' := g.continuous.subtype_mk _
    have hg'gen : GeneralizingMap g' := by
      intro u w hw
      obtain ⟨u', hu', hgu'⟩ := (Flat.generalizingMap g) (Topology.IsInducing.subtypeVal.specializes_iff.mpr hw)
      exact ⟨u', hu', Subtype.ext hgu'⟩
    have hfib : ∀ w : W, ((d : ℕ∞) : WithBot ℕ∞) ≤ topologicalKrullDim (g' ⁻¹' {w}) := by
      intro w
      have hpre : g' ⁻¹' {w} = g ⁻¹' {(w : Y)} := by
        ext u
        simp [g', Subtype.ext_iff]
      rw [hpre]
      obtain ⟨u, hu⟩ := w.2
      let u₀ : g ⁻¹' {(w : Y)} := ⟨u, hu⟩
      have hPureFib : ∀ Z ∈ irreducibleComponents (g ⁻¹' {(w : Y)}),
          topologicalKrullDim Z = d := hgpure.isPureDimensional_preimage (w : Y)
      have hcomp := hPureFib (irreducibleComponent u₀)
        (irreducibleComponent_mem_irreducibleComponents u₀)
      calc
        ((d : ℕ∞) : WithBot ℕ∞) = topologicalKrullDim (irreducibleComponent u₀) := hcomp.symm
        _ ≤ topologicalKrullDim (g ⁻¹' {(w : Y)}) := topologicalKrullDim_subspace_le _ _
    calc
      TauCeti.topologicalKrullDimAt _ (f x) + ((d : ℕ∞) : WithBot ℕ∞)
          ≤ topologicalKrullDim W + ((d : ℕ∞) : WithBot ℕ∞) := add_le_add hlocal le_rfl
      _ ≤ topologicalKrullDim U :=
        @HodgeAtoms.SmoothArtin.topologicalKrullDim_add_le_of_generalizingMap
          U.toScheme W _ _ inferInstance inferInstance hSober inferInstance
          g' hg'cont hg'gen d hfib

/-- The dimension of the image plus the pure fiber dimension is a lower bound for the
source dimension of a flat locally finite type morphism of locally Noetherian schemes.
This is a global Krull-dimension inequality, not a pointwise local-dimension formula. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open.flat_image_dimension_lower_bound"]
theorem flat_image_dimension_lower_bound
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (hflat : Flat f) (hlft : LocallyOfFiniteType f) (d : ℕ)
    (hpure : TauCeti.AlgebraicGeometry.PureRelativeDimension d f) :
    topologicalKrullDim (Set.range f) + ((d : ℕ∞) : WithBot ℕ∞) ≤
      topologicalKrullDim X := by
  have hLFP : LocallyOfFinitePresentation f :=
    (@LocallyOfFinitePresentation.iff_locallyOfFiniteType X Y f hY).2 hlft
  have hOpenMap : IsOpenMap f :=
    @Scheme.Hom.isOpenMap X Y f (@UniversallyOpen.of_flat X Y f hflat hLFP)
  have hRangeOpen : IsOpen (Set.range f) := hOpenMap.isOpen_range
  have hSober : QuasiSober (Set.range f) :=
    hRangeOpen.isOpenEmbedding_subtypeVal.quasiSober
  apply @HodgeAtoms.SmoothArtin.topologicalKrullDim_add_le_of_localDim_add_le
    (Set.range f) inferInstance hSober ((d : ℕ∞) : WithBot ℕ∞)
    (topologicalKrullDim X)
  intro y
  obtain ⟨x, hxy⟩ := y.2
  have hformula :=
    HodgeAtoms.SmoothArtin.flat_relative_dimension_local_formula
      X Y hX hY f hflat hlft d hpure x
  have htransport := HodgeAtoms.SmoothArtin.open_local_dimension_transport
    (⟨Set.range f, hRangeOpen⟩ : Y.Opens) y
  calc
    TauCeti.topologicalKrullDimAt _ y + ((d : ℕ∞) : WithBot ℕ∞)
        = TauCeti.topologicalKrullDimAt _ (y : Y) + ((d : ℕ∞) : WithBot ℕ∞) := by
          exact congrArg (fun n : WithBot ℕ∞ => n + ((d : ℕ∞) : WithBot ℕ∞))
            htransport.symm
    _ = TauCeti.topologicalKrullDimAt _ x := by
      rw [← hxy]
      exact hformula.symm
    _ ≤ topologicalKrullDim X := by
      calc
        TauCeti.topologicalKrullDimAt _ x ≤ topologicalKrullDim (⊤ : X.Opens) := by
          simp only [← openNeighbourhoodKrullDimension_eq_TauCeti]
          exact iInf_le_of_le ⊤ (iInf_le_of_le (by simp) le_rfl)
        _ = topologicalKrullDim X :=
          (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq

end HodgeAtoms.SmoothArtin

/-- For a flat locally finite type morphism of locally Noetherian schemes, if the local
dimension of the canonical point in each residue-field fiber is one fixed natural number on an
open subscheme of the source, then local dimension on that open subscheme is the sum of local
dimension at the image and that natural number. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.flat_local_dimension_formula_on_open"]
theorem flat_local_dimension_formula_on_open
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (hflat : Flat f) (hlft : LocallyOfFiniteType f)
    (V : X.Opens) (d : ℕ)
    (hfiber : ∀ z : V,
      let K := Y.residueField (f z)
      let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
      let P := pullback f s
      let z_y : P :=
        pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
          (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
          (default : Spec (X.residueField z))
      TauCeti.topologicalKrullDimAt _ z_y = ((d : ℕ∞) : WithBot ℕ∞))
    (z : V) :
    TauCeti.topologicalKrullDimAt _ z =
      TauCeti.topologicalKrullDimAt _ (f z) + ((d : ℕ∞) : WithBot ℕ∞) := by
  let : IsLocallyNoetherian X := hX
  let : IsLocallyNoetherian Y := hY
  let : Flat f := hflat
  let : LocallyOfFiniteType f := hlft
  have hpure (U : X.Opens) (hUV : U ≤ V) :
      TauCeti.AlgebraicGeometry.PureRelativeDimension d (U.ι ≫ f) :=
    HodgeAtoms.SmoothArtin.pure_relative_dimension_of_canonical_fiber_local_dimensions
      X Y f hlft U d (fun w => hfiber ⟨w.1, hUV w.2⟩)
  rw [← HodgeAtoms.SmoothArtin.open_local_dimension_transport V z]
  apply le_antisymm
  · obtain ⟨W, hyW, _, hW⟩ :=
      HodgeAtoms.SmoothArtin.open_neighborhood_dimension_minimum (f z) ⊤ (by simp)
    let U : X.Opens := V ⊓ f ⁻¹ᵁ W
    have hzU : (z : X) ∈ U := ⟨z.2, hyW⟩
    let g := f.resLE W U inf_le_right
    let : TauCeti.AlgebraicGeometry.PureRelativeDimension d (U.ι ≫ f) :=
      hpure U inf_le_left
    have hg : TauCeti.AlgebraicGeometry.PureRelativeDimension d g := by
      apply (TauCeti.AlgebraicGeometry.pureRelativeDimension_comp_iff_of_injective
        g (Scheme.Opens.ι W) (Scheme.Opens.ι W).isEmbedding.injective).mp
      simpa only [g, Scheme.Hom.resLE_comp_ι] using
        (inferInstance : TauCeti.AlgebraicGeometry.PureRelativeDimension d (U.ι ≫ f))
    let := hg
    calc
      TauCeti.topologicalKrullDimAt _ (z : X) ≤ topologicalKrullDim U := by
        simp only [← HodgeAtoms.SmoothArtin.openNeighbourhoodKrullDimension_eq_TauCeti]
        exact iInf_le_of_le U (iInf_le_of_le hzU le_rfl)
      _ ≤ topologicalKrullDim W + ((d : ℕ∞) : WithBot ℕ∞) :=
        TauCeti.AlgebraicGeometry.topologicalKrullDim_le_add_of_relativeDimensionLE g
      _ = TauCeti.topologicalKrullDimAt _ (f z) + ((d : ℕ∞) : WithBot ℕ∞) := by
        exact congrArg (fun n : WithBot ℕ∞ => n + ((d : ℕ∞) : WithBot ℕ∞)) hW
  · rw [← HodgeAtoms.SmoothArtin.openNeighbourhoodKrullDimension_eq_TauCeti (z : X)]
    change TauCeti.topologicalKrullDimAt _ (f z) + ((d : ℕ∞) : WithBot ℕ∞) ≤
      ⨅ (U : X.Opens), ⨅ (_ : (z : X) ∈ U), topologicalKrullDim U
    refine le_iInf fun U => le_iInf fun hzU => ?_
    let A : X.Opens := U ⊓ V
    have hzA : (z : X) ∈ A := ⟨hzU, z.2⟩
    let g : A.toScheme ⟶ Y := A.ι ≫ f
    have hg : TauCeti.AlgebraicGeometry.PureRelativeDimension d g := hpure A inf_le_right
    let W : Y.Opens := ⟨Set.range g, g.isOpenMap.isOpen_range⟩
    have hyW : f z ∈ W := ⟨⟨(z : X), hzA⟩, rfl⟩
    have hlocal : TauCeti.topologicalKrullDimAt _ (f z) ≤ topologicalKrullDim W := by
      simp only [← HodgeAtoms.SmoothArtin.openNeighbourhoodKrullDimension_eq_TauCeti]
      exact iInf_le_of_le W (iInf_le_of_le hyW le_rfl)
    calc
      TauCeti.topologicalKrullDimAt _ (f z) + ((d : ℕ∞) : WithBot ℕ∞)
          ≤ topologicalKrullDim W + ((d : ℕ∞) : WithBot ℕ∞) :=
        add_le_add hlocal le_rfl
      _ ≤ topologicalKrullDim A :=
        HodgeAtoms.SmoothArtin.flat_image_dimension_lower_bound A.toScheme Y
          inferInstance hY g inferInstance inferInstance d hg
      _ ≤ topologicalKrullDim U :=
        (Topology.IsEmbedding.inclusion
          (show (A : Set X) ⊆ U from inf_le_left)).isInducing.topologicalKrullDim_le
