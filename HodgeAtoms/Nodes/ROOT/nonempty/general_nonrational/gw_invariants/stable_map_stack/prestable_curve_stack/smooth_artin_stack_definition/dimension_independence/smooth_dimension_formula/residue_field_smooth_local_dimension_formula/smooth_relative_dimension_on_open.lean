module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.Topology.KrullDimension.Local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.local_dimension.local_dim_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.open_local_dimension_transport
import TauCeti.RingTheory.Smooth.KrullDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits


/-- For a finite-type algebra over a field, if every minimal-prime component has dimension `d`,
every nonempty open subset of its prime spectrum has topological Krull dimension `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension.field_smooth_algebra_local_dimension.nonempty_open_pure_dimension.noetherian_open_dimension_from_components"]
theorem noetherian_open_dimension_from_components
    (k : Type*) [Field k] (R : Type*) [CommRing R] [Algebra k R]
    (hFiniteType : Algebra.FiniteType k R) (d : ℕ)
    (hcomponents : ∀ p : Ideal R, p ∈ minimalPrimes R →
      ringKrullDim (R ⧸ p) = ((d : ℕ∞) : WithBot ℕ∞))
    (U : TopologicalSpace.Opens (PrimeSpectrum R)) (hU : ∃ q, q ∈ U) :
    topologicalKrullDim U = ((d : ℕ∞) : WithBot ℕ∞) := by
  classical
  let : Algebra.FiniteType k R := hFiniteType
  have hdimR : ringKrullDim R ≤ ((d : ℕ∞) : WithBot ℕ∞) := by
    change Order.krullDim (PrimeSpectrum R) ≤ _
    refine iSup_le fun l => ?_
    obtain ⟨p, hp, hphead⟩ :=
      Ideal.exists_minimalPrimes_le (J := l.head.asIdeal) bot_le
    let e := p.primeSpectrumQuotientOrderIsoZeroLocus
    let lp : LTSeries (PrimeSpectrum.zeroLocus (R := R) p) :=
      ⟨l.length, fun i => ⟨l i, hphead.trans (l.head_le i)⟩, fun i => l.step i⟩
    have hlength := Order.LTSeries.length_le_krullDim (lp.map e.symm e.symm.strictMono)
    exact hlength.trans (hcomponents p hp).le
  apply le_antisymm
  · exact (topologicalKrullDim_subspace_le (PrimeSpectrum R) U).trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).le.trans hdimR)
  · obtain ⟨q, hq⟩ := hU
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (J := q.asIdeal) bot_le
    let Z : Set (PrimeSpectrum R) := PrimeSpectrum.zeroLocus p
    have hZ : IsIrreducible Z :=
      (PrimeSpectrum.isIrreducible_zeroLocus_iff_of_radical p hp.1.1.isRadical).mpr hp.1.1
    have hZc : IsClosed Z := PrimeSpectrum.isClosed_zeroLocus (p : Set R)
    have hZU : (Z ∩ (U : Set (PrimeSpectrum R))).Nonempty := ⟨q, hpq, hq⟩
    have hinter := TauCeti.topologicalKrullDim_inter_eq_of_finiteType k hZ hZc U.isOpen hZU
    let i := PrimeSpectrum.comap (Ideal.Quotient.mk p)
    have hi : Topology.IsClosedEmbedding i :=
      PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
    have hrange : Set.range i = Z := by
      rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective,
        Ideal.mk_ker]
    have hdimZ : topologicalKrullDim Z = ((d : ℕ∞) : WithBot ℕ∞) := by
      calc
        topologicalKrullDim Z = topologicalKrullDim (PrimeSpectrum (R ⧸ p)) :=
          ((hi.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr hrange)).symm.isHomeomorph
            |>.topologicalKrullDim_eq
        _ = ringKrullDim (R ⧸ p) := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _
        _ = ((d : ℕ∞) : WithBot ℕ∞) := hcomponents p hp
    rw [← hdimZ, ← hinter]
    exact (Topology.IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le

/-- Every nonempty open subset of the spectrum of a standard smooth algebra over a field has
the algebra's relative dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension.field_smooth_algebra_local_dimension.nonempty_open_pure_dimension"]
theorem field_smooth_algebra_nonempty_open_dimension
    (k : Type*) [Field k] (B : CommRingCat) (d : ℕ) [Algebra k B]
    (_hB : Algebra.IsStandardSmoothOfRelativeDimension d k B)
    (U : TopologicalSpace.Opens (PrimeSpectrum B)) (hU : ∃ q, q ∈ U) :
    topologicalKrullDim U = ((d : ℕ∞) : WithBot ℕ∞) := by
  have hstandard : Algebra.IsStandardSmooth k B :=
    @Algebra.IsStandardSmoothOfRelativeDimension.isStandardSmooth d k B _ _ _ _hB
  have hfinitePresentation : Algebra.FinitePresentation k B :=
    @Algebra.IsStandardSmooth.finitePresentation k B _ _ _ hstandard
  have hfiniteType : Algebra.FiniteType k B :=
    @Algebra.FiniteType.of_finitePresentation k B _ _ _ hfinitePresentation
  apply noetherian_open_dimension_from_components k B hfiniteType d ?_ U hU
  intro p hp
  have := _hB
  exact_mod_cast TauCeti.ringKrullDim_quotient_of_isStandardSmoothOfRelativeDimension k d hp

/-- A standard smooth algebra over a field has the expected topological local dimension at
every point of its spectrum. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension.field_smooth_algebra_local_dimension"]
theorem field_smooth_algebra_local_dimension
    (k : Type*) [Field k] (B : CommRingCat) (d : ℕ) [Algebra k B]
    (hB : Algebra.IsStandardSmoothOfRelativeDimension d k B) (q : PrimeSpectrum B) :
    TauCeti.topologicalKrullDimAt _ q = ((d : ℕ∞) : WithBot ℕ∞) := by
  classical
  simp only [← HodgeAtoms.SmoothArtin.openNeighbourhoodKrullDimension_eq_TauCeti]
  apply le_antisymm
  · refine iInf_le_of_le ⊤ ?_
    refine iInf_le_of_le (by simp) ?_
    exact (field_smooth_algebra_nonempty_open_dimension k B d hB ⊤ ⟨q, by simp⟩).le
  · refine le_iInf fun U => le_iInf fun hq => ?_
    exact (field_smooth_algebra_nonempty_open_dimension k B d hB U ⟨q, hq⟩).ge

/-- The affine coordinate ring of the source chart, base-changed to the residue field at its
image point, gives an open chart of the scheme-theoretic fiber containing the canonical point. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension.affine_residue_fiber_chart.canonical_tensor_fiber_open_chart"]
theorem canonical_tensor_fiber_open_chart.{u}
    (X Y : Scheme.{u}) (f : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) (z : V) :
    let KCat := Y.residueField (f z)
    let K : Type u := ↑KCat
    let s : Spec KCat ⟶ Y := Y.fromSpecResidueField (f z)
    let P := pullback f s
    let z_y : P :=
      pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
        (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
        (default : Spec (X.residueField z))
    let A : Type u := ↑(Γ(Y, U))
    let S : Type u := ↑(Γ(X, V))
    letI : Algebra A K := (Y.evaluation U (f z) (e z.property)).hom.toAlgebra
    letI : Algebra A S := (f.appLE U V e).hom.toAlgebra
    ∃ (g : Spec (CommRingCat.of (TensorProduct A K S)) ⟶ P),
      IsOpenImmersion g ∧
        ∃ q : Spec (CommRingCat.of (TensorProduct A K S)), g q = z_y := by
  dsimp only
  let KCat := Y.residueField (f z)
  let K : Type u := ↑KCat
  let s : Spec KCat ⟶ Y := Y.fromSpecResidueField (f z)
  let P := pullback f s
  let z_y : P :=
    pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
      (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
      (default : Spec (X.residueField z))
  let A : Type u := ↑(Γ(Y, U))
  let S : Type u := ↑(Γ(X, V))
  let : Algebra A K := (Y.evaluation U (f z) (e z.property)).hom.toAlgebra
  let : Algebra A S := (f.appLE U V e).hom.toAlgebra
  let iA : Spec (CommRingCat.of A) ⟶ Y := hU.fromSpec
  let iV : Spec (CommRingCat.of S) ⟶ X := hV.fromSpec
  let mK : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (Y.evaluation U (f z) (e z.property))
  let mS : Spec (CommRingCat.of S) ⟶ Spec (CommRingCat.of A) :=
    Spec.map (f.appLE U V e)
  have hK : mK ≫ iA = s := by
    change Spec.map (Y.evaluation U (f z) (e z.property)) ≫ hU.fromSpec =
      Y.fromSpecResidueField (f z)
    have hx : f z ∈ U := e z.property
    rw [Scheme.fromSpecResidueField, ← hU.fromSpecStalk_eq_fromSpecStalk hx]
    change Spec.map (Y.presheaf.germ U (f z) hx ≫ Y.residue (f z)) ≫ hU.fromSpec =
      Spec.map (Y.residue (f z)) ≫ Spec.map (Y.presheaf.germ U (f z) hx) ≫ hU.fromSpec
    rw [Spec.map_comp]
    cat_disch
  have hS : mS ≫ iA = iV ≫ f := by
    change Spec.map (f.appLE U V e) ≫ hU.fromSpec = hV.fromSpec ≫ f
    calc
      Spec.map (f.appLE U V e) ≫ hU.fromSpec =
          (hV.isoSpec.inv ≫ V.toSpecΓ) ≫ Spec.map (f.appLE U V e) ≫ hU.fromSpec := by simp
      _ = hV.isoSpec.inv ≫ (V.toSpecΓ ≫ Spec.map (f.appLE U V e)) ≫ hU.fromSpec := by
        cat_disch
      _ = hV.isoSpec.inv ≫ (f.resLE U V e ≫ U.toSpecΓ) ≫ hU.fromSpec := by
        rw [Scheme.Opens.toSpecΓ_SpecMap_appLE]
      _ = hV.isoSpec.inv ≫ f.resLE U V e ≫ U.toSpecΓ ≫ hU.fromSpec := by
        cat_disch
      _ = hV.isoSpec.inv ≫ f.resLE U V e ≫ U.ι := by
        rw [IsAffineOpen.toSpecΓ_fromSpec]
      _ = hV.fromSpec ≫ f := by
        rw [Scheme.Hom.resLE_comp_ι]
        rfl
  let m1 := pullback.map mK mS s (iV ≫ f) (𝟙 _) (𝟙 _) iA hK hS
  let m2 := pullback.map (iV ≫ f) s f s iV (𝟙 _) (𝟙 _) (by simp) (by simp)
  let : IsOpenImmersion iA := by dsimp [iA]; infer_instance
  let : IsOpenImmersion iV := by dsimp [iV]; infer_instance
  have hm1 : IsOpenImmersion m1 := by
    dsimp [m1]
    exact Scheme.pullback_map_isOpenImmersion mK mS s (iV ≫ f) (𝟙 _) (𝟙 _) iA hK hS
  have hm2 : IsOpenImmersion m2 := by
    dsimp [m2]
    infer_instance
  let e12 := pullbackSymmetry s (iV ≫ f)
  have hpre : z_y ∈ Set.range m2 := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_map (iV ≫ f) s f s iV (𝟙 _) (𝟙 _) (by simp) (by simp)]
    constructor
    · change pullback.fst f s z_y ∈ Set.range hV.fromSpec
      rw [IsAffineOpen.range_fromSpec hV]
      change pullback.fst f s
        ((pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
          (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm))
          (default : Spec (X.residueField z))) ∈ V
      rw [← Scheme.Hom.comp_apply, pullback.lift_fst, Scheme.fromSpecResidueField_apply]
      exact z.property
    · exact ⟨pullback.snd f s z_y, rfl⟩
  obtain ⟨z₁, hz₁⟩ := hpre
  let z₀ := e12.inv z₁
  have hz₀ : z₀ ∈ Set.range m1 := by
    rw [AlgebraicGeometry.Scheme.Pullback.range_map mK mS s (iV ≫ f) (𝟙 _) (𝟙 _) iA hK hS]
    constructor
    · exact ⟨pullback.fst s (iV ≫ f) z₀, rfl⟩
    · exact ⟨pullback.snd s (iV ≫ f) z₀, rfl⟩
  obtain ⟨r, hr⟩ := hz₀
  let iso := pullbackSpecIso A K S
  let m := m1 ≫ e12.hom ≫ m2
  let g := iso.inv ≫ m
  refine ⟨g, ?_, iso.hom r, ?_⟩
  · dsimp [g, m, m1, m2, iso]
    infer_instance
  · change (iso.inv ≫ m) (iso.hom r) = z_y
    simp [m, z₀, e12, ← Scheme.Hom.comp_apply, hr, hz₁]

/-- The canonical point in the residue-field fiber has an affine chart obtained by base-changing
the given standard smooth affine chart; the chart is open around the point and preserves its
topological local dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension.affine_residue_fiber_chart"]
theorem affine_residue_fiber_chart
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) (d : ℕ)
    (hstandard : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d)
    (z : V) :
    let K := Y.residueField (f z)
    let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
    let P := pullback f s
    let z_y : P :=
      pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
        (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
        (default : Spec (X.residueField z))
    ∃ (B : CommRingCat) (_ : Algebra K B),
      Algebra.IsStandardSmoothOfRelativeDimension d K B ∧
      ∃ (g : Spec B ⟶ P), IsOpenImmersion g ∧
        ∃ q : Spec B, g q = z_y ∧
          TauCeti.topologicalKrullDimAt _ z_y = TauCeti.topologicalKrullDimAt _ q := by
  dsimp only
  have _hX : IsLocallyNoetherian X := hX
  have _hY : IsLocallyNoetherian Y := hY
  let K := Y.residueField (f z)
  let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
  let P := pullback f s
  let z_y : P :=
    pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
      (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
      (default : Spec (X.residueField z))
  let KUnderlying := ↑K
  let A := ↑(Γ(Y, U))
  let S := ↑(Γ(X, V))
  have hfzU : f z ∈ U := e z.property
  let φ := (f.appLE U V e).hom
  let : Algebra A S := φ.toAlgebra
  let : Algebra A KUnderlying := (Y.evaluation U (f z) hfzU).hom.toAlgebra
  let B : CommRingCat := CommRingCat.of (TensorProduct A KUnderlying S)
  have hstandardAlgebra : Algebra.IsStandardSmoothOfRelativeDimension d A S :=
    hstandard.toAlgebra
  have hstandardFiber : Algebra.IsStandardSmoothOfRelativeDimension d KUnderlying B := by
    dsimp [B]
    let : Algebra.IsStandardSmoothOfRelativeDimension d A S := hstandardAlgebra
    infer_instance
  obtain ⟨g, hg, q, hq⟩ :=
    canonical_tensor_fiber_open_chart X Y f U hU V hV e z
  refine ⟨B, inferInstance, hstandardFiber, g, hg, q, hq, ?_⟩
  rw [← hq]
  let hImage : Spec B ≃ₜ Set.range g := g.isOpenEmbedding.toHomeomorph
  have hlocalHomeo :
      TauCeti.topologicalKrullDimAt _ q = TauCeti.topologicalKrullDimAt _ (hImage q) := by
    simp only [← HodgeAtoms.SmoothArtin.openNeighbourhoodKrullDimension_eq_TauCeti]
    apply le_antisymm
    · refine le_iInf fun W => le_iInf fun hxW => ?_
      let V : TopologicalSpace.Opens (Spec B) :=
        ⟨hImage ⁻¹' (W : Set (Set.range g)), W.2.preimage hImage.continuous⟩
      have hxV : q ∈ V := by simpa [V] using hxW
      have hdim : topologicalKrullDim V = topologicalKrullDim W := by
        exact IsHomeomorph.topologicalKrullDim_eq _
          ((hImage.subtype (by intro y; rfl)).isHomeomorph)
      calc
        (⨅ (V : TopologicalSpace.Opens (Spec B)) (_ : q ∈ V), topologicalKrullDim V) ≤
            topologicalKrullDim V := iInf_le_of_le V (iInf_le_of_le hxV le_rfl)
        _ = topologicalKrullDim W := hdim
    · refine le_iInf fun V => le_iInf fun hxV => ?_
      let W : TopologicalSpace.Opens (Set.range g) :=
        ⟨hImage '' (V : Set (Spec B)), hImage.isOpenMap _ V.2⟩
      have hxW : hImage q ∈ W := ⟨q, hxV, rfl⟩
      have hiff : ∀ x : Spec B, x ∈ V ↔ hImage x ∈ W := by
        intro x
        constructor
        · intro hx
          exact ⟨x, hx, rfl⟩
        · rintro ⟨y, hy, hxy⟩
          exact (hImage.injective hxy).symm ▸ hy
      let hVW : V ≃ₜ W := hImage.subtype hiff
      have hdim : topologicalKrullDim V = topologicalKrullDim W := by
        exact IsHomeomorph.topologicalKrullDim_eq _
          hVW.isHomeomorph
      calc
        (⨅ (W : TopologicalSpace.Opens (Set.range g)) (_ : hImage q ∈ W),
            topologicalKrullDim W) ≤ topologicalKrullDim W :=
          iInf_le_of_le W (iInf_le_of_le hxW le_rfl)
        _ = topologicalKrullDim V := hdim.symm
  have hqRange : g q ∈ g.opensRange := ⟨q, rfl⟩
  calc
    TauCeti.topologicalKrullDimAt _ (g q) =
        TauCeti.topologicalKrullDimAt _ (⟨g q, hqRange⟩ : g.opensRange) :=
      HodgeAtoms.SmoothArtin.open_local_dimension_transport g.opensRange ⟨g q, hqRange⟩
    _ = TauCeti.topologicalKrullDimAt _ (hImage q) := rfl
    _ = TauCeti.topologicalKrullDimAt _ q := hlocalHomeo.symm

/-- On an affine chart of a smooth morphism with standard relative dimension `d`,
every point of its residue-field fiber has local dimension `d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open.standard_smooth_fiber_local_dimension"]
theorem standard_smooth_fiber_local_dimension
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (U : Y.Opens) (hU : IsAffineOpen U)
    (V : X.Opens) (hV : IsAffineOpen V) (e : V ≤ f ⁻¹ᵁ U) (d : ℕ)
    (hstandard : (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d)
    (z : V) :
    let K := Y.residueField (f z)
    let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
    let P := pullback f s
    let z_y : P :=
      pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
        (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
        (default : Spec (X.residueField z))
    TauCeti.topologicalKrullDimAt _ z_y = ((d : ℕ∞) : WithBot ℕ∞) := by
  obtain ⟨B, hKB, hB, g, hg, q, hq, hlocal⟩ :=
    affine_residue_fiber_chart X Y hX hY f U hU V hV e d hstandard z
  exact hlocal.trans
    (field_smooth_algebra_local_dimension (Y.residueField (f z)) B d hB q)

/-- After restricting a smooth morphism to suitable affine neighborhoods of a given point,
its restriction is standard smooth of a natural-number relative dimension. That same number
is the local dimension at every canonical point of the residue-field fibers on the source
neighborhood. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.dimension_independence.smooth_dimension_formula.residue_field_smooth_local_dimension_formula.smooth_relative_dimension_on_open"]
theorem smooth_relative_dimension_on_open
    (X Y : Scheme) (hX : IsLocallyNoetherian X) (hY : IsLocallyNoetherian Y)
    (f : X ⟶ Y) (hf : Smooth f) (x : X) :
    ∃ (d : ℕ) (U : Y.Opens) (_ : IsAffineOpen U)
      (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
      (e : V ≤ f ⁻¹ᵁ U),
      (f.appLE U V e).hom.IsStandardSmoothOfRelativeDimension d ∧
      Flat f ∧ LocallyOfFiniteType f ∧
      ∀ z : V,
        let K := Y.residueField (f z)
        let s : Spec K ⟶ Y := Y.fromSpecResidueField (f z)
        let P := pullback f s
        let z_y : P :=
          pullback.lift (X.fromSpecResidueField z) (Spec.map (f.residueFieldMap z))
            (by exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f z).symm)
            (default : Spec (X.residueField z))
        TauCeti.topologicalKrullDimAt _ z_y = ((d : ℕ∞) : WithBot ℕ∞) := by
  classical
  obtain ⟨U, hU, V, hV, hxV, e, hstandard⟩ :=
    @Smooth.exists_isStandardSmooth _ _ f hf x
  let φ := (f.appLE U V e).hom
  let : Algebra (Γ(Y, U)) (Γ(X, V)) := φ.toAlgebra
  have hstandardAlgebra : Algebra.IsStandardSmooth (Γ(Y, U)) (Γ(X, V)) :=
    hstandard.toAlgebra
  obtain ⟨ι, σ, hσ, hι, hP⟩ := hstandardAlgebra.out
  let P := hP.some
  let d : ℕ := P.dimension
  have hstandardDimension : φ.IsStandardSmoothOfRelativeDimension d := by
    change @Algebra.IsStandardSmoothOfRelativeDimension d _ _ _ _ φ.toAlgebra
    exact ⟨⟨ι, σ, hσ, hι, P, rfl⟩⟩
  have hflat : Flat f := {
    flat_appLE := by
      intro U hU V hV e
      exact (@Smooth.smooth_appLE _ _ f hf U hU V hV e).flat
  }
  have hlft : LocallyOfFiniteType f := {
    finiteType_appLE := by
      intro U hU V hV e
      exact RingHom.FiniteType.of_finitePresentation
        (@Smooth.smooth_appLE _ _ f hf U hU V hV e).finitePresentation
  }
  refine ⟨d, U, hU, V, hV, hxV, e, hstandardDimension, hflat, hlft, ?_⟩
  intro z
  exact standard_smooth_fiber_local_dimension X Y hX hY f U hU V hV e d
    hstandardDimension z
