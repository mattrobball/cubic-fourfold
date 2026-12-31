module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.normalization_exact_sequence.two_branches_and_residue_maps.two_primes_over
public import Hironaka.Scheme.Smooth.GraphPoint
public import TauCeti.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Normalization.Normal
public import TauCeti.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.Nagata

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- A finite `R`-algebra `T` embedded in a ring `S` whose elements are detected by finitely many
field-valued maps, each a field of fractions of `R` and separated on `R`, has a common denominator
in `R` that is a nonzerodivisor on `T`. -/
theorem conductor_of_generic_values {R T S ι : Type*} [CommRing R] [CommRing T] [CommRing S]
    [Finite ι] [Algebra R T] [Module.Finite R T] (θ : T →+* S) (hθ : Function.Injective θ)
    (K : ι → Type*) [∀ i, Field (K i)] (ε : ∀ i, S →+* K i)
    (hε : ∀ s, (∀ i, ε i s = 0) → s = 0)
    (hfrac : ∀ i (x : K i), ∃ a b : R, ε i (θ (algebraMap R T b)) ≠ 0 ∧
      x * ε i (θ (algebraMap R T b)) = ε i (θ (algebraMap R T a)))
    (hsep : ∀ i j, i ≠ j → ∃ d : R, ε i (θ (algebraMap R T d)) ≠ 0 ∧
      ε j (θ (algebraMap R T d)) = 0) :
    ∃ c : R, algebraMap R T c ∈ nonZeroDivisors T ∧
      ∀ t : T, ∃ a : R, algebraMap R T c * t = algebraMap R T a := by
  classical
  cases nonempty_fintype ι
  let ρ : ∀ i, R →+* K i := fun i => (ε i).comp (θ.comp (algebraMap R T))
  have hρ : ∀ i r, ρ i r = ε i (θ (algebraMap R T r)) := fun _ _ => rfl
  have hD : ∀ i, ∃ d : R, ρ i d ≠ 0 ∧ ∀ j, j ≠ i → ρ j d = 0 := by
    intro i
    choose! d hd1 hd2 using hsep i
    refine ⟨∏ j ∈ Finset.univ.erase i, d j, ?_, fun j hj => ?_⟩
    · rw [map_prod, Finset.prod_ne_zero_iff]
      exact fun j hj => hd1 j (Finset.ne_of_mem_erase hj).symm
    · rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)
        (hd2 j hj.symm)
  choose D hD1 hD2 using hD
  have hone : ∀ t : T, ∃ c a : R, (∀ i, ρ i c ≠ 0) ∧
      algebraMap R T c * t = algebraMap R T a := by
    intro t
    choose a b hb hab using fun i => hfrac i (ε i (θ t))
    have hsum : ∀ (f : ι → R) (j : ι), ρ j (∑ i, D i * f i) = ρ j (D j) * ρ j (f j) := by
      intro f j
      rw [map_sum, Finset.sum_eq_single j]
      · rw [map_mul]
      · intro i _ hij
        rw [map_mul, hD2 i j hij.symm, zero_mul]
      · simp
    refine ⟨∑ i, D i * b i, ∑ i, D i * a i, fun j => ?_, ?_⟩
    · rw [hsum]
      exact mul_ne_zero (hD1 j) (hb j)
    · apply hθ
      rw [← sub_eq_zero, ← map_sub]
      refine hε _ fun j => ?_
      rw [map_sub, map_sub, map_mul, map_mul, ← hρ, ← hρ, hsum, hsum, sub_eq_zero]
      have := hab j
      rw [← hρ, ← hρ] at this
      rw [← this]
      ring
  have hnzd : ∀ c : R, (∀ i, ρ i c ≠ 0) → algebraMap R T c ∈ nonZeroDivisors T := by
    intro c hc
    refine mem_nonZeroDivisors_iff_right.2 fun y hy => hθ ?_
    rw [map_zero]
    refine hε _ fun i => ?_
    have h0 := congrArg (fun z => ε i (θ z)) hy
    simp only [map_mul, map_zero] at h0
    exact (mul_eq_zero.1 h0).resolve_right (hc i)
  choose C A hC hCA using hone
  obtain ⟨s, hs⟩ := (Module.Finite.fg_top : (⊤ : Submodule R T).FG)
  refine ⟨∏ t ∈ s, C t, hnzd _ fun i => ?_, fun t => ?_⟩
  · rw [map_prod, Finset.prod_ne_zero_iff]
    exact fun t _ => hC t i
  · have ht : t ∈ Submodule.span R (s : Set T) := by rw [hs]; trivial
    induction ht using Submodule.span_induction with
    | mem x hx =>
      refine ⟨(∏ t ∈ s.erase x, C t) * A x, ?_⟩
      rw [← Finset.mul_prod_erase s C hx, map_mul, map_mul, ← hCA x]
      ring
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [mul_add, ha, hb, map_add]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      refine ⟨r * a, ?_⟩
      rw [Algebra.smul_def, map_mul, ← ha]
      ring

/-- The relative normalization of the map from the coproduct of the residue-field spectra at the
generic points of the irreducible components of a Noetherian scheme is normal, and that map is
affine. -/
theorem generic_coproduct_normalization_isNormal (D : Scheme.{u}) [IsNoetherian D]
    [QuasiCompact (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))]
    [QuasiSeparated (Sigma.desc (fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint))] :
    TauCeti.AlgebraicGeometry.IsNormalScheme (Scheme.Hom.normalization
      (Sigma.desc (fun Z : irreducibleComponents D =>
        D.fromSpecResidueField Z.property.1.genericPoint))) := by
  classical
  let g := Sigma.desc (fun Z : irreducibleComponents D =>
    D.fromSpecResidueField Z.property.1.genericPoint)
  let ι := {W : Set D // W ∈ irreducibleComponents D}
  have : Finite ι := finite_irreducibleComponents_of_isNoetherian.to_subtype
  have : ∀ i : ι,
      IsAffineHom (D.fromSpecResidueField (IsIrreducible.genericPoint i.property.1)) := by
    intro i
    refine ⟨fun U hU => ?_⟩
    let η : D := IsIrreducible.genericPoint i.property.1
    by_cases hη : η ∈ U
    · rw [Scheme.fromSpecResidueField_preimage_eq_top η hη]
      exact isAffineOpen_top _
    · have hbot : D.fromSpecResidueField η ⁻¹ᵁ U = ⊥ := by
        ext y
        constructor
        · intro hy
          have hy' : D.fromSpecResidueField η y ∈ U := by
            simpa [Scheme.Hom.mem_preimage] using hy
          rw [Scheme.fromSpecResidueField_apply] at hy'
          exact (hη hy').elim
        · intro hy
          simp at hy
      rw [hbot]
      exact isAffineOpen_bot _
  let famSch : ι → Scheme.{u} := fun i =>
    Spec (D.residueField (IsIrreducible.genericPoint i.property.1))
  let S := ∐ famSch
  have hcover : (⨆ i, (Sigma.ι famSch i).opensRange) = (⊤ : S.Opens) := by
    apply le_antisymm le_top
    intro x _
    let p := (sigmaMk famSch).symm x
    have hxι : (Sigma.ι famSch p.fst) p.snd = x := by
      have h : sigmaMk famSch ⟨p.fst, p.snd⟩ = x := (sigmaMk famSch).apply_symm_apply x
      simpa only [sigmaMk_mk] using h
    exact (TopologicalSpace.Opens.mem_iSup).mpr
      ⟨p.fst, (Scheme.Hom.mem_opensRange).mpr ⟨p.snd, hxι⟩⟩
  have : IsAffineHom g := by
    refine ⟨fun W hW => ?_⟩
    let fam : ι → S.Opens := fun i => (Sigma.ι famSch i).opensRange ⊓ (g ⁻¹ᵁ W)
    have hsup : (⨆ i, fam i) = g ⁻¹ᵁ W := by
      apply le_antisymm
      · exact iSup_le fun _ => inf_le_right
      · intro x hx
        have hxTop : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : S.Opens) := by
          rw [hcover]
          trivial
        obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hxTop
        exact (TopologicalSpace.Opens.mem_iSup).mpr ⟨i, ⟨hi, hx⟩⟩
    have haff : ∀ i, IsAffineOpen (fam i) := by
      intro i
      let fi := D.fromSpecResidueField (IsIrreducible.genericPoint i.property.1)
      have : IsAffineHom fi := inferInstance
      have hpre : IsAffineOpen (fi ⁻¹ᵁ W) := hW.preimage fi
      have himage : (Sigma.ι famSch i) ''ᵁ (fi ⁻¹ᵁ W) = fam i := by
        have hcomp : Sigma.ι famSch i ≫ g = fi :=
          Sigma.ι_comp_desc
            (fun j : ι => D.fromSpecResidueField (IsIrreducible.genericPoint j.property.1)) i
        rw [← hcomp, Scheme.Hom.comp_preimage]
        exact Scheme.Hom.image_preimage_eq_opensRange_inf (Sigma.ι famSch i) (g ⁻¹ᵁ W)
      rw [← himage]
      exact hpre.image_of_isOpenImmersion (Sigma.ι famSch i)
    have hdisj : Pairwise (Function.onFun Disjoint fam) := by
      intro i j hij
      exact Disjoint.mono inf_le_left inf_le_left
        (disjoint_opensRange_sigmaι famSch i j hij)
    rw [← hsup]
    exact IsAffineOpen.iSup_of_disjoint haff hdisj
  let cov : S.OpenCover :=
    Scheme.Cover.mkOfCovers ι famSch (fun i => Sigma.ι famSch i) (fun x => by
      have hx : x ∈ (⨆ i, (Sigma.ι famSch i).opensRange : S.Opens) := by
        rw [hcover]
        trivial
      obtain ⟨i, hi⟩ := (TopologicalSpace.Opens.mem_iSup).mp hx
      obtain ⟨y, rfl⟩ := (Scheme.Hom.mem_opensRange).mp hi
      exact ⟨i, y, rfl⟩)
  have : IsLocallyNoetherian S :=
    (isLocallyNoetherian_iff_openCover cov).mpr fun i => by
      have : IsLocallyNoetherian (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  have : TauCeti.AlgebraicGeometry.IsNormalScheme S :=
    (TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover cov).mpr fun i => by
      have : TauCeti.AlgebraicGeometry.IsNormalScheme (famSch i) := inferInstance
      simpa only [cov, Scheme.Cover.mkOfCovers] using this
  exact Scheme.Hom.isNormalScheme_normalization g

/-- On an affine open `U` of a reduced Noetherian scheme, the map from sections on `U` to sections
of the normalization (in the generic residue-field coproduct) over `U` is injective and has a
common denominator that is a nonzerodivisor on the sections of the normalization. -/
theorem normalization_chart_conductor (D : Scheme.{u}) [IsReduced D] [IsNoetherian D]
    (g : (∐ fun Z : irreducibleComponents D =>
      Spec (D.residueField Z.property.1.genericPoint)) ⟶ D)
    (hg : g = Sigma.desc fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    [QuasiCompact g] [QuasiSeparated g] [IsFinite g.fromNormalization]
    {U : D.Opens} (hU : IsAffineOpen U) :
    Function.Injective (g.fromNormalization.app U).hom ∧
    ∃ c : Γ(D, U), (g.fromNormalization.app U).hom c ∈
        nonZeroDivisors Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) ∧
      ∀ t : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U), ∃ a : Γ(D, U),
        (g.fromNormalization.app U).hom c * t = (g.fromNormalization.app U).hom a := by
  classical
  let fam : irreducibleComponents D → Scheme.{u} := fun Z =>
    Spec (D.residueField Z.property.1.genericPoint)
  have hι : ∀ Z, Sigma.ι fam Z ≫ g = D.fromSpecResidueField Z.property.1.genericPoint := by
    intro Z
    rw [hg]
    exact Sigma.ι_comp_desc _ Z
  have hXred : IsReduced (∐ fam) := by
    apply +allowSynthFailures @IsReduced.of_openCover (𝒰 := sigmaOpenCover fam)
    intro i
    rw [show (sigmaOpenCover fam).X i = fam i from rfl]
    exact (affine_isReduced_iff _).2 inferInstance
  have : Finite (irreducibleComponents D) :=
    finite_irreducibleComponents_of_isNoetherian.to_subtype
  let pt : ∀ Z, fam Z := fun Z => IsLocalRing.closedPoint (D.residueField Z.property.1.genericPoint)
  have hptu : ∀ Z (y : fam Z), y = pt Z := fun Z y =>
    Subsingleton.elim (α := PrimeSpectrum (D.residueField Z.property.1.genericPoint)) y (pt Z)
  let xp : irreducibleComponents D → (∐ fam : Scheme.{u}) := fun Z => Sigma.ι fam Z (pt Z)
  have hgx : ∀ Z, g (xp Z) = Z.property.1.genericPoint := by
    intro Z
    change g (Sigma.ι fam Z (pt Z)) = _
    rw [← Scheme.Hom.comp_apply, hι, Scheme.fromSpecResidueField_apply]
  have hcov : ∀ x : (∐ fam : Scheme.{u}), ∃ Z, x = xp Z := by
    intro x
    let p := (sigmaMk fam).symm x
    have hx : (Sigma.ι fam p.fst) p.snd = x := by
      have h : sigmaMk fam ⟨p.fst, p.snd⟩ = x := (sigmaMk fam).apply_symm_apply x
      simpa only [sigmaMk_mk] using h
    refine ⟨p.fst, ?_⟩
    rw [← hx, hptu p.fst p.snd]
  let _ := (g.app U).hom.toAlgebra
  let θ : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) →+* Γ(∐ fam, g ⁻¹ᵁ U) :=
    (integralClosure Γ(D, U) Γ(∐ fam, g ⁻¹ᵁ U)).val.toRingHom.comp
      (g.normalizationObjIso hU).hom.hom
  have hθ : Function.Injective θ := by
    intro a b hab
    have h1 : (g.normalizationObjIso hU).hom.hom a = (g.normalizationObjIso hU).hom.hom b :=
      Subtype.ext hab
    exact (g.normalizationObjIso hU).commRingCatIsoToRingEquiv.injective h1
  have hθφ : ∀ r, θ ((g.fromNormalization.app U).hom r) = (g.app U).hom r := by
    intro r
    rw [g.fromNormalization_app hU]
    change ((g.normalizationObjIso hU).hom.hom ((g.normalizationObjIso hU).inv.hom
      (algebraMap _ _ r))).1 = _
    rw [← CommRingCat.comp_apply, Iso.inv_hom_id]
    rfl
  let Idx := {Z : irreducibleComponents D // g (xp Z) ∈ U}
  let ε : ∀ Z : Idx, Γ(∐ fam, g ⁻¹ᵁ U) →+* (∐ fam : Scheme.{u}).residueField (xp Z.1) :=
    fun Z => ((∐ fam : Scheme.{u}).evaluation (g ⁻¹ᵁ U) (xp Z.1) Z.2).hom
  have hval : ∀ (Z : Idx) (r : Γ(D, U)), ε Z (θ ((g.fromNormalization.app U).hom r)) =
      (g.residueFieldMap (xp Z.1)).hom ((D.evaluation U (g (xp Z.1)) Z.2).hom r) := by
    intro Z r
    rw [hθφ]
    exact (Scheme.evaluation_naturality_apply g (xp Z.1) Z.2 r).symm
  have hressurj : ∀ Z, Function.Surjective (g.residueFieldMap (xp Z)).hom := by
    intro Z
    have : SurjectiveOnStalks (Sigma.ι fam Z ≫ g) := by
      rw [hι]
      infer_instance
    have hiso : IsIso (g.residueFieldMap (Sigma.ι fam Z (pt Z))) :=
      isIso_residueFieldMap_of_comp (Sigma.ι fam Z) g (pt Z)
    have hiso' : IsIso (g.residueFieldMap (xp Z)) := hiso
    exact (asIso (g.residueFieldMap (xp Z))).commRingCatIsoToRingEquiv.surjective
  have hne_iff : ∀ (Z : Idx) (r : Γ(D, U)),
      (g.residueFieldMap (xp Z.1)).hom ((D.evaluation U (g (xp Z.1)) Z.2).hom r) ≠ 0 ↔
        g (xp Z.1) ∈ D.basicOpen r := by
    intro Z r
    rw [map_ne_zero]
    exact Scheme.evaluation_ne_zero_iff_mem_basicOpen D _ Z.2 r
  have hgenmem : ∀ Z : irreducibleComponents D,
      IsGenericPoint Z.property.1.genericPoint Z.1 := fun Z =>
    Z.property.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents _ Z.2)
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro r hr
    rw [← basicOpen_eq_bot_iff, eq_bot_iff]
    intro y hy
    exfalso
    have hyU : y ∈ U := D.basicOpen_le r hy
    let Z : irreducibleComponents D :=
      ⟨irreducibleComponent y, irreducibleComponent_mem_irreducibleComponents y⟩
    have hspec : Z.property.1.genericPoint ⤳ y :=
      (hgenmem Z).specializes mem_irreducibleComponent
    have hηr : Z.property.1.genericPoint ∈ D.basicOpen r :=
      hspec.mem_open (D.basicOpen r).isOpen hy
    have hηU : Z.property.1.genericPoint ∈ U := hspec.mem_open U.isOpen hyU
    have hgU : g (xp Z) ∈ U := by rw [hgx]; exact hηU
    have h0 := hval ⟨Z, hgU⟩ r
    rw [hr, map_zero, map_zero] at h0
    have hmem : g (xp Z) ∈ D.basicOpen r := by rw [hgx]; exact hηr
    exact (hne_iff ⟨Z, hgU⟩ r).2 hmem h0.symm
  · let _ := (g.fromNormalization.app U).hom.toAlgebra
    have hfinite : Module.Finite Γ(D, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) :=
      IsFinite.finite_app g.fromNormalization U hU
    refine conductor_of_generic_values θ hθ
      (fun Z : Idx => (∐ fam : Scheme.{u}).residueField (xp Z.1)) ε ?_ ?_ ?_
    · intro s hs
      rw [← basicOpen_eq_bot_iff, eq_bot_iff]
      intro x hx
      exfalso
      have hxU : x ∈ g ⁻¹ᵁ U := Scheme.basicOpen_le _ s hx
      obtain ⟨Z, rfl⟩ := hcov x
      exact (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ hxU s).2 hx (hs ⟨Z, hxU⟩)
    · intro Z ξ
      obtain ⟨ξ0, rfl⟩ := hressurj Z.1 ξ
      obtain ⟨s, rfl⟩ := D.residue_surjective (g (xp Z.1)) ξ0
      let y : U := ⟨g (xp Z.1), Z.2⟩
      let _ : Algebra Γ(D, U) (D.presheaf.stalk (y : D)) :=
        TopCat.Presheaf.algebra_section_stalk D.presheaf y
      have hloc := hU.isLocalization_stalk y
      obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf y).asIdeal.primeCompl
        (show D.presheaf.stalk (y : D) from s)
      have hab' : s * (D.presheaf.germ U (g (xp Z.1)) Z.2).hom (b : Γ(D, U)) =
          (D.presheaf.germ U (g (xp Z.1)) Z.2).hom a := hab
      have hu : IsUnit ((D.presheaf.germ U (g (xp Z.1)) Z.2).hom (b : Γ(D, U))) :=
        IsLocalization.map_units (D.presheaf.stalk (y : D)) b
      refine ⟨a, b, ?_, ?_⟩
      · change ε Z (θ ((g.fromNormalization.app U).hom b)) ≠ 0
        rw [hval]
        exact ((hu.map (D.residue (g (xp Z.1))).hom).map
          (g.residueFieldMap (xp Z.1)).hom).ne_zero
      · change _ * ε Z (θ ((g.fromNormalization.app U).hom b)) =
          ε Z (θ ((g.fromNormalization.app U).hom a))
        rw [hval, hval]
        have h4 := congrArg (fun z => (g.residueFieldMap (xp Z.1)).hom
          ((D.residue (g (xp Z.1))).hom z)) hab'
        simp only [map_mul] at h4
        exact h4
    · intro Z Z' hZZ
      have hne : Z.1 ≠ Z'.1 := fun h => hZZ (Subtype.ext h)
      have hηnot : Z.1.property.1.genericPoint ∉ Z'.1.1 := by
        intro hmem
        have hle : Z.1.1 ⊆ Z'.1.1 := by
          rw [← (hgenmem Z.1).def]
          exact closure_minimal (Set.singleton_subset_iff.2 hmem)
            (isClosed_of_mem_irreducibleComponents _ Z'.1.2)
        exact hne (Subtype.ext (subset_antisymm hle (Z.1.2.2 Z'.1.2.1 hle)))
      let V : D.Opens := ⟨Z'.1.1ᶜ, (isClosed_of_mem_irreducibleComponents _ Z'.1.2).isOpen_compl⟩
      have hηU : Z.1.property.1.genericPoint ∈ U := by
        have := Z.2
        rwa [hgx] at this
      obtain ⟨d, hdle, hdmem⟩ := hU.exists_basicOpen_le (V := V) ⟨_, hηnot⟩ hηU
      refine ⟨d, ?_, ?_⟩
      · change ε Z (θ ((g.fromNormalization.app U).hom d)) ≠ 0
        rw [hval]
        exact (hne_iff Z d).2 (by rw [hgx]; exact hdmem)
      · change ε Z' (θ ((g.fromNormalization.app U).hom d)) = 0
        rw [hval]
        by_contra hcon
        have hmem := (hne_iff Z' d).1 hcon
        rw [hgx] at hmem
        exact hdle hmem ((hgenmem Z'.1).mem)

/-- If the completed local ring of a reduced Noetherian scheme at a closed point `q` is
`k[[u,v]]/(uv)`, then the normalization in the generic residue-field coproduct has exactly two
points over `q`. -/
theorem normalization_fiber_two {k : Type*} [Field k] (D : Scheme.{u}) [IsReduced D]
    [IsNoetherian D]
    (g : (∐ fun Z : irreducibleComponents D =>
      Spec (D.residueField Z.property.1.genericPoint)) ⟶ D)
    (hg : g = Sigma.desc fun Z : irreducibleComponents D =>
      D.fromSpecResidueField Z.property.1.genericPoint)
    [QuasiCompact g] [QuasiSeparated g] [IsFinite g.fromNormalization]
    (q : D) (hq : IsClosed ({q} : Set D))
    (e : AdicCompletion (IsLocalRing.maximalIdeal (D.presheaf.stalk q)) (D.presheaf.stalk q) ≃+*
      (MvPowerSeries (Fin 2) k ⧸ Ideal.span
        ({MvPowerSeries.X (σ := Fin 2) (R := k) 0 * MvPowerSeries.X (σ := Fin 2) (R := k) 1} :
          Set (MvPowerSeries (Fin 2) k)))) :
    Nonempty (Fin 2 ≃ {r : g.normalization // g.fromNormalization r = q}) := by
  classical
  have hN : TauCeti.AlgebraicGeometry.IsNormalScheme g.normalization := by
    subst hg
    exact generic_coproduct_normalization_isNormal D
  obtain ⟨U, hU, hqU, -⟩ := exists_isAffineOpen_mem_and_subset (x := q) (U := ⊤) trivial
  obtain ⟨hinjφ, c, hc, hcT⟩ := normalization_chart_conductor D g hg hU
  have hV : IsAffineOpen (g.fromNormalization ⁻¹ᵁ U) := hU.preimage g.fromNormalization
  let y : U := ⟨q, hqU⟩
  have hfromy : hU.fromSpec (hU.primeIdealOf y) = q := hU.fromSpec_primeIdealOf y
  have hUinj : Function.Injective hU.fromSpec := hU.fromSpec.isOpenEmbedding.injective
  have hVinj : Function.Injective hV.fromSpec := hV.fromSpec.isOpenEmbedding.injective
  have hpmax : (hU.primeIdealOf y).asIdeal.IsMaximal := by
    rw [← PrimeSpectrum.isClosed_singleton_iff_isMaximal]
    have hpre : hU.fromSpec ⁻¹' {q} = {hU.primeIdealOf y} := by
      ext z
      constructor
      · intro hz
        exact hUinj (Eq.trans hz hfromy.symm)
      · rintro rfl
        exact hfromy
    have hcl : IsClosed (hU.fromSpec ⁻¹' {q}) := hq.preimage hU.fromSpec.continuous
    rw [hpre] at hcl
    exact hcl
  let _ : Algebra Γ(D, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) :=
    (g.fromNormalization.app U).hom.toAlgebra
  have hfin : Module.Finite Γ(D, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) :=
    IsFinite.finite_app g.fromNormalization U hU
  have hR : IsNoetherianRing Γ(D, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hT : IsNoetherianRing Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) :=
    IsNoetherianRing.of_finite Γ(D, U) _
  let _ : Algebra Γ(D, U) (D.presheaf.stalk q) :=
    TopCat.Presheaf.algebra_section_stalk D.presheaf y
  have hloc : IsLocalization.AtPrime (D.presheaf.stalk q) (hU.primeIdealOf y).asIdeal :=
    hU.isLocalization_stalk y
  have hA : IsNoetherianRing (D.presheaf.stalk q) :=
    IsLocalization.isNoetherianRing (hU.primeIdealOf y).asIdeal.primeCompl _ hR
  have hcompat : ∀ Q : PrimeSpectrum Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U),
      g.fromNormalization (hV.fromSpec Q) = hU.fromSpec (Spec.map (g.fromNormalization.app U) Q) := by
    intro Q
    have h := IsAffineOpen.SpecMap_appLE_fromSpec g.fromNormalization hU hV le_rfl
    rw [← Scheme.Hom.app_eq_appLE] at h
    have h2 := congr($h Q)
    exact h2.symm
  have hnorm : ∀ P : Ideal Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U), ∀ _ : P.IsPrime,
      P.comap (algebraMap Γ(D, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U)) =
        (hU.primeIdealOf y).asIdeal →
      IsDomain (Localization.AtPrime P) ∧ IsIntegrallyClosed (Localization.AtPrime P) := by
    intro P hP _
    let Q : PrimeSpectrum Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) := ⟨P, hP⟩
    have hxV : hV.fromSpec Q ∈ g.fromNormalization ⁻¹ᵁ U := by
      have : hV.fromSpec Q ∈ Set.range hV.fromSpec := Set.mem_range_self Q
      rwa [hV.range_fromSpec] at this
    let xV : (g.fromNormalization ⁻¹ᵁ U : g.normalization.Opens) := ⟨hV.fromSpec Q, hxV⟩
    have hQ : hV.primeIdealOf xV = Q := hVinj (hV.fromSpec_primeIdealOf xV)
    let _ : Algebra Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U)
        (g.normalization.presheaf.stalk (xV : g.normalization)) :=
      TopCat.Presheaf.algebra_section_stalk g.normalization.presheaf xV
    have hloc2 := hV.isLocalization_stalk xV
    have key : ∀ Q' : PrimeSpectrum Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U), Q' = Q →
        IsLocalization.AtPrime (g.normalization.presheaf.stalk (xV : g.normalization))
          Q'.asIdeal →
        IsLocalization.AtPrime (g.normalization.presheaf.stalk (xV : g.normalization))
          Q.asIdeal := by
      rintro _ rfl h
      exact h
    have hloc3 : IsLocalization.AtPrime (g.normalization.presheaf.stalk (xV : g.normalization))
        P := key _ hQ hloc2
    let E := IsLocalization.algEquiv P.primeCompl (Localization.AtPrime P)
      (g.normalization.presheaf.stalk (xV : g.normalization))
    have hdom : IsDomain (g.normalization.presheaf.stalk (xV : g.normalization)) :=
      hN.isDomain_stalk _
    have hic : IsIntegrallyClosed (g.normalization.presheaf.stalk (xV : g.normalization)) :=
      hN.isIntegrallyClosed_stalk _
    exact ⟨E.toMulEquiv.isDomain _, IsIntegrallyClosed.of_equiv E.symm.toRingEquiv⟩
  obtain ⟨E⟩ := two_primes_over_of_completion_node (k := k) (A := D.presheaf.stalk q)
    (hU.primeIdealOf y).asIdeal hinjφ c hc hcT hnorm e
  have hfib : ∀ P : {P : PrimeSpectrum Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U) //
      P.asIdeal.comap (algebraMap Γ(D, U) Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U)) =
        (hU.primeIdealOf y).asIdeal}, g.fromNormalization (hV.fromSpec P.1) = q := by
    intro P
    rw [hcompat]
    have h : Spec.map (g.fromNormalization.app U) P.1 = hU.primeIdealOf y :=
      PrimeSpectrum.ext P.2
    rw [h]
    exact hfromy
  refine ⟨E.trans (Equiv.ofBijective (fun P => ⟨hV.fromSpec P.1, hfib P⟩) ⟨?_, ?_⟩)⟩
  · intro P P' h
    have h' := Subtype.ext_iff.1 h
    exact Subtype.ext (hVinj h')
  · rintro ⟨r, hr⟩
    have hrV : r ∈ g.fromNormalization ⁻¹ᵁ U := by
      change g.fromNormalization r ∈ U
      rw [hr]
      exact hqU
    let xr : (g.fromNormalization ⁻¹ᵁ U : g.normalization.Opens) := ⟨r, hrV⟩
    have h1 : hV.fromSpec (hV.primeIdealOf xr) = r := hV.fromSpec_primeIdealOf xr
    have h2 := hcompat (hV.primeIdealOf xr)
    rw [h1] at h2
    have h3 : Spec.map (g.fromNormalization.app U) (hV.primeIdealOf xr) = hU.primeIdealOf y :=
      hUinj (h2.symm.trans (hr.trans hfromy.symm))
    exact ⟨⟨hV.primeIdealOf xr, congrArg PrimeSpectrum.asIdeal h3⟩, Subtype.ext h1⟩

end HodgeAtoms
