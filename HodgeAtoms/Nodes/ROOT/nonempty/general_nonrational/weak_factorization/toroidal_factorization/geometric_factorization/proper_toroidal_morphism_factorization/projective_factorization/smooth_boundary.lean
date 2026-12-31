module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
import StacksFrontier.AlgebraicGeometry.Descent.LocalOnSource.PolynomialGeometry
import StacksFrontier.RingTheory.RegularLocalRing.MaximalCohenMacaulay
import StacksFrontier.RingTheory.Etale.Height
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.regular_is_normal.regular_local_ring_normal_domain.regular_local_ring_is_ufd.height_one_principal
import StacksFrontier.RingTheory.Smoothing.TwistedQuotientClosure
import TauCeti.RingTheory.RegularLocalRing.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.MinimalPrimeResidueField
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.EtaleLocalHom
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.Permanence
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothAtPoint
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
import StacksFrontier.AlgebraicGeometry.Etale.Morphisms.EtaleAt
import Hironaka.Algebra.RegularSmooth.SmoothAt
import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormulaProof.Reading
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary.toric_boundary_branch_generator

public section

open AlgebraicGeometry CategoryTheory

local notation "𝐒" => Spec (CommRingCat.of ℂ)

namespace HodgeAtoms

/-- Étale transfer of a smooth branch: if `A → B` is an étale local homomorphism of regular
local rings, `x ∈ 𝔪_A \ 𝔪_A ^ 2`, and `𝔭` is a prime of `B` minimal over `f x` containing
`f x` (minimality is the hypothesis `hmin`), then `B ⧸ 𝔭` is a regular local ring. -/
private theorem etaleBranch_isRegularLocalRing_quotient
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsRegularLocalRing A] [IsRegularLocalRing B]
    {f : A →+* B} [IsLocalHom f] (hf : (Stacks.RingHom.IsEtaleLocalHom f))
    {x : A} (hx : x ∈ IsLocalRing.maximalIdeal A)
    (hx2 : x ∉ (IsLocalRing.maximalIdeal A) ^ 2)
    {𝔭 : Ideal B} [𝔭.IsPrime] (h𝔭x : f x ∈ 𝔭)
    (hmin : ∀ 𝔭' : Ideal B, 𝔭' ≤ 𝔭 → 𝔭'.IsPrime → f x ∈ 𝔭' → 𝔭' = 𝔭) :
    IsRegularLocalRing (B ⧸ 𝔭) := by
  classical
  open IsLocalRing in
  letI := f.toAlgebra
  haveI : Algebra.FormallyUnramified A B := hf.2.1
  haveI : Algebra.EssFiniteType A B := hf.2.2
  haveI : Module.Flat A B := hf.1
  have hx0 : x ≠ 0 := fun h => hx2 (h ▸ Submodule.zero_mem _)
  haveI : IsLocalHom (algebraMap A B) := by
    rwa [RingHom.algebraMap_toAlgebra]
  have hinj : Function.Injective f := by
    have hff : Module.FaithfullyFlat A B := Module.FaithfullyFlat.of_flat_of_isLocalHom
    have h := FaithfulSMul.algebraMap_injective A B
    rwa [RingHom.algebraMap_toAlgebra] at h
  have hg : f x ≠ 0 := fun h => hx0 (hinj (by rw [h, map_zero]))
  have h𝔭min : 𝔭 ∈ (Ideal.span {f x}).minimalPrimes := by
    refine ⟨⟨inferInstance, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h𝔭x)⟩, ?_⟩
    intro q hq hle
    exact (hmin q hle hq.1 (hq.2 (Ideal.mem_span_singleton_self _))).ge
  have h𝔭height : 𝔭.height = 1 :=
    Stacks.Ideal.height_eq_one_of_mem_minimalPrimes_span_singleton hg h𝔭min
  have hmapm : Ideal.map f (maximalIdeal A) = maximalIdeal B :=
    Algebra.FormallyUnramified.map_maximalIdeal (R := A) (S := B)
  have hdim : ringKrullDim A = ringKrullDim B :=
    Stacks.RingHom.ringKrullDim_eq_of_isEtaleLocalHom f hf
  have hfxm : f x ∈ maximalIdeal B :=
    IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f hx)
  have hfx2 : f x ∉ (maximalIdeal B) ^ 2 := by
    by_contra hfx2
    let v : CotangentSpace A := (maximalIdeal A).toCotangent ⟨x, hx⟩
    have hv : v ≠ 0 := by
      simpa [v, Ideal.toCotangent_eq_zero] using hx2
    let W : Submodule (ResidueField A) (CotangentSpace A) := Submodule.span _ {v}
    let b := Module.finBasis (ResidueField A) (CotangentSpace A ⧸ W)
    have hfin : Module.finrank (ResidueField A) (CotangentSpace A ⧸ W) + 1 =
        (maximalIdeal A).spanFinrank := by
      rw [IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
            (maximalIdeal A).fg_of_isNoetherianRing,
        ← Submodule.finrank_quotient_add_finrank W, finrank_span_singleton hv]
    have hsurj : Function.Surjective
        (fun y : maximalIdeal A => W.mkQ ((maximalIdeal A).toCotangent y)) :=
      W.mkQ_surjective.comp (Ideal.toCotangent_surjective _)
    choose y hy using fun i => hsurj (b i)
    let s : Set (maximalIdeal A) := insert ⟨x, hx⟩ (Set.range y)
    have hs : Submodule.span A s = ⊤ := by
      rw [← CotangentSpace.span_image_eq_top_iff]
      set T := Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' s)
      have hvT : W ≤ T := by
        rw [Submodule.span_le, Set.singleton_subset_iff]
        exact Submodule.subset_span ⟨_, Set.mem_insert _ _, rfl⟩
      have hmap : T.map W.mkQ = ⊤ := by
        rw [eq_top_iff, ← b.span_eq, Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨y i, Set.mem_insert_of_mem _ ⟨i, rfl⟩, rfl⟩, hy i⟩
      rwa [Submodule.map_mkQ_eq_top, sup_eq_right.mpr hvT] at hmap
    have hm : maximalIdeal A = Ideal.span (insert x (Set.range fun i => (y i : A))) := by
      have h := congrArg (Submodule.map (maximalIdeal A).subtype) hs
      rw [Submodule.map_span, Submodule.map_subtype_top] at h
      refine h.symm.trans (congrArg _ ?_)
      simp [s, Set.image_insert_eq, ← Set.range_comp]
      rfl
    have hfym : ∀ i, f (y i : A) ∈ maximalIdeal B := fun i =>
      IsLocalRing.map_maximalIdeal_le f (Ideal.mem_map_of_mem f (y i).2)
    have hmB : maximalIdeal B =
        Ideal.span (insert (f x) (Set.range fun i => f (y i : A))) := by
      conv_lhs => rw [← hmapm, hm]
      rw [Ideal.map_span, Set.image_insert_eq, ← Set.range_comp]
      rfl
    have hsB : Submodule.span B
        (insert (⟨f x, hfxm⟩ : ↥(maximalIdeal B))
          (Set.range fun i => (⟨f (y i : A), hfym i⟩ : ↥(maximalIdeal B)))) = ⊤ := by
      have hinjmap : Function.Injective (Submodule.map (maximalIdeal B).subtype) :=
        Submodule.map_injective_of_injective (maximalIdeal B).injective_subtype
      apply hinjmap
      rw [Submodule.map_span, Submodule.map_subtype_top]
      have hset : (maximalIdeal B).subtype ''
            (insert ⟨f x, hfxm⟩ (Set.range fun i => ⟨f (y i : A), hfym i⟩)) =
          insert (f x) (Set.range fun i => f (y i : A)) := by
        simp [Set.image_insert_eq, ← Set.range_comp, Function.comp_def]
      rw [hset, hmB]
    have hzero : (maximalIdeal B).toCotangent ⟨f x, hfxm⟩ = 0 :=
      (Ideal.toCotangent_eq_zero _ _).mpr hfx2
    have hcot : Submodule.span (ResidueField B) (Set.range fun i =>
        (maximalIdeal B).toCotangent ⟨f (y i : A), hfym i⟩) = ⊤ := by
      have htop := (CotangentSpace.span_image_eq_top_iff).mpr hsB
      rw [Set.image_insert_eq, ← Set.range_comp, hzero] at htop
      rwa [Submodule.span_insert_zero] at htop
    have hle := finrank_le_of_span_eq_top hcot
    rw [Fintype.card_fin] at hle
    have hfinB : Module.finrank (ResidueField B) ((maximalIdeal B).Cotangent) =
        (maximalIdeal A).spanFinrank := by
      show Module.finrank (ResidueField B) (CotangentSpace B) = _
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg
            (maximalIdeal B).fg_of_isNoetherianRing]
      have eA := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
      have eB := IsRegularLocalRing.spanFinrank_maximalIdeal (R := B)
      rw [hdim] at eA
      exact_mod_cast (eA.trans eB.symm).symm
    omega
  obtain ⟨u, hu⟩ := HodgeAtoms.regularLocalRing_heightOne_isPrincipal B 𝔭 h𝔭height
  have hum : u ∈ maximalIdeal B := by
    have hu𝔭 : u ∈ 𝔭 := hu ▸ Ideal.mem_span_singleton_self u
    exact IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hu𝔭
  have hu2 : u ∉ (maximalIdeal B) ^ 2 := by
    intro hu2
    apply hfx2
    have hdvd : u ∣ f x := by
      rw [← Ideal.mem_span_singleton]
      show f x ∈ Submodule.span B {u}
      rw [← hu]
      exact h𝔭x
    obtain ⟨w, hw⟩ := hdvd
    have hmem : w • u ∈ (maximalIdeal B) ^ 2 := Submodule.smul_mem _ w hu2
    rw [smul_eq_mul, mul_comm w u] at hmem
    rw [hw]
    exact hmem
  have hreg := (Stacks.quotient_isRegularLocalRing B u hum hu2).1
  rw [hu]
  exact hreg

/-- Each reduced boundary component of a nonsingular toroidal embedding is smooth over `ℂ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.smooth_boundary"]
theorem nonsingularToroidalEmbedding_smoothBoundary
    (W : Over 𝐒) [AlgebraicGeometry.IsIntegral W.left] [IsProper W.hom] [Smooth W.hom]
    (U : W.left.Opens) (hU : IsNonsingularToroidalEmbedding W U)
    (r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray) :
    Smooth (reducedClosedSubschemeι
      ⟨toroidalBoundaryComplex.component r,
        (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W.hom) := by
  haveI : IsSeparated W.hom := inferInstance
  haveI : LocallyOfFiniteType W.hom := inferInstance
  haveI : QuasiCompact W.hom := inferInstance
  have hTor : IsToroidalEmbedding W U := hU.1
  set Dset : TopologicalSpace.Closeds W.left :=
    ⟨toroidalBoundaryComplex.component r,
      (toroidalBoundaryComplex.component r).isClosed⟩ with hDset
  rw [AlgebraicGeometry.Scheme.Hom.smooth_iff_isRegularLocalRing_closedPoints]
  intro y hy
  set p : W.left := (reducedClosedSubschemeι Dset).base y with hpdef
  -- The underlying point `p` in `W` is closed.
  have hpclosed : IsClosed ({p} : Set W.left) := by
    have hcl : IsClosed ({y} : Set (reducedClosedSubscheme Dset)) := hy
    have hmap := (reducedClosedSubschemeι_isClosedImmersion Dset).isClosedEmbedding.isClosedMap
      {y} hcl
    simpa [hpdef] using hmap
  obtain ⟨chart⟩ := hTor p hpclosed
  haveI : Etale chart.chart.eta := chart.chart.eta_etale
  haveI : LocallyOfFiniteType chart.chart.X.X.hom := chart.chart.X.locallyOfFiniteType
  haveI : IsLocallyNoetherian chart.chart.X.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian chart.chart.X.X.hom
  have hrD : (toroidalBoundaryComplex.component r : Set W.left) ⊆ (U : Set W.left)ᶜ := by
    have hmem : toroidalBoundaryComplex.component r ∈
        Set.range (toroidalBoundaryComplex.component (T := W.left) (U := (U : Set W.left))) :=
      ⟨r, rfl⟩
    rw [toroidalBoundaryComplex.range_component] at hmem
    exact hmem.1
  have hpD : p ∈ toroidalBoundaryComplex.component r := by
    have h : p ∈ Set.range (reducedClosedSubschemeι Dset).base := ⟨y, rfl⟩
    rw [range_reducedClosedSubschemeι] at h
    exact h
  have hpU : p ∉ U := hrD hpD
  set ξD : W.left := (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint with hξdef
  have hξgen : IsGenericPoint ξD (toroidalBoundaryComplex.component r : Set W.left) :=
    (toroidalBoundaryComplex.component r).isIrreducible'.isGenericPoint_genericPoint
      (toroidalBoundaryComplex.component r).isClosed
  have hξD : ξD ⤳ p := hξgen.specializes hpD
  have hξDV : ξD ∈ chart.chart.V := hξD.mem_open chart.chart.V.isOpen chart.chart.p_mem_V
  set pV : chart.chart.V.toScheme := ⟨p, chart.chart.p_mem_V⟩ with hpVdef
  set ξV : chart.chart.V.toScheme := ⟨ξD, hξDV⟩ with hξVdef
  have hιpV : chart.chart.V.ι.base pV = p := rfl
  have hιξV : chart.chart.V.ι.base ξV = ξD := rfl
  have hξVDpV : ξV ⤳ pV := by
    rw [specializes_iff_forall_open]
    intro s hsopen hspV
    have hopenW : IsOpen (Subtype.val '' s) :=
      chart.chart.V.isOpen.isOpenEmbedding_subtypeVal.isOpenMap s hsopen
    have hpW : p ∈ Subtype.val '' s := ⟨pV, hspV, rfl⟩
    obtain ⟨x, hxs, hxval⟩ := hξD.mem_open hopenW hpW
    have hxeq : x = ξV := Subtype.ext hxval
    exact hxeq ▸ hxs
  set q : chart.chart.X.X.left := chart.chart.eta.base pV with hqdef
  set ηξD : chart.chart.X.X.left := chart.chart.eta.base ξV with hηξdef
  have hηξspec : ηξD ⤳ q := hξVDpV.map chart.chart.eta.continuous
  have hqT : q ∉ Set.range chart.chart.X.embedding.left := by
    have h := chart.torus_preimage pV
    rw [hιpV] at h
    exact fun hq => hpU (h.mpr hq)
  have hηξT : ηξD ∉ Set.range chart.chart.X.embedding.left := by
    have h := chart.torus_preimage ξV
    rw [hιξV] at h
    exact fun hq => (hrD hξgen.mem) (h.mpr hq)
  -- A maximal boundary component `E` of the toric variety through `q`.
  obtain ⟨E, hEsub, hEmax, hηE, hqE⟩ :
      ∃ E : TopologicalSpace.IrreducibleCloseds chart.chart.X.X.left,
      (E : Set chart.chart.X.X.left) ⊆ (Set.range chart.chart.X.embedding.left)ᶜ ∧
      Maximal (fun F : TopologicalSpace.IrreducibleCloseds chart.chart.X.X.left =>
        (F : Set chart.chart.X.X.left) ⊆ (Set.range chart.chart.X.embedding.left)ᶜ) E ∧
      ηξD ∈ E ∧ q ∈ E := by
    set F : Set chart.chart.X.X.left := (Set.range chart.chart.X.embedding.left)ᶜ with hFdef
    haveI : IsOpenImmersion chart.chart.X.embedding.left :=
      chart.chart.X.embedding_isOpenImmersion
    have hopen : IsOpen (Set.range chart.chart.X.embedding.left) :=
      IsOpenImmersion.isOpen_range _
    have hFclosed : IsClosed F := hopen.isClosed_compl
    have hηF : ηξD ∈ F := hηξT
    obtain ⟨u, hucomp, husub⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({⟨ηξD, hηF⟩} : Set F)) isIrreducible_singleton.closure
    have huirr : IsIrreducible u := hucomp.1
    refine ⟨⟨closure ((fun x : F => (x : chart.chart.X.X.left)) '' u),
      (huirr.image _ continuous_subtype_val.continuousOn).closure, isClosed_closure⟩, ?_, ?_, ?_, ?_⟩
    · intro x hx
      exact closure_minimal (by rintro x ⟨⟨y, hyF⟩, -, rfl⟩; exact hyF) hFclosed hx
    · refine ⟨?_, ?_⟩
      · intro x hx
        exact closure_minimal (by rintro x ⟨⟨y, hyF⟩, -, rfl⟩; exact hyF) hFclosed hx
      · intro F' hF'sub hEF'
        have huF' : u ⊆ (fun x : F => (x : chart.chart.X.X.left)) ⁻¹' (F' : Set chart.chart.X.X.left) := by
          intro x hx
          have hxE : (x : chart.chart.X.X.left) ∈ closure ((fun x : F => (x : chart.chart.X.X.left)) '' u) :=
            subset_closure ⟨x, hx, rfl⟩
          exact hEF' hxE
        have hirrF' : IsIrreducible ((fun x : F => (x : chart.chart.X.X.left)) ⁻¹' (F' : Set chart.chart.X.X.left)) := by
          have hF'irr := F'.isIrreducible'
          refine ⟨?_, ?_⟩
          · obtain ⟨x, hxF'⟩ := hF'irr.nonempty
            exact ⟨⟨x, hF'sub hxF'⟩, hxF'⟩
          · intro a b ha hb haF' hbF'
            obtain ⟨U, hUopen, hUeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp ha
            obtain ⟨V, hVopen, hVeq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hb
            obtain ⟨⟨x, hxF⟩, hxF', hxU⟩ := haF'
            obtain ⟨⟨y, hyF⟩, hyF', hyV⟩ := hbF'
            have hxU' : x ∈ U := by
              have : (⟨x, hxF⟩ : F) ∈ a := hxU
              rwa [← hUeq] at this
            have hyV' : y ∈ V := by
              have : (⟨y, hyF⟩ : F) ∈ b := hyV
              rwa [← hVeq] at this
            obtain ⟨z, hzF', hzU, hzV⟩ := hF'irr.isPreirreducible U V hUopen hVopen
              ⟨x, hxF', hxU'⟩ ⟨y, hyF', hyV'⟩
            refine ⟨⟨z, hF'sub hzF'⟩, hzF', ?_, ?_⟩
            · show (⟨z, hF'sub hzF'⟩ : F) ∈ a
              rw [← hUeq]
              exact hzU
            · show (⟨z, hF'sub hzF'⟩ : F) ∈ b
              rw [← hVeq]
              exact hzV
        have hle : (F' : Set chart.chart.X.X.left) ⊆ closure ((fun x : F => (x : chart.chart.X.X.left)) '' u) := by
          have hEq : (fun x : F => (x : chart.chart.X.X.left)) ⁻¹' (F' : Set chart.chart.X.X.left) ⊆ u :=
            hucomp.2 hirrF' huF'
          intro x hx
          have hxF : x ∈ F := hF'sub hx
          have hxpre : (⟨x, hxF⟩ : F) ∈ (fun x : F => (x : chart.chart.X.X.left)) ⁻¹' (F' : Set chart.chart.X.X.left) := hx
          exact subset_closure ⟨⟨x, hxF⟩, hEq hxpre, rfl⟩
        exact hle
    · exact subset_closure ⟨⟨ηξD, hηF⟩, husub (subset_closure rfl), rfl⟩
    · have hηmem : ηξD ∈ closure ((fun x : F => (x : chart.chart.X.X.left)) '' u) :=
        subset_closure ⟨⟨ηξD, hηF⟩, husub (subset_closure rfl), rfl⟩
      exact closure_minimal (Set.singleton_subset_iff.mpr hηmem) isClosed_closure
        (specializes_iff_mem_closure.mp hηξspec)
  have hpVSmooth : Stacks.InfinitesimalLifting.SmoothAt (chart.chart.V.ι ≫ W.hom) pV :=
    Stacks.InfinitesimalLifting.smoothAt_of_smooth _ _
  have hqSmooth : Stacks.InfinitesimalLifting.SmoothAt chart.chart.X.X.hom q := by
    have h1 : Stacks.InfinitesimalLifting.SmoothAt (chart.chart.eta ≫ chart.chart.X.X.hom) pV := by
      rw [chart.chart.eta_over_base]
      exact hpVSmooth
    exact (Stacks.InfinitesimalLifting.smoothAt_comp_iff_of_etale chart.chart.eta
      chart.chart.X.X.hom pV).mp h1
  obtain ⟨xA, hxAm, hxA2, hxAgen⟩ :=
    toricBoundary_branch_generator chart.chart.X q hqSmooth hqT E hEsub hEmax hqE
  have hregX : IsRegularLocalRing ↥(chart.chart.X.X.left.presheaf.stalk q) := by
    have hmem : q ∈ chart.chart.X.X.hom.smoothLocus := by
      rw [AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_exists_smooth]
      obtain ⟨U, hqU, hU⟩ := hqSmooth
      exact ⟨U, hqU, (Stacks.InfinitesimalLifting.smooth_ι_comp_iff_smooth_resLE _ U).mpr hU⟩
    exact AlgebraicGeometry.Scheme.mem_regularLocus.mp
      ((AlgebraicGeometry.Scheme.Hom.mem_regularLocus_iff_mem_smoothLocus _).mpr hmem)
  haveI : IsRegularLocalRing ↥(chart.chart.X.X.left.presheaf.stalk q) := hregX
  have hregV : IsRegularLocalRing ↥(chart.chart.V.toScheme.presheaf.stalk pV) := by
    have hmem : pV ∈ (chart.chart.V.ι ≫ W.hom).smoothLocus := by
      rw [AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_exists_smooth]
      obtain ⟨U, hpU, hU⟩ := hpVSmooth
      exact ⟨U, hpU, (Stacks.InfinitesimalLifting.smooth_ι_comp_iff_smooth_resLE _ U).mpr hU⟩
    exact AlgebraicGeometry.Scheme.mem_regularLocus.mp
      ((AlgebraicGeometry.Scheme.Hom.mem_regularLocus_iff_mem_smoothLocus _).mpr hmem)
  haveI : IsRegularLocalRing ↥(chart.chart.V.toScheme.presheaf.stalk pV) := hregV
  have hetale : (Stacks.RingHom.IsEtaleLocalHom (chart.chart.eta.stalkMap pV).hom) :=
    (Stacks.AlgebraicGeometry.etale_iff_forall_isEtaleAt chart.chart.eta).mp
      (inferInstance : Etale chart.chart.eta) pV
  set ξE : chart.chart.X.X.left := E.isIrreducible'.genericPoint with hξEdef
  have hξEgen : IsGenericPoint ξE (E : Set chart.chart.X.X.left) :=
    E.isIrreducible'.isGenericPoint_genericPoint E.isClosed
  have hξEeq : closure ({ξE} : Set chart.chart.X.X.left) = (E : Set chart.chart.X.X.left) :=
    hξEgen
  have hξEq : ξE ⤳ q := hξEgen.specializes hqE
  have hξEη : ξE ⤳ ηξD := hξEgen.specializes hηE
  have hxA0 : xA ∈ Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξEq := by
    rw [← hxAgen hξEq]
    exact Ideal.mem_span_singleton_self xA
  have haP : (chart.chart.X.X.left.presheaf.stalkSpecializes hηξspec).hom xA ∈
      Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξEη := by
    show (chart.chart.X.X.left.presheaf.stalkSpecializes hξEη).hom
        ((chart.chart.X.X.left.presheaf.stalkSpecializes hηξspec).hom xA) ∈
      IsLocalRing.maximalIdeal _
    have hcomp := DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (TopCat.Presheaf.stalkSpecializes_comp chart.chart.X.X.left.presheaf
        hξEη hηξspec)) xA
    rw [show (chart.chart.X.X.left.presheaf.stalkSpecializes hξEη).hom
        ((chart.chart.X.X.left.presheaf.stalkSpecializes hηξspec).hom xA) =
        (chart.chart.X.X.left.presheaf.stalkSpecializes hξEq).hom xA from hcomp]
    exact hxA0
  have haM : (chart.chart.X.X.left.presheaf.stalkSpecializes hηξspec).hom xA ∈
      IsLocalRing.maximalIdeal _ :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) haP
  have hfxmem : (chart.chart.eta.stalkMap pV).hom xA ∈
      Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV := by
    show (chart.chart.V.toScheme.presheaf.stalkSpecializes hξVDpV).hom
        ((chart.chart.eta.stalkMap pV).hom xA) ∈ IsLocalRing.maximalIdeal _
    have hcomm : (chart.chart.V.toScheme.presheaf.stalkSpecializes hξVDpV).hom
        ((chart.chart.eta.stalkMap pV).hom xA) =
        (chart.chart.eta.stalkMap ξV).hom
          ((chart.chart.X.X.left.presheaf.stalkSpecializes hηξspec).hom xA) :=
      (chart.chart.eta.stalkSpecializes_stalkMap_apply ξV pV hξVDpV xA).symm
    rw [hcomm]
    exact IsLocalRing.map_maximalIdeal_le _
      (Ideal.mem_map_of_mem _ haM)
  have hrMax : Maximal (fun F : TopologicalSpace.IrreducibleCloseds W.left =>
      (F : Set W.left) ⊆ (U : Set W.left)ᶜ) (toroidalBoundaryComplex.component r) := by
    have hmem : toroidalBoundaryComplex.component r ∈
        Set.range (toroidalBoundaryComplex.component (T := W.left) (U := (U : Set W.left))) :=
      ⟨r, rfl⟩
    rw [toroidalBoundaryComplex.range_component] at hmem
    exact hmem
  have hmin : ∀ 𝔭' : Ideal ↥(chart.chart.V.toScheme.presheaf.stalk pV),
      𝔭' ≤ Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV →
      𝔭'.IsPrime → (chart.chart.eta.stalkMap pV).hom xA ∈ 𝔭' →
      𝔭' = Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV := by
    intro 𝔭'' hle hprime hfxmem''
    set π'' : PrimeSpectrum ↥(chart.chart.V.toScheme.presheaf.stalk pV) :=
      ⟨𝔭'', hprime⟩ with hπdef
    set z'' : chart.chart.V.toScheme :=
      chart.chart.V.toScheme.fromSpecStalk pV π'' with hzdef
    have hzspec : z'' ⤳ pV := Stacks.Chow.specializes_fromSpecStalk pV π''
    have h𝔭''eq : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec = 𝔭'' := by
      have h1 : chart.chart.V.toScheme.fromSpecStalk pV
          ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec, inferInstance⟩ = z'' :=
        Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hzspec
      have hinj := Stacks.Chow.fromSpecStalk_injective pV
        (show chart.chart.V.toScheme.fromSpecStalk pV
            ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec, inferInstance⟩ =
          chart.chart.V.toScheme.fromSpecStalk pV π'' from h1)
      exact congrArg PrimeSpectrum.asIdeal hinj
    have hzξ : z'' ⤳ ξV := by
      have hspec : π'' ⤳ (⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV,
          inferInstance⟩ : PrimeSpectrum ↥(chart.chart.V.toScheme.presheaf.stalk pV)) := by
        rw [← PrimeSpectrum.le_iff_specializes]
        exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hle
      have hle2 := (chart.chart.V.toScheme.fromSpecStalk pV).isEmbedding.isInducing.specializes_iff.mpr hspec
      rwa [Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hξVDpV] at hle2
    set ηz'' : chart.chart.X.X.left := chart.chart.eta.base z'' with hηzdef
    have hηzspec : ηz'' ⤳ q := hzspec.map chart.chart.eta.continuous
    have ha''M : (chart.chart.X.X.left.presheaf.stalkSpecializes hηzspec).hom xA ∈
        IsLocalRing.maximalIdeal _ := by
      have hmem'' : (chart.chart.eta.stalkMap pV).hom xA ∈
          Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec := h𝔭''eq ▸ hfxmem''
      have hcomm : (chart.chart.V.toScheme.presheaf.stalkSpecializes hzspec).hom
          ((chart.chart.eta.stalkMap pV).hom xA) =
          (chart.chart.eta.stalkMap z'').hom
            ((chart.chart.X.X.left.presheaf.stalkSpecializes hηzspec).hom xA) :=
        (chart.chart.eta.stalkSpecializes_stalkMap_apply z'' pV hzspec xA).symm
      have h1 : (chart.chart.eta.stalkMap z'').hom
          ((chart.chart.X.X.left.presheaf.stalkSpecializes hηzspec).hom xA) ∈
          IsLocalRing.maximalIdeal _ := hcomm ▸ hmem''
      by_contra hcon
      have hunit : IsUnit ((chart.chart.X.X.left.presheaf.stalkSpecializes hηzspec).hom xA) := by
        by_contra hc
        exact hcon ((IsLocalRing.mem_maximalIdeal _).mpr hc)
      exact ((IsLocalRing.mem_maximalIdeal _).mp h1) (hunit.map _)
    have hsubX : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξEq ≤
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hηzspec := by
      rw [← hxAgen hξEq, Ideal.span_le, Set.singleton_subset_iff]
      exact ha''M
    have hηzE : ηz'' ∈ E := by
      have hspecX : (⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξEq, inferInstance⟩ :
          PrimeSpectrum ↥(chart.chart.X.X.left.presheaf.stalk q)) ⤳
          ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hηzspec, inferInstance⟩ := by
        rw [← PrimeSpectrum.le_iff_specializes]
        exact (PrimeSpectrum.asIdeal_le_asIdeal _ _).mp hsubX
      have hle2 := (chart.chart.X.X.left.fromSpecStalk q).isEmbedding.isInducing.specializes_iff.mpr hspecX
      rw [Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hξEq,
        Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hηzspec] at hle2
      exact hξEeq.subset (specializes_iff_mem_closure.mp hle2)
    set zval : W.left := chart.chart.V.ι.base z'' with hzvaldef
    have hzvalU : zval ∉ U := by
      have h := chart.torus_preimage z''
      exact fun hzU => (hEsub hηzE) (h.mp hzU)
    have hzξW : zval ⤳ ξD := hzξ.map chart.chart.V.ι.continuous
    have hmemD : ξD ∈ closure ({zval} : Set W.left) :=
      specializes_iff_mem_closure.mp hzξW
    have hDsub : (toroidalBoundaryComplex.component r : Set W.left) ⊆
        closure ({zval} : Set W.left) := by
      rw [← hξgen]
      exact closure_minimal (Set.singleton_subset_iff.mpr hmemD) isClosed_closure
    have hclosesub : closure ({zval} : Set W.left) ⊆
        (toroidalBoundaryComplex.component r : Set W.left) := by
      have hP : (⟨closure ({zval} : Set W.left), isIrreducible_singleton.closure,
          isClosed_closure⟩ : TopologicalSpace.IrreducibleCloseds W.left) ∈
          {F : TopologicalSpace.IrreducibleCloseds W.left |
            (F : Set W.left) ⊆ (U : Set W.left)ᶜ} :=
        closure_minimal (Set.singleton_subset_iff.mpr hzvalU) U.isOpen.isClosed_compl
      have hle := hrMax.2 hP hDsub
      exact hle
    have heqsets : closure ({zval} : Set W.left) =
        (toroidalBoundaryComplex.component r : Set W.left) :=
      le_antisymm hclosesub hDsub
    have hzvaleq : zval = ξD := by
      have h1 : ξD ⤳ zval := by
        rw [specializes_iff_mem_closure, hξgen, ← heqsets]
        exact subset_closure (Set.mem_singleton_iff.mpr rfl)
      exact (hzξW.antisymm h1).eq
    have hz''eq : z'' = ξV := Subtype.ext hzvaleq
    have h𝔭''eq2 : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec =
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV := by
      have hinj := Stacks.Chow.fromSpecStalk_injective pV
        (show chart.chart.V.toScheme.fromSpecStalk pV
            ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hzspec, inferInstance⟩ =
          chart.chart.V.toScheme.fromSpecStalk pV
            ⟨Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV, inferInstance⟩ by
          rw [Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hzspec,
            Stacks.AlgebraicGeometry.Scheme.fromSpecStalk_primeOfSpecializes hξVDpV]
          exact hz''eq)
      exact congrArg PrimeSpectrum.asIdeal hinj
    rw [← h𝔭''eq, h𝔭''eq2]
  have hreg' : IsRegularLocalRing
      (↥(chart.chart.V.toScheme.presheaf.stalk pV) ⧸
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV) :=
    etaleBranch_isRegularLocalRing_quotient hetale hxAm hxA2 hfxmem hmin
  have htau : (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Dset)) p =
      Ideal.comap (chart.chart.V.ι.stalkMap pV).hom
        (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV) := by
    have h1 : (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Dset)) p =
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξD := by
      obtain ⟨_, ⟨A, hAaff, rfl⟩, hpA, -⟩ :=
        W.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ p) isOpen_univ
      let A' : W.left.affineOpens := ⟨A, hAaff⟩
      have hξDA : ξD ∈ A := hξD.mem_open A.isOpen hpA
      have hDcl : Dset = TopologicalSpace.Closeds.closure ({ξD} : Set W.left) :=
        TopologicalSpace.Closeds.ext hξgen.symm
      rw [hDcl]
      ext s
      rw [Scheme.IdealSheafData.mem_stalkIdeal_iff _ A' p hpA s,
        Stacks.Divisors.ideal_vanishingIdeal_closure_singleton ξD A' hAaff hξDA]
      have hgerm : ∀ g : Γ(W.left, A),
          g ∈ (hAaff.primeIdealOf ⟨ξD, hξDA⟩).asIdeal ↔
            (W.left.presheaf.germ A ξD hξDA).hom g ∈
              IsLocalRing.maximalIdeal ↥(W.left.presheaf.stalk ξD) := by
        intro g
        rw [← not_iff_not, ← hAaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨ξD, hξDA⟩ g,
          Scheme.mem_basicOpen, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
      have hspecGerm : ∀ g : Γ(W.left, A),
          (W.left.presheaf.stalkSpecializes hξD).hom ((W.left.presheaf.germ A p hpA).hom g) =
            (W.left.presheaf.germ A ξD hξDA).hom g := fun g =>
        TopCat.Presheaf.germ_stalkSpecializes_apply W.left.presheaf hpA hξD g
      constructor
      · rintro ⟨f, hf, t, ht, hst⟩
        have htunit : IsUnit ((W.left.presheaf.germ A p hpA).hom t) := by
          have := (hAaff.mem_basicOpen_iff_notMem_primeIdealOf ⟨p, hpA⟩ t).mpr ht
          rwa [Scheme.mem_basicOpen] at this
        have htmul : (W.left.presheaf.stalkSpecializes hξD).hom s *
            (W.left.presheaf.stalkSpecializes hξD).hom ((W.left.presheaf.germ A p hpA).hom t) ∈
            IsLocalRing.maximalIdeal ↥(W.left.presheaf.stalk ξD) := by
          rw [← map_mul, hst, hspecGerm]
          exact (hgerm f).mp hf
        obtain ⟨u, hu⟩ := htunit.map (W.left.presheaf.stalkSpecializes hξD).hom
        have hmem := Ideal.mul_mem_right (↑u⁻¹ : ↥(W.left.presheaf.stalk ξD)) _ htmul
        rwa [← hu, mul_assoc, Units.mul_inv, mul_one] at hmem
      · intro hs
        letI : Algebra Γ(W.left, A) ↥(W.left.presheaf.stalk p) :=
          W.left.presheaf.algebra_section_stalk ⟨p, hpA⟩
        haveI : IsLocalization.AtPrime ↥(W.left.presheaf.stalk p)
            (hAaff.primeIdealOf ⟨p, hpA⟩).asIdeal :=
          hAaff.isLocalization_stalk ⟨p, hpA⟩
        obtain ⟨⟨f, ⟨t, ht⟩⟩, hst⟩ :=
          IsLocalization.surj (hAaff.primeIdealOf ⟨p, hpA⟩).asIdeal.primeCompl s
        have hg : ∀ g : Γ(W.left, A),
            algebraMap Γ(W.left, A) ↥(W.left.presheaf.stalk p) g =
              (W.left.presheaf.germ A p hpA).hom g := fun g =>
          congrFun (congrArg DFunLike.coe (W.left.presheaf.stalk_open_algebraMap ⟨p, hpA⟩)) g
        rw [hg f, hg t] at hst
        refine ⟨f, ?_, t, ht, hst⟩
        rw [hgerm f, ← hspecGerm f, ← hst, map_mul]
        exact Ideal.mul_mem_right _ _ hs
    have h2 : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξD =
        Ideal.comap (chart.chart.V.ι.stalkMap pV).hom
          (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV) := by
      ext s
      change (W.left.presheaf.stalkSpecializes hξD).hom s ∈ IsLocalRing.maximalIdeal _ ↔
        (chart.chart.V.toScheme.presheaf.stalkSpecializes hξVDpV).hom
          ((chart.chart.V.ι.stalkMap pV).hom s) ∈ IsLocalRing.maximalIdeal _
      rw [(chart.chart.V.ι.stalkSpecializes_stalkMap_apply ξV pV hξVDpV s).symm]
      rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal,
        mem_nonunits_iff, mem_nonunits_iff, not_iff_not]
      exact ⟨fun h => h.map (chart.chart.V.ι.stalkMap ξV).hom,
        fun h => isUnit_of_map_unit (chart.chart.V.ι.stalkMap ξV).hom _ h⟩
    exact h1.trans h2
  have hregW : IsRegularLocalRing
      (↥(W.left.presheaf.stalk p) ⧸ Ideal.comap (chart.chart.V.ι.stalkMap pV).hom
        (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV)) := by
    haveI hiso : IsIso (chart.chart.V.ι.stalkMap pV) := inferInstance
    have hbij : Function.Bijective (chart.chart.V.ι.stalkMap pV).hom :=
      ConcreteCategory.bijective_of_isIso _
    let e : ↥(W.left.presheaf.stalk p) ≃+* ↥(chart.chart.V.toScheme.presheaf.stalk pV) :=
      RingEquiv.ofBijective (chart.chart.V.ι.stalkMap pV).hom hbij
    let I : Ideal ↥(W.left.presheaf.stalk p) :=
      Ideal.comap (chart.chart.V.ι.stalkMap pV).hom
        (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV)
    have hmap : Ideal.map (e : ↥(W.left.presheaf.stalk p) →+* _) I =
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV :=
      Ideal.map_comap_of_surjective _ hbij.2 _
    let hequiv := Ideal.quotientEquiv I (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hξVDpV)
      e hmap.symm
    haveI := hreg'
    exact IsRegularLocalRing.of_ringEquiv hequiv.symm
  haveI hregI : IsRegularLocalRing
      (↥(W.left.presheaf.stalk
        ((Scheme.IdealSheafData.vanishingIdeal Dset).subschemeι.base y)) ⧸
        (Scheme.IdealSheafData.stalkIdeal (Scheme.IdealSheafData.vanishingIdeal Dset))
          ((Scheme.IdealSheafData.vanishingIdeal Dset).subschemeι.base y)) := by
    rw [show ((Scheme.IdealSheafData.vanishingIdeal Dset).subschemeι.base y) = p from rfl]
    exact htau.symm ▸ hregW
  exact IsRegularLocalRing.of_ringEquiv
    (Scheme.IdealSheafData.stalkQuotientStalkIdealEquiv
      (Scheme.IdealSheafData.vanishingIdeal Dset) y)

end HodgeAtoms
