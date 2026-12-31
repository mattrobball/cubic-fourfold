module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.is_toroidal_embedding
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk
public import TauCeti.AlgebraicGeometry.Scheme.Stalk.Specializes
public import Hironaka.Algebra.Local.Defs
public import StacksFrontier.AlgebraicGeometry.Spaces.Chow.KeyFormula.MinimalPrimeResidueField
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_boundary_is_snc_at_regular
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_finite
import Hironaka.Scheme.Snc.Dictionary
import Hironaka.Scheme.Snc.DictionaryOrder
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Scheme.Smooth.AdaptedCoordinates
import Hironaka.Scheme.Smooth.Origin
import Hironaka.Scheme.Snc.TrivialTotalTransform
import Hironaka.Scheme.IdealSheaf.Order.Along
import Hironaka.Algebra.Local.RegularSystem
import Hironaka.Resolution.Algebraic.Wlo05.ChainIdealColonRegular
import Hironaka.Scheme.Snc.ParameterSubset
import Hironaka.Resolution.Algebraic.Snc.DictionaryBoundary
import Hironaka.Resolution.Algebraic.Kol07.Prop37.Prop37Local
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Scheme.Regular.Locus
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.AtPoint
import StacksFrontier.AlgebraicGeometry.SmoothAtFiber.Locality
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
import StacksFrontier.Topology.Dimension.ClosedSubsetDimension
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.SmoothAtPoint

/-!
# Local simple normal crossings package at a closed point of a toroidal embedding

At a closed point `p` of a nonsingular toroidal embedding `U ⊆ W`, a toroidal chart and the
toric boundary SNC lemma at the image point give a regular system of parameters of
`𝒪_{W,p}` whose members cut out the boundary components through `p` (one parameter per
component, bijectively), every minimal prime of the boundary stalk ideal arises from a
boundary component, and finite intersections of boundary components through `p` are
irreducible in some neighbourhood of `p`. This is the local input for the three boundary
complex regularity steps (face uniqueness, closure is a union of strata, generalizations).
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The prime of a specialization `η ⤳ x` in `𝒪_{X,x}` is the stalk at `x` of the vanishing
ideal of the reduced component `closure {η}`. -/
theorem primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton
    {X : Scheme} {η x : X} (h : η ⤳ x) :
    Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h =
      (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure {η})) x) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let hηU : η ∈ U := h.mem_open U.isOpen hxU
  letI : Algebra (X.presheaf.obj (Opposite.op U)) (X.presheaf.stalk x) :=
    (X.presheaf.germ U x hxU).hom.toAlgebra
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x)
      (hU.primeIdealOf (⟨x, hxU⟩ : U)).asIdeal :=
    hU.isLocalization_stalk (⟨x, hxU⟩ : U)
  have hmap :=
    IsLocalization.map_under
      (hU.primeIdealOf (⟨x, hxU⟩ : U)).asIdeal.primeCompl
      (X.presheaf.stalk x)
      (Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h)
  have hcomap :=
    TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal hU hxU h
  rw [Hironaka.Sequence.stalkIdeal_vanishingIdeal_closure_singleton ⟨U, hU⟩ hηU hxU]
  refine hmap.symm.trans ?_
  rw [Ideal.under_def, RingHom.algebraMap_toAlgebra (X.presheaf.germ U x hxU).hom]
  congr 1

/-- The prime of a composite specialization `ξ ⤳ x ⤳ p` is contained in the prime of
`x ⤳ p`. -/
theorem primeOfSpecializes_le_of_trans {X : Scheme} {ξ x p : X} (h1 : ξ ⤳ x) (h2 : x ⤳ p) :
    Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes (h1.trans h2) ≤
      Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h2 := by
  intro a ha
  have hcomp := DFunLike.congr_fun (congrArg ConcreteCategory.hom
    (TopCat.Presheaf.stalkSpecializes_comp X.presheaf h1 h2)) a
  have ha2 : (X.presheaf.stalkSpecializes (h1.trans h2)).hom a ∈
      IsLocalRing.maximalIdeal _ := ha
  rw [← hcomp] at ha2
  show (X.presheaf.stalkSpecializes h2).hom a ∈ IsLocalRing.maximalIdeal _
  by_contra hcon
  have hunit : IsUnit ((X.presheaf.stalkSpecializes h2).hom a) := by
    by_contra hc
    exact hcon ((IsLocalRing.mem_maximalIdeal _).mpr hc)
  exact ((IsLocalRing.mem_maximalIdeal _).mp ha2)
    (by simpa using hunit.map (X.presheaf.stalkSpecializes h1).hom)

/-- Local SNC package at a closed point of a nonsingular toroidal embedding: a regular
system of parameters of `𝒪_{W,p}` with one member per boundary component through `p`
cutting out that component's local prime, every minimal prime of the boundary stalk ideal
coming from a boundary component, and irreducibility near `p` of finite intersections of
boundary components through `p`. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.boundary_complex_local_snc"]
theorem toroidalBoundaryComplex_localSncAt_closed
    (W : Over (Spec (CommRingCat.of ℂ)))
    [AlgebraicGeometry.IsIntegral W.left] [IsSeparated W.hom] [LocallyOfFiniteType W.hom] [QuasiCompact W.hom]
    [Smooth W.hom]
    (U : W.left.Opens) (hU : IsToroidalEmbedding W U)
    (p : W.left) (hp : IsClosed ({p} : Set W.left)) :
    ∃ (n : ℕ) (w : Fin n → W.left.presheaf.stalk p)
      (ι : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
            p ∈ toroidalBoundaryComplex.component r} → Fin n),
      IsLocalRing.IsRegularSystemOfParameters w ∧
      (∀ (r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
              p ∈ toroidalBoundaryComplex.component r})
        (h : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint ⤳ p),
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h = Ideal.span {w (ι r)}) ∧
      (∀ (r r' : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
              p ∈ toroidalBoundaryComplex.component r}), ι r = ι r' → r.1 = r'.1) ∧
      (∀ P ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
          ⟨(U : Set W.left)ᶜ, U.isOpen.isClosed_compl⟩) p)).minimalPrimes,
        ∃ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
              p ∈ toroidalBoundaryComplex.component r},
          ∀ h : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint ⤳ p,
            Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h = P) ∧
      (∀ (S : Finset (toroidalBoundaryComplex W.left (U : Set W.left)).Ray)
        (hS : ∀ r ∈ S, p ∈ toroidalBoundaryComplex.component r),
        ∃ V : W.left.Opens, p ∈ V ∧ IsIrreducible
          ((⋂ r ∈ S, (toroidalBoundaryComplex.component r : Set W.left)) ∩
            (V : Set W.left))) := by
  classical
  haveI : TopologicalSpace.NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType W.hom
  haveI hfinRay : Finite (toroidalBoundaryComplex W.left (U : Set W.left)).Ray :=
    (toroidalBoundaryComplex_finite U.isOpen).2
  haveI : Fintype {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
      p ∈ toroidalBoundaryComplex.component r} := Fintype.ofFinite _
  haveI hregW : IsRegularLocalRing (W.left.presheaf.stalk p) :=
    AlgebraicGeometry.isRegularLocalRing_stalk (k := ℂ) W.hom p
  obtain ⟨tchart⟩ := hU p hp
  let c := tchart.chart
  haveI : Etale c.eta := c.eta_etale
  haveI : LocallyOfFiniteType c.X.X.hom := c.X.locallyOfFiniteType
  haveI : IsLocallyNoetherian c.X.X.left :=
    LocallyOfFiniteType.isLocallyNoetherian c.X.X.hom
  set pV : c.V.toScheme := ⟨p, c.p_mem_V⟩ with hpVdef
  set q : c.X.X.left := c.eta.base pV with hqdef
  have hpVSmooth : Stacks.InfinitesimalLifting.SmoothAt (c.V.ι ≫ W.hom) pV :=
    Stacks.InfinitesimalLifting.smoothAt_of_smooth _ _
  have hqSmooth : Stacks.InfinitesimalLifting.SmoothAt c.X.X.hom q := by
    have h1 : Stacks.InfinitesimalLifting.SmoothAt (c.eta ≫ c.X.X.hom) pV := by
      rw [c.eta_over_base]
      exact hpVSmooth
    exact (Stacks.InfinitesimalLifting.smoothAt_comp_iff_of_etale c.eta
      c.X.X.hom pV).mp h1
  haveI hregX : IsRegularLocalRing (c.X.X.left.presheaf.stalk q) := by
    have hmem : q ∈ c.X.X.hom.smoothLocus := by
      rw [AlgebraicGeometry.Scheme.Hom.mem_smoothLocus_iff_exists_smooth]
      obtain ⟨Uq, hqU, hUq⟩ := hqSmooth
      exact ⟨Uq, hqU, (Stacks.InfinitesimalLifting.smooth_ι_comp_iff_smooth_resLE _ Uq).mpr hUq⟩
    exact AlgebraicGeometry.Scheme.mem_regularLocus.mp
      ((AlgebraicGeometry.Scheme.Hom.mem_regularLocus_iff_mem_smoothLocus _).mpr hmem)
  haveI hregV : IsRegularLocalRing (c.V.toScheme.presheaf.stalk pV) :=
    AlgebraicGeometry.isRegularLocalRing_stalk (k := ℂ) (c.V.ι ≫ W.hom) pV
  obtain ⟨n, z, hz, hminX⟩ :=
    toricVarietyOver_boundary_isSncAt_of_isRegularLocalRing c.X q
  let EW : W.left.IdealSheafData :=
    AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
      ⟨(U : Set W.left)ᶜ, U.isOpen.isClosed_compl⟩
  have hsuppEW : EW.support =
      ⟨(U : Set W.left)ᶜ, U.isOpen.isClosed_compl⟩ :=
    AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal _
  let ZX : Closeds c.X.X.left :=
    ⟨(Set.range c.X.embedding.left)ᶜ,
      c.X.embedding_isOpenImmersion.base_open.isOpen_range.isClosed_compl⟩
  let EX : c.X.X.left.IdealSheafData := AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal ZX
  have hcomap_eq : EX.comap c.eta = EW.comap c.V.ι := by
    have hredEX : AlgebraicGeometry.IsReduced EX.subscheme :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ZX
    have hredE : AlgebraicGeometry.IsReduced EW.subscheme :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _
    have hred1 : AlgebraicGeometry.IsReduced (EX.comap c.eta).subscheme :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_comap_of_smooth EX c.eta hredEX
    have hred2 : AlgebraicGeometry.IsReduced (EW.comap c.V.ι).subscheme :=
      Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_comap_of_smooth EW c.V.ι hredE
    apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq
      _ _ hred1 hred2
    rw [AlgebraicGeometry.Scheme.IdealSheafData.support_comap,
      AlgebraicGeometry.Scheme.IdealSheafData.support_comap,
      AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal, hsuppEW]
    ext v
    exact (tchart.torus_preimage v).not.symm
  let f : c.X.X.left.presheaf.stalk q →+* c.V.toScheme.presheaf.stalk pV :=
    (c.eta.stalkMap pV).hom
  let wV : Fin n → c.V.toScheme.presheaf.stalk pV := fun i => f (z i)
  have hspan_wV : Ideal.span (Set.range wV) =
      IsLocalRing.maximalIdeal (c.V.toScheme.presheaf.stalk pV) := by
    have h1 : Set.range wV = f '' Set.range z := Set.range_comp f z
    rw [h1, ← Ideal.map_span, hz.1]
    exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale c.eta pV
  have hdim_wV : (n : WithBot ℕ∞) = ringKrullDim (c.V.toScheme.presheaf.stalk pV) := by
    rw [hz.2, Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale c.eta pV]
  have hwV : IsLocalRing.IsRegularSystemOfParameters wV := ⟨hspan_wV, hdim_wV⟩
  have hminV : ∀ Q ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (EW.comap c.V.ι)) pV).minimalPrimes,
      ∃ i, Q = Ideal.span {wV i} := by
    intro Q hQ
    rw [← hcomap_eq, AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_comap] at hQ
    have hQprime : Q.IsPrime := hQ.1.1
    have hle_comap : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EX) q ≤ Q.comap f :=
      Ideal.map_le_iff_le_comap.mp hQ.1.2
    obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hle_comap
    obtain ⟨i, rfl⟩ := hminX P hPmin
    have hwi_prime : (Ideal.span {wV i}).IsPrime :=
      AlgebraicGeometry.isPrime_span_singleton_of_parameters hspan_wV.symm hdim_wV i
    have hmap_le : ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EX) q).map f ≤ Ideal.span {wV i} := by
      calc ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EX) q).map f
          ≤ (Ideal.span {z i}).map f := Ideal.map_mono hPmin.1.2
        _ = Ideal.span {wV i} := by simp [wV, Ideal.map_span]
    have hwi_le_Q : Ideal.span {wV i} ≤ Q :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hPQ (Ideal.mem_span_singleton_self (z i))))
    exact ⟨i, le_antisymm (hQ.2 ⟨hwi_prime, hmap_le⟩ hwi_le_Q) hwi_le_Q⟩
  haveI hiso : IsIso (c.V.ι.stalkMap pV) := inferInstance
  have hbij : Function.Bijective (c.V.ι.stalkMap pV).hom :=
    ConcreteCategory.bijective_of_isIso _
  let e : W.left.presheaf.stalk p ≃+* c.V.toScheme.presheaf.stalk pV :=
    RingEquiv.ofBijective (c.V.ι.stalkMap pV).hom hbij
  let w : Fin n → W.left.presheaf.stalk p := fun i => e.symm (wV i)
  have hw : IsLocalRing.IsRegularSystemOfParameters w :=
    Hironaka.Sequence.isRegularSystemOfParameters_comp_ringEquiv e.symm hwV
  have heq_ringhom : (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) =
      (c.V.ι.stalkMap pV).hom := rfl
  have hcomap_map : ∀ I : Ideal (W.left.presheaf.stalk p),
      Ideal.comap (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV)
        (Ideal.map (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) I) = I := by
    intro I
    rw [Ideal.map_comap_of_equiv]
    exact Ideal.comap_of_equiv e
  have hmap_min : ∀ P ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EW) p).minimalPrimes,
      Ideal.map (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) P ∈
        ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (EW.comap c.V.ι)) pV).minimalPrimes := by
    intro P hP
    rw [AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_comap, ← heq_ringhom]
    obtain ⟨⟨hPpr, hPle⟩, hPmin⟩ := hP
    refine ⟨⟨?_, Ideal.map_mono hPle⟩, ?_⟩
    · haveI := hPpr
      rw [Ideal.map_comap_of_equiv]
      exact Ideal.comap_isPrime
        (e.symm : c.V.toScheme.presheaf.stalk pV →+* W.left.presheaf.stalk p) P
    · intro Q' hQ' hle'
      haveI : Q'.IsPrime := hQ'.1
      have hle_P : Ideal.comap
          (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) Q' ≤ P := by
        have h : Ideal.comap (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) Q' ≤
            Ideal.comap (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV)
              (Ideal.map (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) P) :=
          Ideal.comap_mono hle'
        rwa [hcomap_map] at h
      have hle_comap : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EW) p ≤
          Ideal.comap (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) Q' :=
        Ideal.map_le_iff_le_comap.mp hQ'.2
      have hPle' := hPmin
        ⟨Ideal.comap_isPrime
          (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) Q', hle_comap⟩ hle_P
      have h : Ideal.map (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) P ≤
          Ideal.map (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV)
            (Ideal.comap (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) Q') :=
        Ideal.map_mono hPle'
      rwa [Ideal.map_comap_of_surjective
        (e : W.left.presheaf.stalk p →+* c.V.toScheme.presheaf.stalk pV) e.surjective] at h
  have hminW : ∀ P ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EW) p).minimalPrimes,
      ∃ i, P = Ideal.span {w i} := by
    intro P hP
    obtain ⟨i, hi⟩ := hminV _ (hmap_min P hP)
    refine ⟨i, ?_⟩
    have h2 : Ideal.map (e : W.left.presheaf.stalk p →+* _) (Ideal.span {w i}) =
        Ideal.span {wV i} := by
      rw [Ideal.map_span]
      simp [w, Set.image_singleton]
    have h3 := congrArg (Ideal.comap (e : W.left.presheaf.stalk p →+* _)) hi
    rw [hcomap_map, ← h2, hcomap_map] at h3
    exact h3
  have hgen_spec : ∀ (r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray),
      p ∈ toroidalBoundaryComplex.component r →
      ∀ h : (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint ⤳ p,
      Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h ∈
        ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EW) p).minimalPrimes := by
    intro r hr h
    have hgen : IsGenericPoint (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r : Set W.left) :=
      (toroidalBoundaryComplex.component r).isIrreducible'.isGenericPoint_genericPoint
        (toroidalBoundaryComplex.component r).isClosed
    have hcl : closure
        ({(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint} : Set W.left) =
        (toroidalBoundaryComplex.component r : Set W.left) := hgen
    rw [primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton h]
    refine Hironaka.Sequence.stalkIdeal_vanishingIdeal_mem_minimalPrimes EW ?_ h
    rw [hsuppEW, TopologicalSpace.Closeds.mem_genericPoints_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hcl]
      exact toroidalBoundaryComplex.component_subset_compl r
    · rw [hcl]
      exact (toroidalBoundaryComplex.component r).isIrreducible
    · intro T hT hET
      rw [hcl]
      have hFsub : closure T ⊆ (U : Set W.left)ᶜ :=
        closure_minimal hT.1 U.isOpen.isClosed_compl
      have hle : (⟨closure T, hT.2.closure, isClosed_closure⟩ :
          TopologicalSpace.IrreducibleCloseds W.left) ≤
          toroidalBoundaryComplex.component r :=
        toroidalBoundaryComplex.le_component_of_subset hFsub
          (by rw [← hcl]; exact hET.trans subset_closure)
      exact subset_closure.trans (SetLike.coe_subset_coe.mpr hle)
  have hex : ∀ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        p ∈ toroidalBoundaryComplex.component r},
      ∃ i, ∀ h : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint ⤳ p,
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h = Ideal.span {w i} := by
    intro r
    have hgenr : IsGenericPoint
        (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r.1 : Set W.left) :=
      (toroidalBoundaryComplex.component r.1).isIrreducible'.isGenericPoint_genericPoint
        (toroidalBoundaryComplex.component r.1).isClosed
    have h0 := hgenr.specializes r.2
    obtain ⟨i, hi⟩ := hminW _ (hgen_spec r.1 r.2 h0)
    refine ⟨i, fun h => ?_⟩
    rw [show h = h0 from Subsingleton.elim h h0]
    exact hi
  choose ι hι using hex
  have hinjι : ∀ (r r' : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
        p ∈ toroidalBoundaryComplex.component r}), ι r = ι r' → r.1 = r'.1 := by
    intro r r' hii
    have hgenr : IsGenericPoint
        (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r.1 : Set W.left) :=
      (toroidalBoundaryComplex.component r.1).isIrreducible'.isGenericPoint_genericPoint
        (toroidalBoundaryComplex.component r.1).isClosed
    have hgenr' : IsGenericPoint
        (toroidalBoundaryComplex.component r'.1).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r'.1 : Set W.left) :=
      (toroidalBoundaryComplex.component r'.1).isIrreducible'.isGenericPoint_genericPoint
        (toroidalBoundaryComplex.component r'.1).isClosed
    have hr0 := hgenr.specializes r.2
    have hr'0 := hgenr'.specializes r'.2
    have hEq : (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure
          {(toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint})) p) =
        (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        (TopologicalSpace.Closeds.closure
          {(toroidalBoundaryComplex.component r'.1).isIrreducible'.genericPoint})) p) := by
      rw [← primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton hr0,
        ← primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton hr'0,
        hι r hr0, hι r' hr'0, hii]
    have hgen_eq : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint =
        (toroidalBoundaryComplex.component r'.1).isIrreducible'.genericPoint :=
      Hironaka.Sequence.eq_of_stalkIdeal_vanishingIdeal_closure_eq hr0 hr'0 hEq
    apply toroidalBoundaryComplex.component_injective
    apply SetLike.coe_injective
    have hclr : closure
        ({(toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint} : Set W.left) =
        (toroidalBoundaryComplex.component r.1 : Set W.left) := hgenr
    have hclr' : closure
        ({(toroidalBoundaryComplex.component r'.1).isIrreducible'.genericPoint} : Set W.left) =
        (toroidalBoundaryComplex.component r'.1 : Set W.left) := hgenr'
    rw [← hclr, ← hclr', hgen_eq]
  have hsurj : ∀ P ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal EW) p).minimalPrimes,
      ∃ r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
          p ∈ toroidalBoundaryComplex.component r},
        ∀ h : (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint ⤳ p,
          Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes h = P := by
    intro P hP
    obtain ⟨η, hη, hηp, hηP⟩ :=
      Hironaka.Sequence.exists_mem_genericPoints_of_mem_minimalPrimes EW hP
    rw [hsuppEW, TopologicalSpace.Closeds.mem_genericPoints_iff] at hη
    obtain ⟨r, hr⟩ : ∃ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
        toroidalBoundaryComplex.component r =
          (⟨closure {η}, hη.1.2, isClosed_closure⟩ :
            TopologicalSpace.IrreducibleCloseds W.left) := by
      have hFmem : (⟨closure {η}, hη.1.2, isClosed_closure⟩ :
          TopologicalSpace.IrreducibleCloseds W.left) ∈
          Set.range (toroidalBoundaryComplex.component
            (T := W.left) (U := (U : Set W.left))) := by
        rw [toroidalBoundaryComplex.range_component]
        refine ⟨hη.1.1, ?_⟩
        intro E hE hFE
        have hle := hη.2 ⟨hE, E.isIrreducible⟩ hFE
        exact SetLike.coe_subset_coe.mpr hle
      obtain ⟨r, hr⟩ := hFmem
      exact ⟨r, hr⟩
    have hpη : p ∈ closure {η} := specializes_iff_mem_closure.mp hηp
    have hpr : p ∈ toroidalBoundaryComplex.component r := by
      rw [hr]
      exact hpη
    refine ⟨⟨r, hpr⟩, ?_⟩
    intro h
    have hgenr : IsGenericPoint
        (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint
        (toroidalBoundaryComplex.component r : Set W.left) :=
      (toroidalBoundaryComplex.component r).isIrreducible'.isGenericPoint_genericPoint
        (toroidalBoundaryComplex.component r).isClosed
    have hηeq : (toroidalBoundaryComplex.component r).isIrreducible'.genericPoint = η := by
      have hclos_eq : TopologicalSpace.Closeds.closure
          {(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint} =
          TopologicalSpace.Closeds.closure {η} := by
        apply TopologicalSpace.Closeds.ext
        show closure {(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint} =
          closure {η}
        calc closure {(toroidalBoundaryComplex.component r).isIrreducible'.genericPoint}
            = (toroidalBoundaryComplex.component r : Set W.left) := hgenr
          _ = closure {η} := by simp [hr]
      apply Hironaka.Sequence.eq_of_stalkIdeal_vanishingIdeal_closure_eq h hηp
      rw [hclos_eq]
    rw [primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton h, hηeq]
    exact hηP
  have hirr : ∀ (S : Finset (toroidalBoundaryComplex W.left (U : Set W.left)).Ray)
      (hS : ∀ r ∈ S, p ∈ toroidalBoundaryComplex.component r),
      ∃ V : W.left.Opens, p ∈ V ∧ IsIrreducible
        ((⋂ r ∈ S, (toroidalBoundaryComplex.component r : Set W.left)) ∩
          (V : Set W.left)) := by
    intro S hS
    set Zset : Set W.left :=
      ⋂ r ∈ S, (toroidalBoundaryComplex.component r : Set W.left) with hZdef
    have hZclosed : IsClosed Zset :=
      isClosed_biInter (fun r _ => (toroidalBoundaryComplex.component r).isClosed)
    set Zc : TopologicalSpace.Closeds W.left := ⟨Zset, hZclosed⟩ with hZcdef
    have hpZ : p ∈ Zset := Set.mem_biInter hS
    have hcover : ∀ y ∈ Zset, ∃ η ∈ Zc.genericPoints, y ∈ closure {η} := by
      intro y hy
      have hmem : (⟨y, hy⟩ : Zc) ∈ ⋃₀ irreducibleComponents Zc := by
        rw [sUnion_irreducibleComponents]
        exact Set.mem_univ _
      obtain ⟨C, hC, hyC⟩ := Set.mem_sUnion.mp hmem
      obtain ⟨hCirr, hCmax⟩ := hC
      have himg : IsIrreducible (Subtype.val '' C) :=
        hCirr.image _ continuous_subtypeVal.continuousOn
      set η := himg.closure.genericPoint with hηdef
      have hgenη : IsGenericPoint η (closure (Subtype.val '' C)) :=
        himg.closure.isGenericPoint_genericPoint isClosed_closure
      have hclη : closure {η} = closure (Subtype.val '' C) := hgenη
      refine ⟨η, ?_, ?_⟩
      · rw [TopologicalSpace.Closeds.mem_genericPoints_iff, hclη]
        refine ⟨⟨?_, himg.closure⟩, ?_⟩
        · exact closure_minimal (fun x hx => by
            obtain ⟨y', -, rfl⟩ := hx
            exact y'.2) hZclosed
        · intro T hT hsub
          have hpre : IsIrreducible (Subtype.val ⁻¹' T) :=
            Stacks.isIrreducible_preimage_subtypeVal hT.2 hT.1
          have hCsub : C ⊆ Subtype.val ⁻¹' T :=
            fun y' hy' => hsub (subset_closure ⟨y', hy', rfl⟩)
          have hle : Subtype.val ⁻¹' T ⊆ C := hCmax hpre hCsub
          intro t ht
          have htC : (⟨t, hT.1 ht⟩ : Zc) ∈ C := hle ht
          exact subset_closure ⟨⟨t, hT.1 ht⟩, htC, rfl⟩
      · rw [hclη]
        exact subset_closure ⟨⟨y, hy⟩, hyC, rfl⟩
    have hvan : AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal Zc =
        (⨆ r : {r // r ∈ S}, AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
          ⟨(toroidalBoundaryComplex.component r.1 : Set W.left),
            (toroidalBoundaryComplex.component r.1).isClosed⟩).radical := by
      rw [← AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal_support]
      congr 1
      rw [AlgebraicGeometry.Scheme.IdealSheafData.support_iSup]
      ext y
      simp [AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal]
      show y ∈ Zset ↔ ∀ a ∈ S, y ∈ (toroidalBoundaryComplex.component a : Set W.left)
      rw [hZdef]
      exact Set.mem_iInter₂
    have hminZ' : ∀ P ∈ ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
        Zc) p)).minimalPrimes,
        P = Ideal.span (w '' (ι ''
          {r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
              p ∈ toroidalBoundaryComplex.component r} | r.1 ∈ S})) := by
      intro P hP
      rw [hvan, Hironaka.Sequence.minimalPrimes_stalkIdeal_radical,
        AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal_iSup] at hP
      have hstalkr : ∀ r : {r // r ∈ S},
          (AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
            ⟨(toroidalBoundaryComplex.component r.1 : Set W.left),
              (toroidalBoundaryComplex.component r.1).isClosed⟩) p) =
            Ideal.span {w (ι ⟨r.1, hS r.1 r.2⟩)} := by
        intro r
        have hgenr : IsGenericPoint
            (toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint
            (toroidalBoundaryComplex.component r.1 : Set W.left) :=
          (toroidalBoundaryComplex.component r.1).isIrreducible'.isGenericPoint_genericPoint
            (toroidalBoundaryComplex.component r.1).isClosed
        have hclos : (⟨(toroidalBoundaryComplex.component r.1 : Set W.left),
            (toroidalBoundaryComplex.component r.1).isClosed⟩ :
            TopologicalSpace.Closeds W.left) =
            TopologicalSpace.Closeds.closure
              {(toroidalBoundaryComplex.component r.1).isIrreducible'.genericPoint} :=
          TopologicalSpace.Closeds.ext hgenr.symm
        rw [hclos,
          ← primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton
            (hgenr.specializes (hS r.1 r.2))]
        exact hι ⟨r.1, hS r.1 r.2⟩ _
      simp only [hstalkr] at hP
      have hspan_eq : (⨆ r : {r // r ∈ S}, Ideal.span {w (ι ⟨r.1, hS r.1 r.2⟩)}) =
          Ideal.span (w '' (ι ''
            {r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
                p ∈ toroidalBoundaryComplex.component r} | r.1 ∈ S})) := by
        rw [← Ideal.span_range_eq_iSup]
        congr 1
        ext y
        constructor
        · rintro ⟨r, rfl⟩
          exact ⟨ι ⟨r.1, hS r.1 r.2⟩, ⟨⟨r.1, hS r.1 r.2⟩, r.2, rfl⟩, rfl⟩
        · rintro ⟨z, ⟨r, hrS, rfl⟩, rfl⟩
          exact ⟨⟨r.1, hrS⟩, rfl⟩
      rw [hspan_eq] at hP
      obtain ⟨⟨hPpr, hPle⟩, hPmin⟩ := hP
      have hprimeS : (Ideal.span (w '' (ι ''
          {r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
              p ∈ toroidalBoundaryComplex.component r} | r.1 ∈ S}))).IsPrime := by
        have hT : (ι ''
            {r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
                p ∈ toroidalBoundaryComplex.component r} | r.1 ∈ S}) =
            ↑((Finset.univ.filter
              (fun r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
                p ∈ toroidalBoundaryComplex.component r} => r.1 ∈ S)).image ι) := by
          simp [Finset.coe_image, Finset.coe_filter]
        rw [hT]
        exact Hironaka.Resolution.isPrime_span_image_finset hw.1.symm hw.2 _
      exact le_antisymm (hPmin ⟨hprimeS, le_refl _⟩ hPle) hPle
    obtain ⟨η₀, hη₀, hpη₀⟩ := hcover p hpZ
    have hprime_of_generic : ∀ η ∈ Zc.genericPoints, ∀ (hspec : η ⤳ p),
        Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hspec =
          Ideal.span (w '' (ι ''
            {r : {r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray //
                p ∈ toroidalBoundaryComplex.component r} | r.1 ∈ S})) := by
      intro η hη hspec
      have hmem : Stacks.AlgebraicGeometry.Scheme.primeOfSpecializes hspec ∈
          ((AlgebraicGeometry.Scheme.IdealSheafData.stalkIdeal (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal
            Zc) p)).minimalPrimes := by
        rw [primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton hspec]
        refine Hironaka.Sequence.stalkIdeal_vanishingIdeal_mem_minimalPrimes _ ?_ hspec
        rw [AlgebraicGeometry.Scheme.IdealSheafData.support_vanishingIdeal]
        exact hη
      exact hminZ' _ hmem
    have huniq : ∀ η ∈ Zc.genericPoints, p ∈ closure {η} → η = η₀ := by
      intro η hη hpη
      have hspec : η ⤳ p := specializes_iff_mem_closure.mpr hpη
      have hspec₀ : η₀ ⤳ p := specializes_iff_mem_closure.mpr hpη₀
      apply Hironaka.Sequence.eq_of_stalkIdeal_vanishingIdeal_closure_eq hspec hspec₀
      rw [← primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton hspec,
        ← primeOfSpecializes_eq_tauCetiStalkIdeal_vanishingIdeal_closure_singleton hspec₀,
        hprime_of_generic η hη hspec, hprime_of_generic η₀ hη₀ hspec₀]
    set s : Set (Set W.left) :=
      (fun η => closure {η}) '' {η ∈ Zc.genericPoints | p ∉ closure {η}} with hsdef
    have hsfin : s.Finite :=
      (Zc.genericPoints_finite.subset (Set.sep_subset _ _)).image _
    have hVclosed : IsClosed (⋃₀ s) :=
      hsfin.isClosed_sUnion (fun t ht => by
        obtain ⟨η, -, rfl⟩ := ht
        exact isClosed_closure)
    have hpV : p ∉ ⋃₀ s := by
      intro hpU
      obtain ⟨t, ht, hpt⟩ := Set.mem_sUnion.mp hpU
      obtain ⟨η, ⟨-, hpη⟩, rfl⟩ := ht
      exact hpη hpt
    refine ⟨⟨(⋃₀ s)ᶜ, hVclosed.isOpen_compl⟩, hpV, ?_⟩
    have heq : Zset ∩ (⋃₀ s)ᶜ = closure {η₀} ∩ (⋃₀ s)ᶜ := by
      apply Set.Subset.antisymm
      · intro y hy
        obtain ⟨η, hη, hyη⟩ := hcover y hy.1
        refine ⟨?_, hy.2⟩
        rcases eq_or_ne η η₀ with rfl | hne
        · exact hyη
        · exfalso
          apply hy.2
          exact Set.mem_sUnion.mpr
            ⟨closure {η}, ⟨η, ⟨hη, fun hpη => hne (huniq η hη hpη)⟩, rfl⟩, hyη⟩
      · intro y hy
        refine ⟨?_, hy.2⟩
        have hη₀sub : closure {η₀} ⊆ Zset :=
          (TopologicalSpace.Closeds.mem_genericPoints_iff Zc η₀).mp hη₀ |>.1.1
        exact hη₀sub hy.1
    show IsIrreducible (Zset ∩ (⋃₀ s)ᶜ)
    rw [heq]
    refine ⟨⟨p, hpη₀, hpV⟩, ?_⟩
    intro U₁ U₂ hU₁ hU₂ h₁ h₂
    obtain ⟨a, ha⟩ := h₁
    obtain ⟨b, hb⟩ := h₂
    have haU₁ : a ∈ U₁ := ha.2
    have haL : a ∈ closure {η₀} := ha.1.1
    have haV : a ∈ (⋃₀ s)ᶜ := ha.1.2
    have hbU₂ : b ∈ U₂ := hb.2
    have hbL : b ∈ closure {η₀} := hb.1.1
    have hbV : b ∈ (⋃₀ s)ᶜ := hb.1.2
    obtain ⟨z, hz⟩ := isIrreducible_singleton.closure.isPreirreducible
      (U₁ ∩ (⋃₀ s)ᶜ) (U₂ ∩ (⋃₀ s)ᶜ) (hU₁.inter hVclosed.isOpen_compl)
      (hU₂.inter hVclosed.isOpen_compl) ⟨a, haL, haU₁, haV⟩ ⟨b, hbL, hbU₂, hbV⟩
    refine ⟨z, ?_⟩
    simp only [Set.mem_inter_iff]
    exact ⟨⟨hz.1, hz.2.1.2⟩, ⟨hz.2.1.1, hz.2.2.1⟩⟩
  exact ⟨n, w, ι, hw, hι, hinjι, hsurj, hirr⟩

end HodgeAtoms


