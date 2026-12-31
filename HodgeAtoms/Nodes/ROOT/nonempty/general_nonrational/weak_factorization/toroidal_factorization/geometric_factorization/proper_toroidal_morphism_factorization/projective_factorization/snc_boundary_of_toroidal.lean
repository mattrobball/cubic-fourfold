module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.nonsingular
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.toroidal_boundary_complex.api
public import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
public import Hironaka.Scheme.Resolution.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_embedding.toric_boundary_is_snc_at_regular
import Hironaka.Scheme.Snc.Dictionary
import Hironaka.Scheme.Snc.DictionaryOrder
import Hironaka.Resolution.Algebraic.Snc.DictionaryComponents
import Hironaka.Resolution.Algebraic.Hir64.OpenPieceTransport
import Hironaka.Scheme.Smooth.AdaptedCoordinates
import Hironaka.Scheme.Smooth.Origin
import Hironaka.Scheme.Snc.TrivialTotalTransform
import Hironaka.Algebra.Local.RegularSystem
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Composition
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleStalkDimension
import StacksFrontier.AlgebraicGeometry.Properties.ReducedSubschemeSmoothPullback
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme
import StacksFrontier.AlgebraicGeometry.Spaces.ReducedClosedSubspace
import StacksFrontier.RingTheory.RegularLocalRing.FlatLocalHom
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

namespace HodgeAtoms

/-- The boundary of a nonsingular toroidal embedding without self-intersection is a simple
normal crossings divisor: its irreducible components are smooth and cross transversally in
the toroidal charts. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.geometric_factorization.proper_toroidal_morphism_factorization.projective_factorization.snc_boundary_of_toroidal"]
theorem nonsingularToroidalEmbedding_isSncDivisor_compl
    {W : Over (Spec (CommRingCat.of ℂ))}
    [AlgebraicGeometry.IsIntegral W.left] [IsProper W.hom] [Smooth W.hom]
    (U : W.left.Opens) (hU : IsNonsingularToroidalEmbedding W U)
    (hcomp : ∀ r : (toroidalBoundaryComplex W.left (U : Set W.left)).Ray,
      Smooth (reducedClosedSubschemeι
        ⟨toroidalBoundaryComplex.component r,
          (toroidalBoundaryComplex.component r).isClosed⟩ ≫ W.hom)) :
    Scheme.IsSncDivisor (U : Set W.left)ᶜ := by
  classical
  have : IsSeparated W.hom := inferInstance
  have : LocallyOfFiniteType W.hom := inferInstance
  have : QuasiCompact W.hom := inferInstance
  have : NoetherianSpace W.left :=
    Stacks.AlgebraicGeometry.noetherianSpace_of_locallyOfFiniteType (R := ℂ) W.hom
  let Z : Closeds W.left := ⟨(U : Set W.left)ᶜ, isClosed_compl_iff.mpr U.isOpen⟩
  let E : W.left.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal Z
  have hsuppE : E.support = Z := Scheme.IdealSheafData.support_vanishingIdeal Z
  have : Finite E.support.genericPoints := by
    rw [hsuppE]
    exact Closeds.genericPoints_finite Z
  refine ⟨E.componentFamily, ?_, ?_⟩
  · rw [← Hironaka.Sequence.isSncBoundary_iff_isSnc_componentFamily (k := ℂ) W.hom]
    intro x _
    -- Pick a closed point p in the closure of {x} to obtain a toroidal chart around x.
    obtain ⟨p, hpcl, hpclosed⟩ :=
      isClosed_closure.exists_closed_singleton (Set.singleton_nonempty x |>.closure)
    obtain ⟨tchart⟩ := hU.1 p hpclosed
    let c := tchart.chart
    have : Etale c.eta := c.eta_etale
    have : LocallyOfFiniteType c.X.X.hom := c.X.locallyOfFiniteType
    have : IsLocallyNoetherian c.X.X.left := LocallyOfFiniteType.isLocallyNoetherian c.X.X.hom
    have hxV : x ∈ c.V := (specializes_iff_mem_closure.mpr hpcl).mem_open c.V.isOpen c.p_mem_V
    let y : c.V.toScheme := ⟨x, hxV⟩
    have hy : c.V.ι y = x := rfl
    let q : c.X.X.left := c.eta y
    -- Smoothness of W gives regularity of O_{V, y}, which descends along the étale stalk map.
    have : Smooth (c.V.ι ≫ W.hom) := inferInstance
    have hregV : IsRegularLocalRing (c.V.toScheme.presheaf.stalk y) :=
      AlgebraicGeometry.isRegularLocalRing_stalk (k := ℂ) (c.V.ι ≫ W.hom) y
    have hregX : IsRegularLocalRing (c.X.X.left.presheaf.stalk q) := by
      let φ : c.X.X.left.presheaf.stalk q →+* c.V.toScheme.presheaf.stalk y :=
        (c.eta.stalkMap y).hom
      letI : Algebra (c.X.X.left.presheaf.stalk q) (c.V.toScheme.presheaf.stalk y) :=
        φ.toAlgebra
      have : Module.Flat (c.X.X.left.presheaf.stalk q) (c.V.toScheme.presheaf.stalk y) :=
        Flat.stalkMap c.eta y
      have : IsLocalHom (algebraMap (c.X.X.left.presheaf.stalk q)
          (c.V.toScheme.presheaf.stalk y)) := by
        rw [RingHom.algebraMap_toAlgebra]
        exact inferInstance
      exact Stacks.IsRegularLocalRing.of_flat_of_isLocalHom (c.V.toScheme.presheaf.stalk y)
    -- Apply the toric boundary SNC lemma at the regular point q.
    let ZX : Closeds c.X.X.left :=
      ⟨(Set.range c.X.embedding.left)ᶜ,
        c.X.embedding_isOpenImmersion.base_open.isOpen_range.isClosed_compl⟩
    let EX : c.X.X.left.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal ZX
    obtain ⟨n, z, hz, hminX⟩ :=
      toricVarietyOver_boundary_isSncAt_of_isRegularLocalRing c.X q
    -- Pull back the regular system of parameters along the étale map c.eta.
    let f : c.X.X.left.presheaf.stalk q →+* c.V.toScheme.presheaf.stalk y :=
      (c.eta.stalkMap y).hom
    let w : Fin n → c.V.toScheme.presheaf.stalk y := fun i => f (z i)
    have hspan_w : Ideal.span (Set.range w) = maximalIdeal (c.V.toScheme.presheaf.stalk y) := by
      have h1 : Set.range w = f '' Set.range z := Set.range_comp f z
      rw [h1, ← Ideal.map_span, hz.1]
      exact AlgebraicGeometry.map_maximalIdeal_stalkMap_of_etale c.eta y
    have hdim_w : (n : WithBot ℕ∞) = ringKrullDim (c.V.toScheme.presheaf.stalk y) := by
      rw [hz.2, Stacks.AlgebraicGeometry.ringKrullDim_stalk_eq_of_etale c.eta y]
    have hw : IsRegularSystemOfParameters w := ⟨hspan_w, hdim_w⟩
    -- Identify the two pullbacks EX.comap c.eta and E.comap c.V.ι as reduced ideals with the same
    -- support on c.V.
    have hcomap_eq : EX.comap c.eta = E.comap c.V.ι := by
      have hredEX : AlgebraicGeometry.IsReduced EX.subscheme :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal ZX
      have hredE : AlgebraicGeometry.IsReduced E.subscheme :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal Z
      have hred1 : AlgebraicGeometry.IsReduced (EX.comap c.eta).subscheme :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_comap_of_smooth EX c.eta hredEX
      have hred2 : AlgebraicGeometry.IsReduced (E.comap c.V.ι).subscheme :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme_comap_of_smooth E c.V.ι hredE
      apply Stacks.AlgebraicGeometry.Scheme.IdealSheafData.eq_of_isReduced_subscheme_of_support_eq _ _ hred1 hred2
      rw [Scheme.IdealSheafData.support_comap, Scheme.IdealSheafData.support_comap,
        Scheme.IdealSheafData.support_vanishingIdeal, hsuppE]
      ext v
      exact (tchart.torus_preimage v).not.symm
    -- Every minimal prime of (E.comap c.V.ι)_y is generated by some w i.
    have hminV : ∀ Q ∈ ((Scheme.IdealSheafData.stalkIdeal (E.comap c.V.ι)) y).minimalPrimes,
        ∃ i, Q = Ideal.span {w i} := by
      intro Q hQ
      rw [← hcomap_eq, Scheme.IdealSheafData.stalkIdeal_comap] at hQ
      have hQprime : Q.IsPrime := hQ.1.1
      have hle_comap : (Scheme.IdealSheafData.stalkIdeal EX) q ≤ Q.comap f :=
        Ideal.map_le_iff_le_comap.mp hQ.1.2
      obtain ⟨P, hPmin, hPQ⟩ := Ideal.exists_minimalPrimes_le hle_comap
      obtain ⟨i, rfl⟩ := hminX P hPmin
      have hwi_prime : (Ideal.span {w i}).IsPrime :=
        AlgebraicGeometry.isPrime_span_singleton_of_parameters hspan_w.symm hdim_w i
      have hmap_le : ((Scheme.IdealSheafData.stalkIdeal EX) q).map f ≤ Ideal.span {w i} := by
        calc ((Scheme.IdealSheafData.stalkIdeal EX) q).map f
            ≤ (Ideal.span {z i}).map f := Ideal.map_mono hPmin.1.2
          _ = Ideal.span {w i} := by simp [w, Ideal.map_span]
      have hwi_le_Q : Ideal.span {w i} ≤ Q :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hPQ (Ideal.mem_span_singleton_self (z i))))
      exact ⟨i, le_antisymm (hQ.2 ⟨hwi_prime, hmap_le⟩ hwi_le_Q) hwi_le_Q⟩
    -- Transport back along the open immersion c.V.ι from y to x.
    rw [← hy]
    apply Hironaka.Sequence.exists_isRegularSystemOfParameters_apply_of_comap c.V.ι E ⊥ y
    refine ⟨n, w, hw, hminV, ∅, ?_⟩
    simp
  · have h1 : E.componentFamily.support = E.support :=
      AlgebraicGeometry.support_componentFamily E
    rw [h1, hsuppE]
    rfl

end HodgeAtoms
