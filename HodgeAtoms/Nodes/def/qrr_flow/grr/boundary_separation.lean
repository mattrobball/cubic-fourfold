module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_fiber_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.reglue_nodes.source_curve_pushout_glue_prestable.pushout_basic
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.Spectrum.Prime.Topology

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- In an ordered fibre cut, the two pieces meet exactly along the glued markings:
the preimage of either piece under the other map is the distinguished marking, and
the common image is a single point. -/
@[blueprint "HodgeAtoms.qrrFibreSeparation"]
theorem qrrFibreSeparation
    {K : Type} [Field K] [IsAlgClosed K] {n m k : ℕ}
    {P : PointedPrestableFamily (Spec (.of K)) n}
    {Q : PointedPrestableFamily (Spec (.of K)) m}
    {D : PointedPrestableFamily (Spec (.of K)) k}
    {a : Fin n} {b : Fin m} {e : OneNodeMarks a b ≃ Fin k}
    {l : P.total ⟶ D.total} {r : Q.total ⟶ D.total}
    (c : QrrFibreCut P Q D a b e l r) :
    l ⁻¹' Set.range r = Set.range (P.marking a) ∧
    r ⁻¹' Set.range l = Set.range (Q.marking b) ∧
    ∃ x, Set.range l ∩ Set.range r = {x} := by
  classical
  obtain ⟨-, -, hpb, -⟩ := Stack.pushoutBasic_A4 (S := Spec (.of K)) c.po
  have hw : ∀ s : Spec (.of K), l (P.marking a s) = r (Q.marking b s) := by
    intro s
    rw [← Scheme.Hom.comp_apply (P.marking a) l s,
      ← Scheme.Hom.comp_apply (Q.marking b) r s, c.po.w]
  have hleft : l ⁻¹' Set.range r = Set.range (P.marking a) := by
    ext x
    constructor
    · intro hx
      obtain ⟨y, hy⟩ := hx
      obtain ⟨z, hz1, -⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := l) (g := r) x y hy.symm
      refine ⟨hpb.isoPullback.inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_fst, hz1]
    · intro hx
      obtain ⟨s, hs⟩ := hx
      refine ⟨Q.marking b s, ?_⟩
      rw [← hs]
      exact (hw s).symm
  have hright : r ⁻¹' Set.range l = Set.range (Q.marking b) := by
    ext y
    constructor
    · intro hy
      obtain ⟨x, hx⟩ := hy
      obtain ⟨z, -, hz2⟩ :=
        Scheme.Pullback.exists_preimage_pullback (f := l) (g := r) x y hx
      refine ⟨hpb.isoPullback.inv z, ?_⟩
      rw [← Scheme.Hom.comp_apply, hpb.isoPullback_inv_snd, hz2]
    · intro hy
      obtain ⟨s, hs⟩ := hy
      refine ⟨P.marking a s, ?_⟩
      rw [← hs]
      exact hw s
  have hpoint : ∀ s : Spec (.of K),
      P.marking a s = P.marking a (IsLocalRing.closedPoint K) := by
    intro s
    congr 1
    exact @Subsingleton.elim (PrimeSpectrum K)
      (Ring.KrullDimLE.subsingleton_primeSpectrum K) s (IsLocalRing.closedPoint K)
  refine ⟨hleft, hright, l (P.marking a (IsLocalRing.closedPoint K)), ?_⟩
  ext p
  constructor
  · intro hp
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := hp
    have hu' : u ∈ l ⁻¹' Set.range r := ⟨v, hv.trans hu.symm⟩
    rw [hleft] at hu'
    obtain ⟨s, hs⟩ := hu'
    rw [Set.mem_singleton_iff, ← hu, ← hs, hpoint s]
  · intro hp
    rw [Set.mem_singleton_iff] at hp
    rw [hp]
    exact ⟨⟨P.marking a (IsLocalRing.closedPoint K), rfl⟩,
      ⟨Q.marking b (IsLocalRing.closedPoint K), (hw (IsLocalRing.closedPoint K)).symm⟩⟩

end HodgeAtoms
