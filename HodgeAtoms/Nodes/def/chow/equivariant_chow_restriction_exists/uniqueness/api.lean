module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test_exists
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.good_pair_nonempty
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "OpChow" X:max => equivariantOperationalChowRing X
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Torus s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Torus n) (Z).stack (Z).action

/-- A stable pair with positive codimension admits an induced test whose source has a geometric
point whenever the source test has one. -/
theorem exists_inducedTest_of_pos_codim
    (ρ : Torus s ⟶ Torus r) (X : AffineEquivariantDMStack k r)
    (g : EquivariantChowTest (X.restrictGroup ρ)) (j : ℤ)
    (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension)
    (hZ : Nonempty (GeometricPoint g.source.toStackOver.X))
    (hpos : 0 < a.codim) :
    ∃ (w : EquivariantChowTest X)
      (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
      (e : StackOver.Hom (Quot r w.source) (Mixed a g.source))
      (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
      IsEquivariantChowInducedTest ρ g a w e := by
  classical
  letI := a.pair.action
  letI := a.pair.openTorsor.act
  obtain ⟨w, e, hInd, himp⟩ :=
    equivariantChowInducedTest_exists ρ X g j a
  have hE : Nonempty a.pair.openTorsor.E.left :=
    edidinGrahamGoodPair_openTorsor_nonempty hpos a.pair
  have hW : Nonempty (GeometricPoint w.source.toStackOver.X) := himp hZ hE
  have hIndHe : ∀ U : Scheme.{u}ᵒᵖ,
      (e.left.app ⟨U⟩).toFunctor.IsEquivalence := by
    rcases hInd with
      ⟨U, E, hU, hAct, f, i, q, hf, hUnit, hcompat, hq, he, hmod1, hmod2⟩
    exact he
  exact ⟨w, hW, e, hIndHe, hInd⟩

/-- Two algebra homomorphisms from the operational Chow ring of `X` to that of the restricted
action that both satisfy the transport specification agree. -/
theorem isEquivariantOperationalChowRestriction_unique_uncond
    {ρ : Torus s ⟶ Torus r} {X : AffineEquivariantDMStack k r}
    {R R' : OpChow X →ₐ[ℚ] OpChow (X.restrictGroup ρ)}
    (hR : IsEquivariantOperationalChowRestriction ρ X R)
    (hR' : IsEquivariantOperationalChowRestriction ρ X R') :
    R = R' := by
  classical
  obtain ⟨hRdeg, hRtrans⟩ := hR
  obtain ⟨hR'deg, hR'trans⟩ := hR'
  have hgen : ∀ (p : ℤ) (c : EquivariantChowOperators X),
      c ∈ EquivariantOperationalChowClass X p →
      ∀ (hc : c ∈ OpChow X), R ⟨c, hc⟩ = R' ⟨c, hc⟩ := by
    intro p c hc hc'
    apply Subtype.ext
    funext g
    by_cases hZ : Nonempty (GeometricPoint g.source.toStackOver.X)
    · apply equivariantChowEnd_ext
      intro j x
      set z : ℤ := max (g.source.toStackOver.chowDimension - j)
        (g.source.toStackOver.chowDimension - (j - p)) with hz
      let c0 : ℕ := z.natAbs + 1
      have hc0 : max (g.source.toStackOver.chowDimension - j)
          (g.source.toStackOver.chowDimension - (j - p)) < (c0 : ℤ) := by
        rw [← hz]
        have hcast : ((z.natAbs + 1 : ℕ) : ℤ) = |z| + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]
        rw [show (c0 : ℤ) = ((z.natAbs + 1 : ℕ) : ℤ) from rfl, hcast]
        have := le_abs_self z
        omega
      have hc0j : g.source.toStackOver.chowDimension - j < (c0 : ℤ) :=
        lt_of_le_of_lt (le_max_left _ _) hc0
      have hc0p : g.source.toStackOver.chowDimension - (j - p) < (c0 : ℤ) :=
        lt_of_le_of_lt (le_max_right _ _) hc0
      let a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension :=
        mkStandardStablePair j g.source.toStackOver.chowDimension c0 hc0j
      have hcodim : (a.codim : ℤ) = (c0 : ℤ) := rfl
      have ha : g.source.toStackOver.chowDimension - (j - p) < (a.codim : ℤ) := by
        rw [hcodim]; exact hc0p
      have hpos : 0 < a.codim := by
        show 0 < c0
        dsimp [c0]
        omega
      obtain ⟨w, hW, e, he, hInd⟩ :=
        exists_inducedTest_of_pos_codim ρ X g j a hZ hpos
      exact equivariantChowTransport_component (hRtrans g j p a ha hZ w hW e he hInd
        ⟨c, hc'⟩ hc) (hR'trans g j p a ha hZ w hW e he hInd ⟨c, hc'⟩ hc) x
    · haveI : ∀ i, Subsingleton (EquivariantChowGroup g.source i) := fun i =>
        equivariantChowGroup_subsingleton g.source i hZ
      haveI : Subsingleton (equivariantChowTotalModule g.source : Type _) := by
        constructor
        intro x y
        apply DFinsupp.ext
        intro i
        exact Subsingleton.elim _ _
      haveI : Subsingleton (Module.End ℚ (equivariantChowTotalModule g.source : Type _)) := by
        constructor
        intro f g'
        ext x
        exact Subsingleton.elim _ _
      exact Subsingleton.elim _ _
  apply AlgHom.ext
  intro ac
  let p : (x : EquivariantChowOperators X) → x ∈ OpChow X → Prop :=
    fun x hx => R ⟨x, hx⟩ = R' ⟨x, hx⟩
  have hp : p ac.1 ac.2 := by
    refine Algebra.adjoin_induction (p := p) ?_ ?_ ?_ ?_ ac.2
    · intro x hx
      obtain ⟨q, hqx⟩ := Set.mem_iUnion.1 hx
      exact hgen q x hqx _
    · intro q
      exact (AlgHom.commutes R q).trans (AlgHom.commutes R' q).symm
    · intro x y hx hy hpx hpy
      show R ⟨x + y, _⟩ = R' ⟨x + y, _⟩
      rw [show (⟨x + y, _⟩ : OpChow X) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl,
        map_add, map_add, hpx, hpy]
    · intro x y hx hy hpx hpy
      show R ⟨x * y, _⟩ = R' ⟨x * y, _⟩
      rw [show (⟨x * y, _⟩ : OpChow X) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl,
        map_mul, map_mul, hpx, hpy]
  exact hp

end HodgeAtoms.Stack
