module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists
import all HodgeAtoms.Nodes.«def».chow.equivariant_chow_transport

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open scoped DirectSum MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Tgrp" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
local notation "OpChow" X:max => equivariantOperationalChowRing X
set_option quotPrecheck false in
local notation "Mixed" a:max Z:max =>
  (a).mixed (stackActionQuotientForget (Tgrp s) (Z).stack (Z).action)
set_option quotPrecheck false in
local notation "Quot" n:max Z:max => stackActionQuotient (Tgrp n) (Z).stack (Z).action

/-- An endomorphism of the total equivariant Chow module is determined by its values on the
summand inclusions. -/
theorem equivariantChowEnd_ext {n : ℕ} (Z : AffineEquivariantDMStack k n)
    {f g : Module.End ℚ (equivariantChowTotalModule Z : Type _)}
    (h : ∀ (j : ℤ) (x : EquivariantChowGroup Z j),
      f (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j x) =
      g (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j x)) :
    f = g :=
  DFinsupp.lhom_ext h

/-- A component of the transport predicate: for a degree-`j` input the two operators are
identified by the comparisons in the output degree `j - p`. -/
theorem EquivariantChowTransport.exists_component
    {Z : AffineEquivariantDMStack k s} {W : AffineEquivariantDMStack k r}
    {j p dimU : ℤ}
    {F : EquivariantChowGroup Z j ≃ₗ[ℚ] EquivariantChowGroup W (j + dimU - (s : ℤ) + (r : ℤ))}
    {F' : EquivariantChowGroup Z (j - p) ≃ₗ[ℚ] EquivariantChowGroup W (j - p + dimU - (s : ℤ) + (r : ℤ))}
    {cH : Module.End ℚ (equivariantChowTotalModule Z : Type _)}
    {cT : Module.End ℚ (equivariantChowTotalModule W : Type _)}
    (h : EquivariantChowTransport Z W j p dimU F F' cH cT)
    (x : EquivariantChowGroup Z j) :
    ∃ y : EquivariantChowGroup Z (j - p),
      cH ((DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j).toFun x) =
        (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) (j - p)).toFun y ∧
      cT ((DirectSum.of (fun i : ℤ => EquivariantChowGroup W i)
          (j + dimU - (s : ℤ) + (r : ℤ))).toFun (F.toFun x)) =
        (DirectSum.of (fun i : ℤ => EquivariantChowGroup W i)
          (j - p + dimU - (s : ℤ) + (r : ℤ))).toFun (F'.toFun y) :=
  h x

/-- Two endomorphisms of the total module satisfying the transport condition against the
same operator and the same comparisons agree on the degree-`j` summand. -/
theorem equivariantChowTransport_component
    {Z : AffineEquivariantDMStack k s} {W : AffineEquivariantDMStack k r}
    {j p dimU : ℤ}
    {F : EquivariantChowGroup Z j ≃ₗ[ℚ] EquivariantChowGroup W (j + dimU - (s : ℤ) + (r : ℤ))}
    {F' : EquivariantChowGroup Z (j - p) ≃ₗ[ℚ] EquivariantChowGroup W (j - p + dimU - (s : ℤ) + (r : ℤ))}
    {cH cH' : Module.End ℚ (equivariantChowTotalModule Z : Type _)}
    {cT : Module.End ℚ (equivariantChowTotalModule W : Type _)}
    (h : EquivariantChowTransport Z W j p dimU F F' cH cT)
    (h' : EquivariantChowTransport Z W j p dimU F F' cH' cT)
    (x : EquivariantChowGroup Z j) :
    cH (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j x) =
      cH' (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j x) := by
  obtain ⟨y, hy, hTy⟩ := EquivariantChowTransport.exists_component h x
  obtain ⟨y', hy', hTy'⟩ := EquivariantChowTransport.exists_component h' x
  have hyy' : y = y' := by
    apply F'.injective
    apply DirectSum.of_injective (β := fun i : ℤ => EquivariantChowGroup W i)
      (j - p + dimU - (s : ℤ) + (r : ℤ))
    exact hTy.symm.trans hTy'
  have hy2 : cH ((DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j) x) =
      (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) (j - p)) y := hy
  have hy'2 : cH' ((DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) j) x) =
      (DirectSum.of (fun i : ℤ => EquivariantChowGroup Z i) (j - p)) y' := hy'
  rw [hy2, hy'2, hyy']

/-- Two algebra homomorphisms from the operational Chow ring of `X` to that of the restricted
action that both satisfy the transport specification agree. -/
theorem isEquivariantOperationalChowRestriction_unique
    {ρ : Tgrp s ⟶ Tgrp r} {X : AffineEquivariantDMStack k r}
    (hEx : ∀ (g : EquivariantChowTest (X.restrictGroup ρ)) (j p : ℤ)
      (a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension)
      (ha : g.source.toStackOver.chowDimension - (j - p) < (a.codim : ℤ))
      (hZ : Nonempty (GeometricPoint g.source.toStackOver.X)),
      ∃ (w : EquivariantChowTest X)
        (hW : Nonempty (GeometricPoint w.source.toStackOver.X))
        (e : StackOver.Hom (Quot r w.source) (Mixed a g.source))
        (he : ∀ U : Scheme.{u}ᵒᵖ, (e.left.app ⟨U⟩).toFunctor.IsEquivalence),
        IsEquivariantChowInducedTest ρ g a w e)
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
      have hgt : ∃ c : ℕ, max (g.source.toStackOver.chowDimension - j)
          (g.source.toStackOver.chowDimension - (j - p)) < (c : ℤ) := by
        set z : ℤ := max (g.source.toStackOver.chowDimension - j)
          (g.source.toStackOver.chowDimension - (j - p)) with hz
        refine ⟨z.natAbs + 1, ?_⟩
        have hcast : ((z.natAbs + 1 : ℕ) : ℤ) = |z| + 1 := by
          rw [Nat.cast_add, Nat.cast_one, Int.natCast_natAbs]
        rw [hcast]
        have := le_abs_self z
        omega
      obtain ⟨c0, hc0⟩ := hgt
      have hc0j : g.source.toStackOver.chowDimension - j < (c0 : ℤ) :=
        lt_of_le_of_lt (le_max_left _ _) hc0
      have hc0p : g.source.toStackOver.chowDimension - (j - p) < (c0 : ℤ) :=
        lt_of_le_of_lt (le_max_right _ _) hc0
      let a : EdidinGrahamStablePair (K := k) s j g.source.toStackOver.chowDimension :=
        mkStandardStablePair j g.source.toStackOver.chowDimension c0 hc0j
      have hcodim : (a.codim : ℤ) = (c0 : ℤ) := rfl
      have ha : g.source.toStackOver.chowDimension - (j - p) < (a.codim : ℤ) := by
        rw [hcodim]; exact hc0p
      obtain ⟨w, hW, e, he, hInd⟩ := hEx g j p a ha hZ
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
      rw [show (⟨x + y, _⟩ : OpChow X) = ⟨x, hx⟩ + ⟨y, hy⟩ from rfl, map_add, map_add, hpx, hpy]
    · intro x y hx hy hpx hpy
      show R ⟨x * y, _⟩ = R' ⟨x * y, _⟩
      rw [show (⟨x * y, _⟩ : OpChow X) = ⟨x, hx⟩ * ⟨y, hy⟩ from rfl, map_mul, map_mul, hpx, hpy]
  exact hp

end HodgeAtoms.Stack
