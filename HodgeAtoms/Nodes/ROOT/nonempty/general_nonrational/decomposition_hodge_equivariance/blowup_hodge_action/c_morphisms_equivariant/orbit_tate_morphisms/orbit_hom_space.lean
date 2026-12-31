module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.LinearAlgebra.HodgeStructure
public import TauCeti.Geometry.Hodge.Tate.Twist

/-!
# Morphism spaces in the Tate orbit category

Objects are finite weight families of polarizable rational Hodge structures.
The complexification and its conjugation are those of HodgeConjecture; the
integer-weight opposed filtrations and their shifts use Tau Ceti. No lattice or
chosen polarization is part of an object.

Polarizing forms use Tau Ceti's normalized positivity convention
`0 < i^(p-q) Q(x, conjugate x)`. A classical form with weight factor
`(-1)^(n(n-1)/2)` is normalized by that factor; in the classical convention
twisting by `k` multiplies the form by `(-1)^k`.
-/

@[expose] public noncomputable section

open scoped TensorProduct DirectSum ComplexOrder
open TauCeti.Hodge

universe u

namespace HodgeAtoms.OrbitTate

/-- Canonical conjugation of a rational complexification, bundled for Tau Ceti. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space.rational_conjugation"]
def rationalConjugation (V : Type u) [AddCommGroup V] [Module ℚ V] :
    Conjugation (ℂ ⊗[ℚ] V) where
  toEquiv :=
    { toFun := HodgeStructure.conjugate V
      invFun := HodgeStructure.conjugate V
      left_inv := HodgeStructure.conjugate_conjugate V
      right_inv := HodgeStructure.conjugate_conjugate V
      map_add' := (HodgeStructure.conjugate V).map_add
      map_smul' := by
        intro z x
        induction x using TensorProduct.inductionOn with
        | tmul a v =>
          simp [HodgeStructure.conjugate, TensorProduct.smul_tmul',
            TensorProduct.map_tmul]
        | add x y hx hy => simp_all [smul_add] }
  involutive := HodgeStructure.conjugate_conjugate V

/-- Hodge--Riemann relations for a rational form, in normalized positivity convention.
The complex form is Mathlib's scalar extension of the rational form. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space.rational_polarization"]
structure IsRationalPolarization {V : Type u} [AddCommGroup V] [Module ℚ V]
    {n : ℤ} (hs : HodgeStructureOn (ℂ ⊗[ℚ] V) (rationalConjugation V) n)
    (Q : LinearMap.BilinForm ℚ V) : Prop where
  symm_weight : ∀ x y, Q y x = (n.negOnePow : ℚ) * Q x y
  nondegenerate : Q.Nondegenerate
  orthogonal : ∀ p, ∀ x ∈ hs.F p, ∀ y ∈ hs.F (n + 1 - p),
    Q.baseChange ℂ x y = 0
  positive : ∀ p, ∀ x ∈ hs.piece p, x ≠ 0 →
    0 < Complex.I ^ (2 * p - n) *
      Q.baseChange ℂ x (HodgeStructure.conjugate V x)

/-- Polarizable rational Hodge structures, presented by their finitely many pure weight
components. Polarizability is existence of a rational form, not a chosen form or lattice. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space.polarizable_hodge_objects"]
structure PolarizableHodgeQ where
  carrier : ℤ → Type u
  [addCommGroup : ∀ n, AddCommGroup (carrier n)]
  [module : ∀ n, Module ℚ (carrier n)]
  [finite : ∀ n, FiniteDimensional ℚ (carrier n)]
  hodge : ∀ n, HodgeStructureOn (ℂ ⊗[ℚ] carrier n) (rationalConjugation (carrier n)) n
  polarizable : ∀ n, ∃ Q : LinearMap.BilinForm ℚ (carrier n),
    IsRationalPolarization (hodge n) Q
  finite_support : {n | Nontrivial (carrier n)}.Finite

attribute [instance] PolarizableHodgeQ.addCommGroup PolarizableHodgeQ.module
  PolarizableHodgeQ.finite

namespace PolarizableHodgeQ

/-- Rational Hodge morphisms, as a subspace of families of rational linear maps.
Only their complexifications must preserve the filtrations. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space.polarizable_hodge_morphisms"]
def homSpace (H H' : PolarizableHodgeQ.{u}) :
    Submodule ℚ (∀ n, H.carrier n →ₗ[ℚ] H'.carrier n) where
  carrier := {f | ∀ n p x, x ∈ (H.hodge n).F p →
    (f n).baseChange ℂ x ∈ (H'.hodge n).F p}
  zero_mem' := by
    intro n p x hx
    simp
  add_mem' := by
    intro f g hf hg n p x hx
    simpa using ((H'.hodge n).F p).add_mem (hf n p x hx) (hg n p x hx)
  smul_mem' := by
    intro a f hf n p x hx
    simpa using (((H'.hodge n).F p).restrictScalars ℚ).smul_mem a (hf n p x hx)

/-- The Tate twist has weight-`n` carrier `H.carrier (n + 2*k)` and filtration
`F^p = F^(p+k)`. The construction proves polarizability and finite weight support. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space.tate_twist"]
def tateTwist (H : PolarizableHodgeQ.{u}) (k : ℤ) : PolarizableHodgeQ.{u} where
  carrier n := H.carrier (n + 2 * k)
  hodge n :=
    { F p := (H.hodge (n + 2 * k)).F (p + k)
      F_antitone := fun _ _ h => (H.hodge (n + 2 * k)).F_antitone (by omega)
      F_top := by
        obtain ⟨p, hp⟩ := (H.hodge (n + 2 * k)).F_top
        exact ⟨p - k, by simpa using hp⟩
      opposed := by
        intro p
        simpa only [show n + 2 * k + 1 - (p + k) = n + 1 - p + k by omega]
          using (H.hodge (n + 2 * k)).opposed (p + k) }
  polarizable n := by
    obtain ⟨Q, hQ⟩ := H.polarizable (n + 2 * k)
    refine ⟨Q, ?_, hQ.nondegenerate, ?_, ?_⟩
    · intro x y
      simpa [Int.negOnePow_add, Int.negOnePow_two_mul] using hQ.symm_weight x y
    · intro p x hx y hy
      apply hQ.orthogonal (p + k) x hx y
      convert hy using 1
      congr 2
      omega
    · intro p x hx hx0
      have hx' : x ∈ (H.hodge (n + 2 * k)).piece (p + k) := by
        simpa only [HodgeStructureOn.mem_piece_iff, HodgeStructureOn.mem_conjF_iff,
          show n + 2 * k - (p + k) = n - p + k by omega] using hx
      convert hQ.positive (p + k) x hx' hx0 using 1
      congr 2
      omega
  finite_support := by
    have hinj : Function.Injective (fun n : ℤ => n + 2 * k) :=
      fun _ _ h => add_right_cancel h
    exact Set.Finite.preimage (f := fun n : ℤ => n + 2 * k) hinj.injOn H.finite_support

end PolarizableHodgeQ

/-- The actual morphism space in the Tate orbit category:
the `k`-th summand is the rational Hodge morphism space to the `k`-th Tate twist. -/
@[blueprint "ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.c_morphisms_equivariant.orbit_tate_morphisms.orbit_hom_space"]
abbrev orbitHomSpace (H H' : PolarizableHodgeQ.{u}) :=
  DirectSum ℤ (fun k => ↥(H.homSpace (H'.tateTwist k)))

end HodgeAtoms.OrbitTate
