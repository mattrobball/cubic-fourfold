module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.closed_immersion_pushforward_preserves_coherence
public import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite.projective_space_coherent_cohomology_finite
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Topology.AlexandrovDiscrete
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules

/-!
# Finiteness of coherent cohomology on a closed subscheme of `ℙⁿ_k`

Serre's theorem (Hartshorne III.5.2 (a)) over a field `k`: if `X` is a closed subscheme of
`ℙⁿ_k = Proj k[T₀, …, Tₙ]` and `F` is a coherent `𝒪_X`-module, then `Hʲ(X, F)` is a
finite-dimensional `k`-vector space for every `j`.

Mathlib has no notion of coherent module and no `k`-module structure on sheaf cohomology, so both
are written out here:

* `ℙⁿ_k` is `Proj 𝒜` for the standard grading `𝒜 = MvPolynomial.homogeneousSubmodule` of
  `k[T₀, …, Tₙ]` (variables indexed by `Fin (n + 1)`), with structure morphism
  `Proj.toSpecZero 𝒜` followed by `Spec.map (algebraMap k (𝒜 0))`. This is the model used by the
  sibling node `separated_curve_h_quasi_projective`, so the two nodes fit together in the parent.
  HodgeConjecture's `ProjectiveSpace` is the base change `Spec k ×_{Spec ℤ} Proj ℤ[T₀, …, Tₙ]`
  and is not used.
* `Hʲ(X, F)` is `Sheaf.H` (`Ext` from the constant sheaf `ℤ`) of the abelian sheaf underlying
  `F`, i.e. derived-functor cohomology.
* A coherent module is one of finite type such that the kernel of every map `𝒪_U^m → F|_U`
  given by finitely many sections over an open `U` is again of finite type
  (Stacks, coherent modules).
* The `k`-structure on `Hʲ(X, F)` comes from `k → Γ(X, 𝒪_X)`: a global function acts on `F` by
  multiplication, and `Hʲ(X, -)` is applied to this endomorphism. The resulting vector space is
  bundled as an object of `ModuleCat k`, so the statement names its structure explicitly.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Let `k` be a field, `n : ℕ`, `X` a scheme with a closed immersion `i : X ⟶ ℙⁿ_k =
Proj k[T₀, …, Tₙ]`, regarded as a `k`-scheme through `i` followed by `ℙⁿ_k ⟶ Spec k`, and `F` a
coherent `𝒪_X`-module. Then for every `j`, the derived-functor cohomology `Hʲ(X, F)` of the abelian
sheaf underlying `F`, with its `k`-vector space structure induced from `k → Γ(X, 𝒪_X)`, is a
finite-dimensional `k`-vector space. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite"]
theorem projective_coherent_cohomology_finite
    (k : Type u) [Field k] (n : ℕ) (X : Scheme.{u})
    (i : X ⟶ Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k))
    [IsClosedImmersion i] (F : X.Modules) (hF : SheafOfModules.IsCoherent F) (j : ℕ) :
    letI : X.Over (Spec (.of k)) := ⟨
      (i ≫ Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
        Spec.map (CommRingCat.ofHom
          (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0))))⟩
    FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F j) := by
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  let p : Proj A ⟶ Spec (.of k) :=
    Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap k (A 0)))
  let : X.Over (Spec (.of k)) := ⟨i ≫ p⟩
  let : (Proj A).Over (Spec (.of k)) := ⟨p⟩
  let : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  let G := (Scheme.Modules.pushforward i).obj F
  have hG : SheafOfModules.IsCoherent G :=
    closed_immersion_pushforward_preserves_coherence k n X i F hF
  have hP : FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology G j) :=
    projective_space_coherent_cohomology_finite k n G hG j
  let e := AlgebraicGeometry.Scheme.Hom.cohomologyPushforwardBaseLinearEquiv
    (f := i) k F j
  exact FiniteDimensional.of_injective e.symm.toLinearMap e.symm.injective

end HodgeAtoms
