module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.regular_sequence_conormal_comparison
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso.api
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.FieldTheory.PurelyInseparable.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.GradedAlgebra.TensorProduct
import Mathlib.RingTheory.Smooth.StandardSmooth
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Topology.Order.Basic
import TauCeti.RingTheory.Ideal.AssociatedGraded
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso

/-!
# The conormal algebra of a regular closed immersion

Mathlib has no symmetric algebra or graded algebra of a sheaf of modules on a scheme and no regular
immersions.  The sheaves `Sym_{𝒪_Z}(C_{Z/X})` and `C_{Z/X,*} = ⊕ₙ Iⁿ/Iⁿ⁺¹` are quasi-coherent, and
over the affine open `Z ∩ U = Spec (A / I)` of `Z`, where `U = Spec A` is an affine open of `X` and
`I = I_Z(U)`, their sections are `Sym_{A/I}(I/I²)` and `⊕ₙ Iⁿ/Iⁿ⁺¹`.  So the sheaf statement is
stated through `A / I`, `I / I² = Ideal.Cotangent I`, `SymmetricAlgebra (A / I)` and the
degree-graded `A/I`-algebra `(A / I) ⊗[A] reesAlgebra I = reesAlgebra I / I • reesAlgebra I`,
whose degree-`n` part is `Iⁿ / Iⁿ⁺¹`.  The canonical graded map is the unique `A/I`-algebra map
sending `x mod I²` to the degree-one class of `x`.
-/

open AlgebraicGeometry CategoryTheory Polynomial TensorProduct

universe u

@[expose] public section









/-- Let `i : Z ⟶ X` be a closed immersion of schemes with ideal sheaf `ker i`.  Suppose every point
`z` of `Z` has an affine open neighbourhood `U` of `i z` in `X` such that, for `A = 𝒪_X(U)` and
`I = (ker i)(U)`, the canonical map `Sym_{A/I}(I/I²) ⟶ ⊕ₙ Iⁿ/Iⁿ⁺¹` is an isomorphism of graded
`A/I`-algebras.  Then the same holds for every affine open `U` of `X`. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local"]
theorem HodgeAtoms.conormal_comparison_iso_of_local {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i]
    (_h : ∀ z : Z, ∃ U : X.affineOpens, i z ∈ (U : X.Opens) ∧
      HodgeAtoms.ConormalComparisonIso (i.ker.ideal U))
    (U : X.affineOpens) : HodgeAtoms.ConormalComparisonIso (i.ker.ideal U) := by
  classical
  have h_top : HodgeAtoms.ConormalComparisonIso (⊤ : Ideal Γ(X, U)) := by
    let φ₀ : SymmetricAlgebra (Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U)))
        (⊤ : Ideal Γ(X, U)).Cotangent →ₐ[Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U))]
        (Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U))) ⊗[Γ(X, U)] reesAlgebra (⊤ : Ideal Γ(X, U)) :=
      SymmetricAlgebra.lift 0
    have hsource : Subsingleton
        (SymmetricAlgebra (Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U)))
          (⊤ : Ideal Γ(X, U)).Cotangent) :=
      Module.subsingleton (Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U))) _
    have htarget : Subsingleton
        ((Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U))) ⊗[Γ(X, U)]
          reesAlgebra (⊤ : Ideal Γ(X, U))) :=
      Module.subsingleton (Γ(X, U) ⧸ (⊤ : Ideal Γ(X, U))) _
    have hφ₀ : Function.Bijective φ₀ := by
      constructor
      · intro x y _
        exact hsource.elim x y
      · intro y
        exact ⟨0, htarget.elim _ _⟩
    refine ⟨AlgEquiv.ofBijective φ₀ hφ₀, ?_⟩
    intro x
    exact htarget.elim _ _
  let I := i.ker.ideal U
  by_cases hI : I = ⊤
  · change HodgeAtoms.ConormalComparisonIso I
    rw [hI]
    exact h_top
  · have h_locality : ∀ (J : Ideal Γ(X, U)) (S : Set Γ(X, U)),
        Ideal.span S = ⊤ →
        (∀ f : S, HodgeAtoms.ConormalComparisonIso
          (J.map (algebraMap (Γ(X, U)) (Localization.Away (f : Γ(X, U)))))) →
        HodgeAtoms.ConormalComparisonIso J := by
      intro J S hS hlocal
      exact (HodgeAtoms.conormal_comparison_iso_principal_open_locality J).2 S hS hlocal
    have h_cover : ∃ S : Set Γ(X, U), Ideal.span S = ⊤ ∧
        ∀ f : S, HodgeAtoms.ConormalComparisonIso
          ((i.ker.ideal U).map
            (algebraMap (Γ(X, U)) (Localization.Away (f : Γ(X, U))))) := by
      exact HodgeAtoms.conormal_comparison_iso_neighborhood_principal_cover i _h U
    obtain ⟨S, hS, hSiso⟩ := h_cover
    exact h_locality I S hS hSiso

/-- For every regular closed immersion `i : Z → X` of schemes locally of finite type over `ℂ`, with
ideal sheaf `I = ker i`, `C_{Z/X} = I/I²` and conormal algebra `C_{Z/X,*} = ⊕ₙ Iⁿ/Iⁿ⁺¹`, the
canonical graded `𝒪_Z`-algebra map `Sym_{𝒪_Z}(C_{Z/X}) ⟶ C_{Z/X,*}` is an isomorphism.  Both sides
are quasi-coherent, so this is stated over every affine open `U = Spec A` of `X`: for
`I = I_Z(U) ⊆ A`, the canonical map `Sym_{A/I}(I/I²) ⟶ ⊕ₙ Iⁿ/Iⁿ⁺¹` of `A/I`-algebras, the
sections over `Z ∩ U = Spec (A/I)`, is an isomorphism. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra"]
theorem HodgeAtoms.regular_immersion_conormal_algebra
    {Z X : Scheme.{0}} (fZ : Z ⟶ Spec (.of ℂ)) (fX : X ⟶ Spec (.of ℂ))
    [LocallyOfFiniteType fZ] [LocallyOfFiniteType fX]
    (i : Z ⟶ X) (_hi : i ≫ fX = fZ) (hreg : HodgeAtoms.IsRegularClosedImmersion i)
    (U : X.affineOpens) :
    HodgeAtoms.ConormalComparisonIso (i.ker.ideal U) := by
  have := hreg.1
  refine HodgeAtoms.conormal_comparison_iso_of_local i (fun z => ?_) U
  obtain ⟨V, hzV, rs, hrs, hspan⟩ := hreg.2 z
  obtain ⟨φ, ⟨hφ, _hgraded⟩⟩ :=
    HodgeAtoms.regular_sequence_conormal_comparison rs hrs.toIsWeaklyRegular
  exact ⟨V, hzV, hspan ▸ ⟨φ, hφ⟩⟩
