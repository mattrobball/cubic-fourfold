module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.RingTheory.Ideal.CotangentBaseChange
public import TauCeti.Algebra.Bialgebra.SymmetricAlgebra.BaseChange
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso.api
public import Mathlib.GroupTheory.MonoidLocalization.Away
public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Mathlib.RingTheory.LocalProperties.Projective
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.InvSubmonoid
public import Mathlib.RingTheory.OreLocalization.Ring
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.UniformSpace.Basic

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






/-- The conormal comparison property is preserved by principal localization and is local on a
principal-open cover. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra.conormal_comparison_local.principal_open_locality"]
theorem HodgeAtoms.conormal_comparison_iso_principal_open_locality
    {A : Type*} [CommRing A] (I : Ideal A) :
    (∀ f : A, HodgeAtoms.ConormalComparisonIso I →
      HodgeAtoms.ConormalComparisonIso
        (I.map (algebraMap A (Localization.Away f)))) ∧
    (∀ S : Set A, Ideal.span S = ⊤ →
      (∀ f : S, HodgeAtoms.ConormalComparisonIso
        (I.map (algebraMap A (Localization.Away (f : A))))) →
      HodgeAtoms.ConormalComparisonIso I) := by
  constructor
  · intro f hI
    exact HodgeAtoms.conormal_comparison_iso_principal_localization I f hI
  · intro S hS hlocal
    exact HodgeAtoms.conormal_comparison_iso_of_principal_cover_localizations I S hS hlocal




