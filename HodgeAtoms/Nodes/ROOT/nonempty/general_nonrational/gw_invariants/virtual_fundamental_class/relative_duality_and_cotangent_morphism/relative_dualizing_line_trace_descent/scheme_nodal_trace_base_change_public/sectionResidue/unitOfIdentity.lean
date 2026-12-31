module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_pushforward_composition_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.native_etale_lift_monoidal_public.schemeDerivedPullbackId

public section

open CategoryTheory AlgebraicGeometry _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme.Modules (derivedStructureSheaf derivedAdjunction
  derivedPullbackStructureSheafIso)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard

/-- The canonical map from the structure sheaf to its derived direct image along the identity. -/
noncomputable def structureSheafIdentityUnit (S : Scheme.{u}) : derivedStructureSheaf S ⟶
    (Stacks.Duality.derivedPushforward (𝟙 S)).obj (derivedStructureSheaf S) :=
  (derivedAdjunction (𝟙 S)).homEquiv _ _ (derivedPullbackStructureSheafIso (𝟙 S)).hom

/-- If a left adjoint is isomorphic to the identity, the adjoint of an isomorphism is an isomorphism. -/
theorem isIso_homEquiv_of_iso_id {A : Type*} [Category* A] {L R : A ⥤ A} (adj : L ⊣ R)
    (e : L ≅ 𝟭 A) {M N : A} (f : L.obj M ≅ N) : IsIso (adj.homEquiv M N f.hom) := by
  have : L.Full := Functor.Full.of_iso e.symm
  have : L.Faithful := Functor.Faithful.of_iso e.symm
  rw [Adjunction.homEquiv_unit]
  infer_instance

/-- The canonical map from the structure sheaf to its derived direct image along the identity is an
isomorphism. -/
theorem isIso_structureSheafIdentityUnit (S : Scheme.{u}) : IsIso (structureSheafIdentityUnit S) := by
  unfold structureSheafIdentityUnit
  exact isIso_homEquiv_of_iso_id (derivedAdjunction (𝟙 S)) (schemeDerivedPullbackId S) _

end HodgeAtoms
