module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Spectral.Prespectral

public noncomputable section

open Polynomial
open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A morphism between affine schemes is an isomorphism if the induced ring map of global
sections is an isomorphism. -/
theorem isIso_of_isAffine_of_appTop_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine X]
    [IsAffine Y] [IsIso f.appTop] : IsIso f :=
  Stacks.AlgebraicGeometry.isIso_of_isAffine_of_isIso_appTop f inferInstance

/-- An isomorphism of schemes induces a ring equivalence of global sections. -/
def globalSectionsRingEquiv {X Y : Scheme.{u}} (e : X ≅ Y) : Γ(X, ⊤) ≃+* Γ(Y, ⊤) :=
  (asIso (Scheme.Γ.map e.inv.op)).commRingCatIsoToRingEquiv

/-- A proper morphism between schemes with finite fibres has finite target-side structure. -/
theorem isFinite_of_isProper_of_finite_fibres {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    (hfin : ∀ y : Y, (f ⁻¹' {y}).Finite) : IsFinite f := by
  have : LocallyQuasiFinite f := LocallyQuasiFinite.of_finite_preimage_singleton f hfin
  exact IsFinite.of_isProper_of_locallyQuasiFinite f

end HodgeAtoms
