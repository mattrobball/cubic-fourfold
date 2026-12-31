module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Category.CommAlgCat.PolynomialResolution.Map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_resolution

@[expose] public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Opposite
open PresheafPolynomial

universe w



/-- The presheaf polynomial adjunction. -/
abbrev PolyAdj {C : Type w} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{w}) :=
  Adjunction.adjunctionOfEquivLeft (homEquiv A) (private_decl% (homEquiv_natural A))

/-- The presheaf polynomial comonad. -/
abbrev PolyG {C : Type w} [SmallCategory C] (A : Cᵒᵖ ⥤ CommRingCat.{w}) :=
  (PolyAdj A).toComonad






end HodgeAtoms.Stack
