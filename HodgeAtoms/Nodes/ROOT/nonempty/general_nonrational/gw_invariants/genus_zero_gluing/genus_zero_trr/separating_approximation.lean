module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_ambient

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.scheme_approximation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_approximation.model
public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
/-- The universal curve, as a stack over the complex numbers. -/
local notation "U(" V "," X ")" => (⟨StableMapMarkedCotangentPresentation.U V,
  (StableMapMarkedCotangentPresentation.π V).vcomp (StackOver.toBase X)⟩ : StackOver S₀)
/-- The universal curve over a smooth stack of stable maps has approximations by schemes. -/
theorem hasSchemeApproximations_universalCurve {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)} {b : ℤ}
    (hM : IsSeparatedDMFiniteType M(Y,k,β)) (smooth : SmoothAlgebraicStackOfDimension M(Y,k,β) b)
    (W : StableMapMarkedCotangentPresentation Y k β hM.1)
    (ρ : StackOver.Hom U(W,M(Y,k,β)) M(Y,k,β)) (hρ : ρ.left = W.π) : HasSchemeApproximations ρ := by
  rw [hasSchemeApproximations_iff]
  intro M h g
  obtain ⟨P,n,q,prop,flat,_,inj⟩ := stableMap_schemeApproximation hM smooth M h g
  exact ⟨P,n,q,prop,flat,exists_scheme_universalCurve hM.1 W ρ hρ P q,inj⟩

end HodgeAtoms
