module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cocone_weight

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

variable {S : Scheme.{0}} {H : Grp (Over S)} {X : FppfSliceStack S}
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => (trivialCoherentAction (yonedaGrp.obj H) X.val).action
local notation "M" => Pseudofunctor.CoGrothendieck.map
variable {Y Z : StackInGroupoids.{0}}

/-- Read a scalar on a represented bundle from a twist on the source of
the quotient map, via the carrier identification and the cocone comparison. -/
theorem bigJFixed_represented_weight
    (p : A ⟶ (π).comp ((D).comp Y.toSchPseudofunctor))
    (b : StackInGroupoids.Hom Y Z)
    (q : A ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (e : p ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ q)
    (K : StackFiniteLocallyFreeModule Y)
    (L : StackFiniteLocallyFreeModule Z)
    (en : K.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Y) (Y := Z) b L).carrier)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) (r : Γ(U.left, ⊤))
    (h : ∀ s, K.carrier.val.map (bigJFixed_label_loop U x g p).op s = gammaSmul' K r s) :
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g q).op s = gammaSmul' L r s := by
  have hc := bigJFixed_bundle_smul («A» := Y) (B := Z) b K L en
    (bigJFixed_label_loop U x g p) r h
  exact bigJFixed_cocone_weight (Y := Y) (Z := Z) p b q e L U x g r hc
end HodgeAtoms
