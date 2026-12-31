module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.identity_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_power

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
variable {S : Scheme.{0}} (H : Grp (Over S))
    (X : FppfSliceStack S)
set_option quotPrecheck false
local notation "π" => (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor
local notation "D" => (Over.forget S).op.toPseudofunctor
local notation "A" => trivialCoherentAction (yonedaGrp.obj H) X.val
local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false
/-- Compare periods after pullback along a map compatible with the cocone. -/
theorem bigJFixed_cocone_power {Y Z : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule Y) (N : StackFiniteLocallyFreeModule Z)
    (b : StackInGroupoids.Hom Y Z)
    (e : L.carrier ≅ (stackFiniteLocallyFree_pullback b N).carrier)
    (p : (A).action ⟶ (π).comp ((D).comp Y.toSchPseudofunctor))
    (q : (A).action ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (w : p ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ q)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) (m : ℕ)
    (h : ∀ s, (fun t => N.carrier.val.map (bigJFixed_label_loop U x g q).op t)^[m] s = s) :
    ∀ s, (fun t => L.carrier.val.map (bigJFixed_label_loop U x g p).op t)^[m] s = s := by
  obtain ⟨i,_,hi⟩ := bigJFixed_label_iso U x w
  refine bigJFixed_pull_power b L N e _ m ?_
  rw [bigJFixed_label_map]
  exact bigJFixed_loop_power N i _ _ (hi g) m h
end HodgeAtoms
