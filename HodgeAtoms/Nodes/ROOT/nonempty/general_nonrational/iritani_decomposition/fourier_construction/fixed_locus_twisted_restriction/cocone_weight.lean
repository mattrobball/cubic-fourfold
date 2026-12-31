module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.label_smul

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

/-- A scalar for a loop of the quotient cocone acts on the represented
bundle at any isomorphic postcomposition of that cocone. -/
theorem bigJFixed_cocone_weight (p : A ⟶ (π).comp ((D).comp Y.toSchPseudofunctor))
    (b : StackInGroupoids.Hom Y Z) (q : A ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (e : p ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ q)
    (L : StackFiniteLocallyFreeModule Z)
    (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) (r : Γ(U.left, ⊤))
    (h : ∀ s, L.carrier.val.map ((M b).map (bigJFixed_label_loop U x g p)).op s =
      gammaSmul' L r s) :
    ∀ s, L.carrier.val.map (bigJFixed_label_loop U x g q).op s = gammaSmul' L r s := by
  obtain ⟨i,hi,hw⟩ := bigJFixed_label_iso (Y := Z.toSchPseudofunctor) U x e
  have ht : i.hom.base.appTop.hom r = r := by
    have htop := congrArg (fun f : U.left ⟶ U.left => f.appTop) hi
    rw [htop,Scheme.Hom.id_appTop]
    rfl
  refine bigJFixed_square_smul L i _ _ (hw g) r r ht ?_
  rw [bigJFixed_label_map U x g p b] at h
  exact h
end HodgeAtoms
