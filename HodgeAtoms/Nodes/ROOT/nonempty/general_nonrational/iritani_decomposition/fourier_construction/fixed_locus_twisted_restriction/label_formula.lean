module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_weight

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

/-- The scalar action of every label of an absolute cocone on bundle sections. -/
abbrev BigJFixedLabelWeight (H : Grp (Over S)) (X : FppfSliceStack S)
    (Y : StackInGroupoids.{0})
    (p : (trivialCoherentAction (yonedaGrp.obj H) X.val).action ⟶
      (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj H))).toPseudofunctor.comp
        ((D).comp Y.toSchPseudofunctor))
    (K : StackFiniteLocallyFreeModule Y) (v : ∀ U : Over S, (U ⟶ H.X) → Γ(U.left, ⊤)) : Prop :=
  ∀ (U : Over S) (x : X.val.obj ⟨op U⟩) (g : U ⟶ H.X) s,
    K.carrier.val.map (bigJFixed_label_loop U x g p).op s = gammaSmul' K (v U g) s

/-- The same label formula holds for a represented line on the target. -/
theorem bigJFixed_label_formula
    (p : A ⟶ (π).comp ((D).comp Y.toSchPseudofunctor))
    (b : StackInGroupoids.Hom Y Z)
    (q : A ⟶ (π).comp ((D).comp Z.toSchPseudofunctor))
    (e : p ≫ (π).whiskerLeft ((D).whiskerLeft b) ≅ q)
    (K : StackFiniteLocallyFreeModule Y)
    (L : StackFiniteLocallyFreeModule Z)
    (en : K.carrier ≅ (stackFiniteLocallyFree_pullback (Z := Y) (Y := Z) b L).carrier)
    (v : ∀ U : Over S, (U ⟶ H.X) → Γ(U.left, ⊤))
    (h : BigJFixedLabelWeight H X Y p K v) :
    BigJFixedLabelWeight H X Z q L v :=
  fun U x g => bigJFixed_represented_weight p b q e K L en U x g (v U g) (h U x g)
end HodgeAtoms
