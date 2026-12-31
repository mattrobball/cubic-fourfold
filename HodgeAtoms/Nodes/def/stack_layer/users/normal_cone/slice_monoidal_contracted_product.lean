module

public meta import HodgeAtoms.Blueprint.Attr

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.PreTorsor
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.abelian_quotient_stack_public.QuotientIso.api

/-!
# The contracted product makes `[B/A](U)` symmetric monoidal

For a site `(C, J)`, a morphism `d : A ⟶ B` of sheaves of abelian groups and an object `U`, the
groupoid `[B/A](U)` of objects `(P, f)` (an `A_U`-torsor `P` with an equivariant map `f : P → B_U`)
is symmetric monoidal: the tensor product of `(P, f)` and `(Q, g)` is the contracted product
`P ∧^A Q` (the sheafification of the presheaf quotient of `P × Q` by `(a • p, q) ∼ (p, a • q)`),
with the map `[p, q] ↦ f p + g q` to `B`; the unit is the trivial object `τ₀`.

The contracted product is built here as the sheafification of a TauCeti `Sheaf.PreTorsor`
(`Sheaf.PreTorsor.sheafify`); the morphisms out of it come from `Sheaf.PreTorsor.sheafifyLift`.

This restates, on TauCeti's torsors, the project's old `slice_monoidal_contracted_product` (whose
torsors were the project's own `SheafTorsor`, with sheaves in universe `max u v`, and whose tensor
was a coequalizer of sheaves).
-/

@[expose] public section

noncomputable section

universe w v u

open CategoryTheory Opposite MonoidalCategory

namespace HodgeAtoms.Stack

namespace ContractedProduct

variable {C : Type u} [Category.{v} C] {K : GrothendieckTopology C}
  {A : Sheaf K AddCommGrpCat.{w}}


variable (P Q : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A))











variable [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]



variable {P Q}
















section Lift3

variable {R : Sheaf.Torsor ((abelianSheafToGrpSheaf K).obj A)}




end Lift3

variable {B : Sheaf K AddCommGrpCat.{w}} {d : A ⟶ B}



variable (x y : QuotientObject K A B d)







variable {x y}

















omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
theorem comp_eval {x y z : QuotientObject K A B d} (f : x ⟶ y) (g : y ⟶ z) (X : Cᵒᵖ)
    (p : x.torsor.sheaf.obj.obj X) :
    (f ≫ g).toIso.hom.hom.hom.app X p =
      g.toIso.hom.hom.hom.app X (f.toIso.hom.hom.hom.app X p) := by
  rw [QuotientObject.quotientIso_comp_hom]
  rfl

omit [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)] in
theorem id_eval (x : QuotientObject K A B d) (X : Cᵒᵖ) (p : x.torsor.sheaf.obj.obj X) :
    (𝟙 x : x ⟶ x).toIso.hom.hom.hom.app X p = p := rfl





end ContractedProduct


end HodgeAtoms.Stack
