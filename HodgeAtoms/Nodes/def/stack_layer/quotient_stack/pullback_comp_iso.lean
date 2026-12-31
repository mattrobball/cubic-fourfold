module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_comp_iso_app
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.pullback_functor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj Bicategory

universe u

namespace HodgeAtoms.Stack.QuotientStack

open HodgeAtoms.Stack

variable {S : Scheme.{u}}

/-- The composition isomorphism `(a ≫ b)^* ≅ b^* ⋙ a^*` on `[P/G]`, given on carriers by
`pullbackLeftPullbackSndIso`. -/
@[blueprint "def.stack_layer.quotient_stack.pullback_comp_iso"]
def pullbackCompIso {G P U W V : Over S} [GrpObj G] [ModObj G P] (a : V ⟶ W) (b : W ⟶ U) :
    pullbackFunctor (G := G) (P := P) (a ≫ b) ≅
      pullbackFunctor (G := G) (P := P) b ⋙ pullbackFunctor (G := G) (P := P) a :=
  NatIso.ofComponents (fun x => pullbackCompIsoApp a b x)
    (fun {x y} f => QuotientStackHom.ext (by
      have h : (pullback.map x.π (a ≫ b) y.π (a ≫ b) f.u (𝟙 _) (𝟙 _)
          (by simpa using f.overT.symm) (by simp)) ≫ (pullbackLeftPullbackSndIso y.π b a).inv =
          (pullbackLeftPullbackSndIso x.π b a).inv ≫
            (pullback.map (pullbackObj b x).π a (pullbackObj b y).π a (pullbackHom b f).u (𝟙 _)
              (𝟙 _) (by simpa using (pullbackHom b f).overT.symm) (by simp)) := by
        simpa [pullbackObj, pullbackHom] using
          pullbackLeftPullbackSndIso_inv_naturality x.π y.π b a f.u f.overT
      exact h))

end HodgeAtoms.Stack.QuotientStack
