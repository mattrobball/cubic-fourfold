module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import Mathlib.Logic.Equiv.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

/-!
# The indexed relative 2-fibre product of finitely many schemes over a stack

For a pseudofunctor `S` on all schemes, finitely many schemes `P i` (`i : I`, `I` enumerated by
`e : Fin (n + 1) ≃ I`) with maps `f i : h_{P i} ⟶ S`, the iterated 2-fibre product
`h_{P_{e 0}} ×_S ⋯ ×_S h_{P_{e n}}`, built in the order of `e` with `TauCeti.Stack.twoFiberProduct`, together
with its map to `S` and, for every index, its projection with an invertible modification over `S`.
The singleton projection is the identity; each step adjoins the next factor with
`TauCeti.Stack.twoFiberProduct`, composes the earlier projections with `TauCeti.Stack.twoFiberProduct.fst`, and uses
`twoFibreProductComm` reversed for the new factor.
-/

@[expose] public noncomputable section

open CategoryTheory Bicategory Pseudofunctor TauCeti.AlgebraicGeometry AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- The nonempty finite relative 2-fibre product of the schemes `P i` over `S`, in the order
fixed by `e`, with its map to `S` and every projection `π_i` with an invertible modification
`π_i ≫ f i ≅ p` over `S`. -/
@[blueprint "def.stack_layer.users.normal_cone.indexed_relative_two_fibre_product_data"]
def indexedRelativeTwoFibreProductData {I : Type*} (n : ℕ) (e : Fin (n + 1) ≃ I)
    (S : SchPseudofunctor.{u}) (P : I → Scheme.{u})
    (f : ∀ i, (schemeStack (P i)).toSchPseudofunctor ⟶ S) :
    Σ Z : SchPseudofunctor.{u}, Σ p : Z ⟶ S,
      ∀ i, Σ π : Z ⟶ (schemeStack (P i)).toSchPseudofunctor, π ≫ f i ≅ p :=
  let result := Nat.rec
    (motive := fun m => ∀ (Q : Fin (m + 1) → Scheme.{u})
      (q : ∀ j, (schemeStack (Q j)).toSchPseudofunctor ⟶ S),
      Σ Z : SchPseudofunctor.{u}, Σ p : Z ⟶ S,
        ∀ j, Σ π : Z ⟶ (schemeStack (Q j)).toSchPseudofunctor, π ≫ q j ≅ p)
    (fun Q q => ⟨(schemeStack (Q 0)).toSchPseudofunctor, q 0,
      fun j => Fin.cases ⟨𝟙 _, λ_ (q 0)⟩ (fun k => Fin.elim0 k) j⟩)
    (fun m previous Q q =>
      let prior := previous (fun j => Q j.castSucc) (fun j => q j.castSucc)
      let next := q (Fin.last (m + 1))
      let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} prior.2.1 next
      ⟨TauCeti.Stack.twoFiberProduct.{u + 1, u} prior.2.1 next, first ≫ prior.2.1,
        Fin.lastCases
          ⟨TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} prior.2.1 next,
            (twoFibreProductComm.{u, u + 1} prior.2.1 next).symm⟩
          (fun j => ⟨first ≫ (prior.2.2 j).1,
            (α_ first (prior.2.2 j).1 (q j.castSucc)) ≪≫
              whiskerLeftIso first (prior.2.2 j).2⟩)⟩)
    n (fun j => P (e j)) (fun j => f (e j))
  ⟨result.1, result.2.1,
    Equiv.piCongrLeft
      (fun i => Σ π : result.1 ⟶ (schemeStack (P i)).toSchPseudofunctor, π ≫ f i ≅ result.2.1)
      e result.2.2⟩

end HodgeAtoms.Stack
