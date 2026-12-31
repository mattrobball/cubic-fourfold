module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Initiality towards algebraic spaces transports along a fibrewise
equivalence of stacks: if `e : E ⟶ X` is an equivalence on every fibre and
`q : X ⟶ A` is initial among morphisms from `X` to algebraic spaces, then
`e ≫ q : E ⟶ A` is initial among morphisms from `E` to algebraic spaces. -/
@[blueprint "coarse_moduli_initiality_of_equiv"]
theorem coarseInitiality_of_equiv {E X : StackInGroupoids.{u}} {A : AlgSpace.{u}}
    (e : StackInGroupoids.Hom E X)
    (he : ∀ b : Scheme.{u}ᵒᵖ, ((e.app ⟨b⟩).toFunctor).IsEquivalence)
    (q : StackInGroupoids.Hom X (ofAlgSpace A))
    (hq : ∀ (B : AlgSpace.{u}) (f : StackInGroupoids.Hom X (ofAlgSpace B)),
      ∃! φ : A ⟶ B, Nonempty (Pseudofunctor.StrongTrans.Modification
        (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) f)) :
    ∀ (B : AlgSpace.{u}) (f : StackInGroupoids.Hom E (ofAlgSpace B)),
      ∃! φ : A ⟶ B, Nonempty (Pseudofunctor.StrongTrans.Modification
        ((e.vcomp q).vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)) f) := by
  have : ∀ a, (e.app a).toFunctor.IsEquivalence := fun a => he a.as
  let eqv := e.equivalenceOfIsEquivalence
  intro B f
  obtain ⟨φ₀, hφ₀, huniq⟩ := hq B (eqv.inv.vcomp f)
  refine ⟨φ₀, ?_, ?_⟩
  · obtain ⟨μ⟩ := hφ₀
    have s1 : Pseudofunctor.StrongTrans.Modification
        ((e.vcomp q).vcomp (HodgeAtoms.Stack.ofPresheafHom φ₀.hom))
        (e.vcomp (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₀.hom))) :=
      (Pseudofunctor.StrongTrans.associator e q
        (HodgeAtoms.Stack.ofPresheafHom φ₀.hom)).hom.as
    have s2 : Pseudofunctor.StrongTrans.Modification
        (e.vcomp (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ₀.hom)))
        (e.vcomp (eqv.inv.vcomp f)) :=
      (Pseudofunctor.StrongTrans.whiskerLeft e ⟨μ⟩).as
    have s3 : Pseudofunctor.StrongTrans.Modification
        (e.vcomp (eqv.inv.vcomp f)) ((e.vcomp eqv.inv).vcomp f) :=
      (Pseudofunctor.StrongTrans.associator e eqv.inv f).inv.as
    have s4 : Pseudofunctor.StrongTrans.Modification
        ((e.vcomp eqv.inv).vcomp f)
        (Pseudofunctor.StrongTrans.vcomp (𝟙 E.toSchPseudofunctor) f) :=
      (Pseudofunctor.StrongTrans.whiskerRight eqv.unit.symm.hom f).as
    have s5 : Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp (𝟙 E.toSchPseudofunctor) f) f :=
      (Pseudofunctor.StrongTrans.leftUnitor f).hom.as
    exact ⟨s1.vcomp (s2.vcomp (s3.vcomp (s4.vcomp s5)))⟩
  · intro φ hφ
    obtain ⟨α⟩ := hφ
    have t1 : Pseudofunctor.StrongTrans.Modification
        (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))
        (Pseudofunctor.StrongTrans.vcomp (𝟙 X.toSchPseudofunctor)
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))) :=
      (Pseudofunctor.StrongTrans.leftUnitor
        (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))).inv.as
    have t2 : Pseudofunctor.StrongTrans.Modification
        (Pseudofunctor.StrongTrans.vcomp (𝟙 X.toSchPseudofunctor)
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)))
        ((eqv.inv.vcomp e).vcomp
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))) :=
      (Pseudofunctor.StrongTrans.whiskerRight eqv.counit.symm.hom
        (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))).as
    have t3 : Pseudofunctor.StrongTrans.Modification
        ((eqv.inv.vcomp e).vcomp
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)))
        (eqv.inv.vcomp (e.vcomp
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom)))) :=
      (Pseudofunctor.StrongTrans.associator eqv.inv e
        (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))).hom.as
    have t4 : Pseudofunctor.StrongTrans.Modification
        (eqv.inv.vcomp (e.vcomp
          (q.vcomp (HodgeAtoms.Stack.ofPresheafHom φ.hom))))
        (eqv.inv.vcomp ((e.vcomp q).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom))) :=
      (Pseudofunctor.StrongTrans.whiskerLeft eqv.inv
        (Pseudofunctor.StrongTrans.associator e q
          (HodgeAtoms.Stack.ofPresheafHom φ.hom)).inv).as
    have t5 : Pseudofunctor.StrongTrans.Modification
        (eqv.inv.vcomp ((e.vcomp q).vcomp
          (HodgeAtoms.Stack.ofPresheafHom φ.hom)))
        (eqv.inv.vcomp f) :=
      (Pseudofunctor.StrongTrans.whiskerLeft eqv.inv ⟨α⟩).as
    exact huniq φ ⟨t1.vcomp (t2.vcomp (t3.vcomp (t4.vcomp t5)))⟩

end HodgeAtoms.Stack
