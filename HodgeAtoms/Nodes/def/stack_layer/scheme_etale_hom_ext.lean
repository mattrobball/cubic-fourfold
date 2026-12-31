module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two morphisms between objects of the étale site of the stack represented by a scheme `T`
are equal as soon as their underlying algebraic-space maps are equal. -/
@[blueprint "scheme_etale_hom_ext"]
theorem schemeEtaleHom_ext (T : Scheme.{u})
    {A₁ A₂ : AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor}
    (a b : A₁ ⟶ A₂) (hab : EtaleSiteHom.φ a = EtaleSiteHom.φ b) : a = b := by
  have hSubY : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack T).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) :=
    fun _ M N => inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  exact EtaleSiteHom.ext_α hab (fun C x => by
    cases a; cases b
    dsimp at hab
    subst hab
    exact heq_of_eq ((hSubY C _ _).elim _ _))

end HodgeAtoms.Stack
