module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public noncomputable section

open TopologicalSpace CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
/-- There is a morphism from any stack to the stack of `Spec ℤ`, and the two
ways from a scheme stack to it (directly, and through any morphism to the
stack) are 2-isomorphic. -/
@[blueprint "smooth_chart_absolute_derivation_terminal"]
theorem smoothChartAbsoluteDerivationTerminal
    {S : StackInGroupoids.{u}} {P : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack P) S) :
    ∃ h : S.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor,
      Nonempty ((𝟙 (schemeStack P).toSchPseudofunctor) ≫
        schemeStackMap (specULiftZIsTerminal.from P) ≅ p ≫ h) := by
  have hsub : ∀ {V : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {a b : (schemeStack (Spec (.of (ULift.{u} ℤ)))).toSchPseudofunctor.obj V}
      (φ ψ : a ⟶ b), φ = ψ := by
    intro V a b φ ψ
    exact Discrete.hom_eq (X := a.down) (Y := b.down)
  refine ⟨?_ , ⟨?_⟩⟩
  · refine
      { app := fun V => Functor.toCatHom
          { obj := fun _ => ⟨⟨specULiftZIsTerminal.from V.as.unop⟩⟩
            map := fun _ => 𝟙 _
            map_id := fun _ => hsub _ _
            map_comp := fun _ _ => hsub _ _ }
        naturality := fun f => Cat.Hom.isoMk (NatIso.ofComponents
          (fun _ => ULift.upFunctor.mapIso
            (Discrete.eqToIso' (specULiftZIsTerminal.hom_ext _ _)))
          (fun _ => hsub _ _))
        naturality_naturality := fun _ => by
          apply Cat.Hom₂.ext; ext w; exact hsub _ _
        naturality_id := fun _ => by
          apply Cat.Hom₂.ext; ext w; exact hsub _ _
        naturality_comp := fun _ _ => by
          apply Cat.Hom₂.ext; ext w; exact hsub _ _ }
  · refine Pseudofunctor.StrongTrans.isoMk
      (fun V => Cat.Hom.isoMk (NatIso.ofComponents
        (fun _ => ULift.upFunctor.mapIso
          (Discrete.eqToIso' (specULiftZIsTerminal.hom_ext _ _)))
        (fun _ => hsub _ _)))
      (fun {V V'} f => by
        apply Cat.Hom₂.ext; ext x; exact hsub _ _)

end HodgeAtoms.Stack
