module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.module_presentation

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.normal_sheaf_action_model_comparison.normal_small_action

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.forwardLiftSource
import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.total_stack_comparison_equivalence
public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack.CotangentLocal

set_option quotPrecheck false in
local notation "R(" B ")" =>
  (commRingSheafUniverseLift.{1, 0, 0, 1} (Scheme.bigStructureSheaf B)).obj
set_option quotPrecheck false in
local notation "CG(" a ")" => Pseudofunctor.CoGrothendieck.map a
set_option quotPrecheck false in
local notation "pr(" P ")" => Pseudofunctor.CoGrothendieck.forget P

variable {Base : Scheme.{0}} {X N : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom N X) (b : StackInGroupoids.Hom X (schemeStack Base))
    {F : Pseudofunctor (LocallyDiscrete (Over Base)ᵒᵖ) Cat.{1, 2}}
    {P : Pseudofunctor (LocallyDiscrete F.CoGrothendieckᵒᵖ) Cat.{1, 2}}
    {J : GrothendieckTopology F.CoGrothendieck}
    {hR : Presheaf.IsSheaf J ((pr(F)).op ⋙ R(Base))}
    (L : StructureSheafLinearPicardStack J ⟨_, hR⟩ P)
    (E : X.toSchPseudofunctor.CoGrothendieck ⥤ F.CoGrothendieck)
    (m : N.toSchPseudofunctor.CoGrothendieck ≌ (totalStack P).CoGrothendieck)
    (h : m.functor ⋙ CG(totalStackProj P) = CG(π) ⋙ E)

open Pseudofunctor.CoGrothendieck (map)


variable {Y W : StackInGroupoids.{0}}
    {ρ : W.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {pY : Y.toSchPseudofunctor ⟶ (schemeStack Base).toSchPseudofunctor}

set_option backward.isDefEq.respectTransparency false in
theorem chartActionOfProjectedSections
    (A : PointedContractingA1Action X N π b)
    (B : PointedContractingA1Action Y W ρ pY)
    (u : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
    (q : W.toSchPseudofunctor ⟶ N.toSchPseudofunctor)
    (o : q ≫ π ≅ ρ ≫ u)
    [E.Faithful] (hA : NormalProjectedSections π b L E m h A)
    (hB :
      let n := m.functor ⋙ totalStackComparison P
      ∀ (hn : n ⋙ pr(P) = map π ⋙ E)
        (s : ∀ z : N.toSchPseudofunctor.CoGrothendieck, Γ(z.base, ⊤) →
          R(Base).obj (op (n.obj z).base.base)),
        (∀ z r, HEq (s z r).down r) →
        ChartForwardScalarSource B L E u (map (scalarZeroSection L) ⋙ totalStackComparison P)
          (map q ⋙ n) (chartForwardBaseIso q n E u o hn) (fun w => s ((map q).obj w))) :
    ∃ M : ActionMorphismOver A u B, M.q = q ∧ HEq M.over o := by
  let n := m.functor ⋙ totalStackComparison P
  have := totalStackComparison_isEquivalence P
  have : n.IsEquivalence := by unfold n; infer_instance
  obtain ⟨s,c,z,zero,v,hzero,hC,hM,hn,hc,hz⟩ := hA.witnesses
  let R' := map (scalarZeroSection L) ⋙ totalStackComparison P
  let ζ : map A.zeroSection ⋙ n ≅ E ⋙ R' :=
    Functor.isoWhiskerRight zero (totalStackComparison P)
  refine chartForwardLiftFromSource A B q L n E u o hn R' s c z hc hz ζ ?_ (fun _ => rfl) hC hM (hB hn s v)
  intro x
  have he : (eqToIso h.symm).hom.app x = (eqToIso hn).inv.app x := by
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_app]
  have hx := hzero x
  rw [he, Functor.map_comp] at hx
  exact hx

end HodgeAtoms.Stack.CotangentLocal
