module
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.cone_terminal

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_embedding
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.cone_arrow_descent
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.terminal_pullback
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.terminal_arrow

public section
open CategoryTheory Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open Pseudofunctor.CoGrothendieck
universe u

theorem regularSpecialization_coneProjection {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C D Z : StackInGroupoids.{u}}
    {q : StackInGroupoids.Hom C Q.X} {w : StackInGroupoids.Hom Q.X Z}
    {e : StackInGroupoids.Hom C D} {p : StackInGroupoids.Hom D Z}
    (M : map q ⋙ map w ≅ map e ⋙ map p) (hM : ∀ x, (M.hom.app x).base = 𝟙 _)
    {U T V : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) Q.X}
    {c : StackInGroupoids.Hom (schemeStack i.normalCone) C}
    (hc : IsTwoCartesian c (schemeStackMap i.normalConeToBase) q j)
    {v : StackInGroupoids.Hom (schemeStack V) D} {t : StackInGroupoids.Hom (schemeStack T) Z}
    (a : (map w).obj (schemePointObject j) ⟶ schemePointObject t)
    (ha : a.base = i) (ta : Nonempty (IsTerminal (CostructuredArrow.mk a)))
    (s : (map e).obj (schemePointObject c) ⟶ schemePointObject v)
    (r : (map p).obj (schemePointObject v) ⟶ schemePointObject t)
    (h : (show i.normalCone ⟶ T from s.base ≫ r.base) = i.normalConeToBase ≫ i) :
    ∃ b : (map q).obj (schemePointObject c) ⟶ schemePointObject j,
      b.base = i.normalConeToBase ∧ Nonempty (IsTerminal (CostructuredArrow.mk b)) ∧
      (map w).map b ≫ a = M.hom.app (schemePointObject c) ≫ (map p).map s ≫ r := by
  obtain ⟨b,hb,-⟩ := (terminal_arrow_iff a).mp ta ((map q).obj (schemePointObject c))
    (M.hom.app (schemePointObject c) ≫ (map p).map s ≫ r)
  have be : b.base = i.normalConeToBase := by
    apply (cancel_mono i).mp
    have H : b.base ≫ a.base = (M.hom.app (schemePointObject c)).base ≫ s.base ≫ r.base :=
      congrArg (fun f => f.base) hb
    rw [ha,hM] at H
    exact H.trans ((Category.id_comp (show i.normalCone ⟶ T from s.base ≫ r.base)).trans h)
  exact ⟨b,be,regularSpecialization_coneTerminal Q hQ hsep i hc b be,hb⟩
end HodgeAtoms.Stack
