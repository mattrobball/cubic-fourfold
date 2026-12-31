module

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

set_option backward.isDefEq.respectTransparency false in
theorem regularSpecialization_coneCorrection {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C W : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom C W) (t : StackInGroupoids.Hom W Q.X)
    (μ : map q ⋙ map t ⟶ map q ⋙ map t) (hμ : ∀ x, (μ.app x).base = 𝟙 _)
    {U T : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    (j : StackInGroupoids.Hom (schemeStack U) W)
    (c : StackInGroupoids.Hom (schemeStack i.normalCone) C)
    (a : (map q).obj (schemePointObject c) ⟶ schemePointObject j)
    (ha : a.base = i.normalConeToBase) (ta : Nonempty (IsTerminal (CostructuredArrow.mk a))) :
    ∃ g : (map t).obj (schemePointObject j) ⟶ (map t).obj (schemePointObject j),
      g.base = 𝟙 _ ∧
      ∀ (x : C.toSchPseudofunctor.CoGrothendieck) (r : (map q).obj x ⟶ schemePointObject j),
        μ.app x ≫ (map t).map r = (map t).map r ≫ g := by
  let y := (map t).obj (schemePointObject j)
  let l := (map t).map a
  have hl : l.base = i.normalConeToBase := ha
  have hh : (μ.app (schemePointObject c) ≫ l).base = i.normalConeToBase ≫ 𝟙 U := by
    change (μ.app (schemePointObject c)).base ≫ l.base = _
    rw [hμ,hl,Category.id_comp,Category.comp_id]
  obtain ⟨g,hg,eg⟩ := exists_arrow_over_normalCone_base Q hQ hsep i
    ((map t).obj ((map q).obj (schemePointObject c))).fiber y.fiber (y := y)
    l hl (𝟙 U) (μ.app (schemePointObject c) ≫ l) hh
  refine ⟨g,hg,?_⟩
  intro x r
  obtain ⟨k,hk,-⟩ := (terminal_arrow_iff a).mp ta x r
  have nat : (map t).map ((map q).map k) ≫ μ.app (schemePointObject c) =
      μ.app x ≫ (map t).map ((map q).map k) := μ.naturality k
  rw [← hk,Functor.map_comp,← Category.assoc,← nat,Category.assoc]
  exact (congrArg ((map t).map ((map q).map k) ≫ ·) eg).trans (Category.assoc _ _ _).symm
end HodgeAtoms.Stack
