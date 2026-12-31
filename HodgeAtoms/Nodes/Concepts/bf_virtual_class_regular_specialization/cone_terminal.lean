module
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.scheme_stack_arrows
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf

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

theorem regularSpecialization_coneTerminal {B : Scheme.{u}} (Q : StackOver B)
    (hQ : IsDeligneMumford Q.X) (hsep : dmFiniteTypeProperStacks.IsSeparatedStack Q)
    {C : StackInGroupoids.{u}} {q : StackInGroupoids.Hom C Q.X}
    {U T : Scheme.{u}} (i : U ⟶ T) [AlgebraicGeometry.IsClosedImmersion i]
    {j : StackInGroupoids.Hom (schemeStack U) Q.X}
    {c : StackInGroupoids.Hom (schemeStack i.normalCone) C}
    (hc : IsTwoCartesian c (schemeStackMap i.normalConeToBase) q j)
    (a : (map q).obj (schemePointObject c) ⟶ schemePointObject j)
    (ha : a.base = i.normalConeToBase) :
    Nonempty (IsTerminal (CostructuredArrow.mk a)) := by
  obtain ⟨b,hb,tb⟩ := hc.exists_terminal_arrow
  obtain ⟨g,hg,eg⟩ := exists_arrow_over_normalCone_base Q hQ hsep i
    ((map q).obj (schemePointObject c)).fiber (schemePointObject j).fiber (y := schemePointObject j)
    b hb (𝟙 U) a (ha.trans (Category.comp_id _).symm)
  let v : schemePointObject j ⟶ schemePointObject j := g
  have gi : IsIso v := by
    obtain ⟨u,e⟩ := exists_ι_map_of_base_eq_id v hg
    have := Q.X.isGroupoid U
    rw [← e]
    exact (ι Q.X.toSchPseudofunctor U).map_isIso u
  have ea : a = b ≫ v := eg
  rw [ea]
  apply (terminal_arrow_iff _).mpr
  intro d r
  obtain ⟨l,hl,hu⟩ := (terminal_arrow_iff b).mp tb d (r ≫ inv v)
  refine ⟨l,?_,?_⟩
  · change (map q).map l ≫ b ≫ v = r
    rw [← Category.assoc,hl,Category.assoc,IsIso.inv_hom_id,Category.comp_id]
  intro m hm
  apply hu
  change (map q).map m ≫ b ≫ v = r at hm
  rw [← hm,Category.assoc,Category.assoc,IsIso.hom_inv_id,Category.comp_id]
end HodgeAtoms.Stack
