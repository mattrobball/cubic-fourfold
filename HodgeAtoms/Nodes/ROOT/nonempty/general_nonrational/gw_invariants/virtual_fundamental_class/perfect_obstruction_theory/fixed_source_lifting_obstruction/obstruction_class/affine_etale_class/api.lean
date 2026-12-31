module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal.api

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

/-- An injective comparison in degree one detects the existence of a global section
of a pseudo-torsor trivialized on the given cover. -/
@[blueprint "pseudo_torsor_derived_cech_vanishing_of_injective_comparison"]
theorem derivedCechClass_eq_zero_iff_of_injective
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)] [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    {F : Sheaf J AddCommGrpCat.{max u v w}} {ι : Type (max u v w)}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (hU : J.CoversTop U) (s : ∀ i, P.sheaf.obj.obj (op (U i)))
    (hinj : Function.Injective (siteCechToSheafCohomology.{w', w} U hU F 1)) :
    derivedCechClass.{w', w} P U hU s = 0 ↔ Nonempty P.sheaf.obj.sections := by
  let cmp := siteCechToSheafCohomology.{w', w} U hU F 1
  change cmp _ = 0 ↔ _
  rw [← cmp.map_zero, hinj.eq_iff]
  exact P.withTerminal_cechClass_eq_zero_iff U hU s

end HodgeAtoms.PseudoTorsor
