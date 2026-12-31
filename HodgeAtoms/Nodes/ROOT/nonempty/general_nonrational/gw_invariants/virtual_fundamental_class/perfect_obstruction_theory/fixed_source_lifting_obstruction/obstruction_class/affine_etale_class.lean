module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.site_cech_to_sheaf_cohomology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
import HodgeAtoms.Blueprint.Attr

@[expose] public noncomputable section

open CategoryTheory Limits Opposite HodgeAtoms

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasFiniteProducts (WithTerminal C)] [HasSheafify J AddCommGrpCat.{max u v w}]
  [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
  [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
  {F : Sheaf J AddCommGrpCat.{max u v w}} {ι : Type (max u v w)}

/-- When `WithTerminal C` has finite products, compute the degree-one Čech class of the
local section differences on the enlarged category and map it into `Sheaf.H F 1` by the
canonical comparison. -/
@[blueprint "affine_etale_pseudo_torsor_class"]
def derivedCechClass (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (hU : J.CoversTop U) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    Sheaf.H F 1 :=
  siteCechToSheafCohomology.{w', w} U hU F 1
    ((P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U) s)

end HodgeAtoms.PseudoTorsor
