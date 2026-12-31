module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.pseudo_torsor

@[expose] public noncomputable section

open CategoryTheory Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}}

/-- The unique group section taking `q` to `p` under the pseudo-torsor action. -/
@[blueprint "pseudo_torsor_section_difference"]
def sectionDifference (P : PseudoTorsor G) {U : Cᵒᵖ}
    (p q : P.sheaf.obj.obj U) : G.obj.obj U :=
  ((Equiv.ofBijective _ (P.bijective_action U)).symm (p, q)).1

end HodgeAtoms.PseudoTorsor
