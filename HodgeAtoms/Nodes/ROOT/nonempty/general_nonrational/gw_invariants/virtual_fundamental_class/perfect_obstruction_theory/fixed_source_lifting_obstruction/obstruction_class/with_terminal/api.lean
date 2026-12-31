module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.with_terminal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.global_lifts.cech_class_zero_iff_compatible_family

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- On a cover of the original site, the class computed after adjoining a terminal
object vanishes exactly when the original pseudo-torsor has a global section. -/
@[blueprint "pseudo_torsor_cover_sections_iff_cech_class_zero"]
theorem withTerminal_cechClass_eq_zero_iff
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)] [HasWeakSheafify J AddCommGrpCat.{w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{w}] {F : Sheaf J AddCommGrpCat.{w}}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    {ι : Type w} (U : ι → C) (hU : J.CoversTop U) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    (P.withTerminal F).sectionDifferenceCechClass (WithTerminal.incl.obj ∘ U) s = 0 ↔
      Nonempty P.sheaf.obj.sections := by
  refine (sectionDifferenceCechClass_eq_zero_iff_exists_compatible
    (P.withTerminal F) (WithTerminal.incl.obj ∘ U) s).trans ?_
  constructor
  · rintro ⟨t, ht⟩
    have horig : Presheaf.FamilyOfElementsOnObjects.IsCompatible (F := P.sheaf.obj)
        (Y := U) t := fun Z i j f g =>
      ht (WithTerminal.of Z) i j (WithTerminal.incl.map f) (WithTerminal.incl.map g)
    exact ⟨horig.section_ hU P.sheaf.property⟩
  · rintro ⟨t⟩
    refine ⟨fun i => t.val (op (U i)), ?_⟩
    intro Z i j f g
    cases Z with
    | of Z =>
      exact (t.property (WithTerminal.down f).op).trans
        (t.property (WithTerminal.down g).op).symm
    | star => exact PEmpty.elim f

end HodgeAtoms.PseudoTorsor
