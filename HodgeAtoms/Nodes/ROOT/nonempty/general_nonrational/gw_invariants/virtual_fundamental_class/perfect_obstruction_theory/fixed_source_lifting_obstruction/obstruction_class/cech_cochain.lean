module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.Basic
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Cech.Basic

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
  {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}

/-- The degree-one Čech cochain of local sections of an additive pseudo-torsor, with
component on each ordered pair given by the first restriction minus the second. -/
@[blueprint "pseudo_torsor_cech_cochain"]
def sectionDifferenceCechCochain (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    ((cechComplexFunctor U).obj F.obj).X 1 :=
  AddCommGrpCat.uliftZMultiplesAddEquiv _
    (Pi.lift fun t : Fin 2 → ι =>
      (AddCommGrpCat.uliftZMultiplesAddEquiv _).symm <|
        (abelianSheafToGrpSheafObjEquiv F _).symm
          (P.sectionDifference
            (P.sheaf.obj.map (Pi.π (U ∘ t) 0).op (s (t 0)))
            (P.sheaf.obj.map (Pi.π (U ∘ t) 1).op (s (t 1)))) |>.toAdd)

end HodgeAtoms.PseudoTorsor
