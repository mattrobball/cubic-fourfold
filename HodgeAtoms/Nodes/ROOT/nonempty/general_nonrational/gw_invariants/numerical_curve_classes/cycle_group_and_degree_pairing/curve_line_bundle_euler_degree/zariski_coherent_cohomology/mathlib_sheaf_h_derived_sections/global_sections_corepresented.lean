module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Sites.Abelian
public meta import HodgeAtoms.Blueprint.Attr

@[expose] public section

universe v u

namespace HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented

open CategoryTheory
open CategoryTheory.Limits Opposite

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J AddCommGrpCat.{max u v}]
  {T : C}

/-- The additive functor of morphisms from the constant sheaf on `ULift ℤ` is
naturally isomorphic to evaluation at a terminal object.  The witness is the
constant-sheaf adjunction's Hom equivalence followed by evaluation at `1` in
`ULift ℤ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented"]
theorem globalSectionsCorepresented (hT : IsTerminal T) :
    ∃ e : preadditiveCoyoneda.obj
          (op ((constantSheaf J AddCommGrpCat.{max u v}).obj
            (AddCommGrpCat.of (ULift.{max u v} ℤ)))) ≅
        (sheafSections J AddCommGrpCat.{max u v}).obj (op T),
      ∀ (F : Sheaf J AddCommGrpCat.{max u v})
        (φ : (constantSheaf J AddCommGrpCat.{max u v}).obj
          (AddCommGrpCat.of (ULift.{max u v} ℤ)) ⟶ F),
        e.hom.app F φ =
          ConcreteCategory.hom
            ((constantSheafAdj J AddCommGrpCat.{max u v} hT).homEquiv
              (AddCommGrpCat.of (ULift.{max u v} ℤ)) F φ)
            (ULift.up 1) := by
  let X : AddCommGrpCat.{max u v} := AddCommGrpCat.of (ULift.{max u v} ℤ)
  let adj := constantSheafAdj J AddCommGrpCat.{max u v} hT
  refine ⟨NatIso.ofComponents
    (fun F =>
      ((adj.homAddEquiv X F).trans
        (AddCommGrpCat.uliftZMultiplesAddEquiv
          (((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).obj F))).toAddCommGrpIso)
    ?_, ?_⟩
  · intro F G f
    ext φ
    change
      AddCommGrpCat.uliftZMultiplesAddEquiv
          (((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).obj G)
          (adj.homEquiv X G (φ ≫ f)) =
        f.hom.app (op T)
          (AddCommGrpCat.uliftZMultiplesAddEquiv
            (((sheafSections J AddCommGrpCat.{max u v}).obj (op T)).obj F)
            (adj.homEquiv X F φ))
    rw [adj.homEquiv_naturality_right φ f]
    change
      (uliftZMultiplesHom _).symm
          (AddCommGrpCat.homAddEquiv
            (adj.homEquiv X F φ ≫ f.hom.app (op T))) =
        ConcreteCategory.hom (f.hom.app (op T))
          ((uliftZMultiplesHom _).symm
            (AddCommGrpCat.homAddEquiv (adj.homEquiv X F φ)))
    rw [uliftZMultiplesHom_symm_apply, uliftZMultiplesHom_symm_apply]
    change
      (adj.homEquiv X F φ ≫ f.hom.app (op T)) (AddEquiv.ulift.symm 1) =
        f.hom.app (op T) ((adj.homEquiv X F φ) (AddEquiv.ulift.symm 1))
    rfl
  · intro F φ
    change
      (uliftZMultiplesHom _).symm
          (AddCommGrpCat.homAddEquiv (adj.homEquiv X F φ)) = _
    rw [uliftZMultiplesHom_symm_apply]
    rfl

end HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.curve_line_bundle_euler_degree.zariski_coherent_cohomology.mathlib_sheaf_h_derived_sections.global_sections_corepresented
