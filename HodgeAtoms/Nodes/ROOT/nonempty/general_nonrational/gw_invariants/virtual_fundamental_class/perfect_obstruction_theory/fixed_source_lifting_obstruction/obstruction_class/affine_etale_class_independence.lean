module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.affine_etale_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.derived_cech_class_refinement
import TauCeti.CategoryTheory.Sites.CoversTop
import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.Grp.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.End
public import Mathlib.CategoryTheory.Bicategory.Opposites
import Mathlib.CategoryTheory.Galois.Basic
import Mathlib.Order.CompletePartialOrder
public import Mathlib.Order.Int.ConditionallyCompleteOrder
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public section

open CategoryTheory Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.PseudoTorsor

universe w' w v u

/-- The image of the section-difference class in derived cohomology is independent of
the covering family and the chosen local sections. -/
@[blueprint "affine_etale_pseudo_torsor_class_independence"]
theorem derivedCechClass_eq
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    [HasFiniteProducts (WithTerminal C)] [HasSheafify J AddCommGrpCat.{max u v w}]
    [HasGlobalSectionsFunctor J AddCommGrpCat.{max u v w}]
    [EnoughInjectives (Sheaf J AddCommGrpCat.{max u v w})]
    [HasExt.{w'} (Sheaf J AddCommGrpCat.{max u v w})]
    {F : Sheaf J AddCommGrpCat.{max u v w}} {ι κ : Type (max u v w)}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (V : κ → C) (hU : J.CoversTop U) (hV : J.CoversTop V)
    (s : ∀ i, P.sheaf.obj.obj (op (U i))) (t : ∀ k, P.sheaf.obj.obj (op (V k))) :
    derivedCechClass.{w', w} P U hU s = derivedCechClass.{w', w} P V hV t := by
  let W := CategoryTheory.GrothendieckTopology.CoversTop.commonRefinement hU hV
  let Wfam : ULift.{max u v w, u} W.I → C := fun i => W.X i.down
  have hWfam : J.CoversTop Wfam := by
    intro Z
    have heq : Sieve.ofObjects Wfam Z = Sieve.ofObjects W.X Z := by
      apply le_antisymm
      · intro Y f hf
        rw [Sieve.mem_ofObjects_iff] at hf ⊢
        obtain ⟨i, hi⟩ := hf
        exact ⟨i.down, hi⟩
      · intro Y f hf
        rw [Sieve.mem_ofObjects_iff] at hf ⊢
        obtain ⟨i, hi⟩ := hf
        exact ⟨ULift.up i, hi⟩
    rw [heq]
    exact W.coversTop Z
  let sW : ∀ i, P.sheaf.obj.obj (op (Wfam i)) := fun i =>
    P.sheaf.obj.map (W.left i.down).op (s (W.leftIndex i.down))
  let tW : ∀ i, P.sheaf.obj.obj (op (Wfam i)) := fun i =>
    P.sheaf.obj.map (W.right i.down).op (t (W.rightIndex i.down))
  have hleft := derivedCechClass_refine P U Wfam hU hWfam
    (fun i => W.leftIndex i.down) (fun i => W.left i.down) s
  have hright := derivedCechClass_refine P V Wfam hV hWfam
    (fun i => W.rightIndex i.down) (fun i => W.right i.down) t
  have hmiddle : derivedCechClass.{w', w} P Wfam hWfam sW =
      derivedCechClass.{w', w} P Wfam hWfam tW := by
    change siteCechToSheafCohomology.{w', w} Wfam hWfam F 1
        ((PseudoTorsor.withTerminal F P).sectionDifferenceCechClass
          (WithTerminal.incl.obj ∘ Wfam) sW) =
      siteCechToSheafCohomology.{w', w} Wfam hWfam F 1
        ((PseudoTorsor.withTerminal F P).sectionDifferenceCechClass
          (WithTerminal.incl.obj ∘ Wfam) tW)
    apply congrArg (siteCechToSheafCohomology.{w', w} Wfam hWfam F 1)
    exact HodgeAtoms.Stack.affineEtalePseudoTorsorCechClass_eq
      (PseudoTorsor.withTerminal F P) (WithTerminal.incl.obj ∘ Wfam) sW tW
  calc
    derivedCechClass.{w', w} P U hU s =
        derivedCechClass.{w', w} P Wfam hWfam sW := hleft
    _ = derivedCechClass.{w', w} P Wfam hWfam tW := hmiddle
    _ = derivedCechClass.{w', w} P V hV t := hright.symm

end HodgeAtoms.PseudoTorsor
