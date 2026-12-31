module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class_independence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_class.api
import TauCeti.Algebra.Homology.AddCommGrpCat.Basic

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- A pseudo-torsor's difference class vanishes on a family precisely when one can
choose compatible sections on that family. -/
@[blueprint "pseudo_torsor_cech_class_zero_iff_compatible_family"]
theorem sectionDifferenceCechClass_eq_zero_iff_exists_compatible
    {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
    {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    P.sectionDifferenceCechClass U s = 0 ↔
      ∃ t : Presheaf.FamilyOfElementsOnObjects P.sheaf.obj U, t.IsCompatible := by
  let K := (cechComplexFunctor U).obj F.obj
  have boundary (r : ∀ i, P.sheaf.obj.obj (op (U i))) :
      P.sectionDifferenceCechClass U r = 0 ↔
        ∃ a : K.X 0, K.d 0 1 a = P.sectionDifferenceCechCochain U r := by
    let δ := P.sectionDifferenceCechCochain U r
    let v := (AddCommGrpCat.uliftZMultiplesAddEquiv (K.X 1)).symm δ
    have hv : v ≫ K.d 1 2 = 0 := by
      apply (AddCommGrpCat.uliftZMultiplesAddEquiv _).injective
      rw [AddCommGrpCat.uliftZMultiplesAddEquiv_comp, map_zero]
      simpa only [v, AddEquiv.apply_symm_apply] using
        (show K.d 1 2 δ = 0 from (P.sectionDifferenceCechCochain_laws U r).1)
    let l := K.liftCycles' v 2 rfl hv
    let z := AddCommGrpCat.uliftZMultiplesAddEquiv _ l
    have hi : (K.iCycles 1).hom z = δ := by
      change K.iCycles 1 (AddCommGrpCat.uliftZMultiplesAddEquiv _ l) = δ
      rw [← AddCommGrpCat.uliftZMultiplesAddEquiv_comp]
      exact (congrArg (AddCommGrpCat.uliftZMultiplesAddEquiv _)
        (K.liftCycles_i v 2 ((ComplexShape.up ℕ).next_eq' (i := 1) (j := 2) rfl) hv)).trans ((AddCommGrpCat.uliftZMultiplesAddEquiv _).apply_symm_apply δ)
    have hp : P.sectionDifferenceCechClass U r = (K.homologyπ 1).hom z :=
      (P.sectionDifferenceCechClass_apply U r).trans
        (AddCommGrpCat.uliftZMultiplesAddEquiv_comp l (K.homologyπ 1))
    rw [hp, K.addCommGrpCat_homologyπ_eq_zero_iff (m := 0) ((ComplexShape.up ℕ).prev_eq' (i := 1) (j := 0) rfl), hi]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (boundary s).1 h
    have ht := (P.sectionDifferenceCechCochain_laws U s).2.1 a
    rw [← ha, sub_self] at ht
    exact ⟨_, (P.sectionDifferenceCechCochain_eq_zero_iff_isCompatible U _).1 ht⟩
  · rintro ⟨t, ht⟩
    rw [HodgeAtoms.Stack.affineEtalePseudoTorsorCechClass_eq P U s t]
    apply (boundary t).2
    exact ⟨0, (map_zero _).trans
      ((P.sectionDifferenceCechCochain_eq_zero_iff_isCompatible U t).2 ht).symm⟩

end HodgeAtoms.PseudoTorsor
