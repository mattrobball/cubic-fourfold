module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.cech_cochain
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference_laws
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

public section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

/-- The difference cochain is zero precisely when the sections agree on all overlaps. -/
@[blueprint "pseudo_torsor_cech_cochain_zero_iff_compatible"]
theorem sectionDifferenceCechCochain_eq_zero_iff_isCompatible
    {C : Type u} [Category.{v} C] [HasFiniteProducts C] {J : GrothendieckTopology C}
    {F : Sheaf J AddCommGrpCat.{w}} {ι : Type w}
    (P : PseudoTorsor ((abelianSheafToGrpSheaf J).obj F))
    (U : ι → C) (s : ∀ i, P.sheaf.obj.obj (op (U i))) :
    P.sectionDifferenceCechCochain U s = 0 ↔
      Presheaf.FamilyOfElementsOnObjects.IsCompatible (F := P.sheaf.obj) (Y := U) s := by
  let x (t : Fin 2 → ι) (k : Fin 2) :=
    P.sheaf.obj.map (Pi.π (U ∘ t) k).op (s (t k))
  have diff_zero {W : Cᵒᵖ} (a b : P.sheaf.obj.obj W) :
      ((abelianSheafToGrpSheafObjEquiv F W).symm (P.sectionDifference a b)).toAdd = 0 ↔
        a = b := by
    change (abelianSheafToGrpSheafObjEquiv F W).symm (P.sectionDifference a b) = 1 ↔ _
    rw [← (abelianSheafToGrpSheafObjEquiv F W).symm.map_one,
      (abelianSheafToGrpSheafObjEquiv F W).symm.injective.eq_iff,
      P.sectionDifference_laws.1 a b 1, one_smul, eq_comm]
  have onProducts : P.sectionDifferenceCechCochain U s = 0 ↔
      ∀ t : Fin 2 → ι, x t 0 = x t 1 := by
    let B (t : Fin 2 → ι) := F.obj.obj (op (∏ᶜ U ∘ t))
    let δ (t : Fin 2 → ι) : B t :=
      ((abelianSheafToGrpSheafObjEquiv F _).symm (P.sectionDifference (x t 0) (x t 1))).toAdd
    let components (t : Fin 2 → ι) := (B t).uliftZMultiplesAddEquiv.symm (δ t)
    let E := (∏ᶜ B).uliftZMultiplesAddEquiv
    have symm_zero (B : AddCommGrpCat.{w}) (d : B) :
        B.uliftZMultiplesAddEquiv.symm d = 0 ↔ d = 0 := by
      rw [← B.uliftZMultiplesAddEquiv.symm.map_zero, B.uliftZMultiplesAddEquiv.symm.injective.eq_iff]
    change E (Pi.lift components) = 0 ↔ _
    constructor
    · intro h t
      apply (diff_zero _ _).1
      have h' : Pi.lift components = 0 := E.injective (h.trans E.map_zero.symm)
      have ht := congrArg (fun f => f ≫ Pi.π B t) h'
      rw [Pi.lift_comp_π, zero_comp] at ht
      exact (symm_zero _ _).mp ht
    · intro h
      refine (congrArg E (show Pi.lift components = 0 from ?_)).trans E.map_zero
      apply Pi.hom_ext
      intro t
      rw [Pi.lift_comp_π, zero_comp]
      apply (symm_zero _ _).mpr
      exact (diff_zero _ _).2 (h t)
  rw [onProducts]
  constructor
  · intro h Z i j f g
    let t : Fin 2 → ι := fun a => match a.val with
      | 0 => i
      | _ + 1 => j
    let legs : ∀ k, Z ⟶ U (t k) := Fin.cons f (Fin.cons g (fun k => k.elim0))
    let k := Pi.lift (f := U ∘ t) legs
    have leg (a : Fin 2) : k ≫ Pi.π (U ∘ t) a = legs a :=
      Pi.lift_comp_π (f := U ∘ t) legs a
    have eq := congrArg (P.sheaf.obj.map k.op) (h t)
    dsimp only [x] at eq
    have left : legs 0 = f := Fin.cons_zero (α := fun a => Z ⟶ U (t a)) f _
    have right : legs 1 = g :=
      (Fin.cons_one (α := fun a => Z ⟶ U (t a)) f _).trans
        (Fin.cons_zero (α := fun a : Fin 1 => Z ⟶ U (t a.succ)) g _)
    simp only [← Functor.map_comp_apply, ← op_comp, leg, left, right] at eq
    exact eq
  · intro h t
    exact h _ _ _ (Pi.π (U ∘ t) 0) (Pi.π (U ∘ t) 1)

end HodgeAtoms.PseudoTorsor
