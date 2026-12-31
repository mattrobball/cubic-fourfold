module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_class.section_difference

public section

open CategoryTheory Opposite

namespace HodgeAtoms.PseudoTorsor

universe w v u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}}

/-- Section differences compose, respect restriction, and transform by left and right
multiplication when either section is changed by the group action. -/
@[blueprint "pseudo_torsor_section_difference_laws"]
theorem sectionDifference_laws (P : PseudoTorsor G) :
    (∀ {U : Cᵒᵖ} (p q : P.sheaf.obj.obj U) (a : G.obj.obj U),
      P.sectionDifference p q = a ↔ a • q = p) ∧
    (∀ {U : Cᵒᵖ} (p q r : P.sheaf.obj.obj U),
      P.sectionDifference p q * P.sectionDifference q r = P.sectionDifference p r) ∧
    (∀ {U V : Cᵒᵖ} (k : U ⟶ V) (p q : P.sheaf.obj.obj U),
      G.obj.map k (P.sectionDifference p q) =
        P.sectionDifference (P.sheaf.obj.map k p) (P.sheaf.obj.map k q)) ∧
    (∀ {U : Cᵒᵖ} (p q : P.sheaf.obj.obj U) (a b : G.obj.obj U),
      P.sectionDifference (a • p) (b • q) = a * P.sectionDifference p q * b⁻¹) := by
  have act_diff {U : Cᵒᵖ} (p q : P.sheaf.obj.obj U) :
      P.sectionDifference p q • q = p := by
    let e := Equiv.ofBijective _ (P.bijective_action U)
    let x := e.symm (p, q)
    have h : (x.1 • x.2, x.2) = (p, q) := e.apply_symm_apply (p, q)
    have hq : x.2 = q := congrArg (fun y => y.2) h
    have hp : x.1 • x.2 = p := congrArg (fun y => y.1) h
    change x.1 • q = p
    simpa only [hq] using hp
  have eq_diff {U : Cᵒᵖ} (p q : P.sheaf.obj.obj U) (a : G.obj.obj U) :
      P.sectionDifference p q = a ↔ a • q = p := by
    refine ⟨fun h => h ▸ act_diff p q, fun h => ?_⟩
    have hp : (P.sectionDifference p q • q, q) = (a • q, q) :=
      Prod.ext ((act_diff p q).trans h.symm) rfl
    have hpair : (P.sectionDifference p q, q) = (a, q) :=
      (P.bijective_action U).injective hp
    exact congrArg (fun y => y.1) hpair
  refine ⟨eq_diff, ?_, ?_, ?_⟩
  · intro U p q r
    exact ((eq_diff p r _).2 (by rw [mul_smul, act_diff, act_diff])).symm
  · intro U V k p q
    exact ((eq_diff _ _ _).2 (by rw [← P.map_smul, act_diff])).symm
  · intro U p q a b
    exact (eq_diff _ _ _).2 (by rw [mul_smul, inv_smul_smul, mul_smul, act_diff])

end HodgeAtoms.PseudoTorsor
