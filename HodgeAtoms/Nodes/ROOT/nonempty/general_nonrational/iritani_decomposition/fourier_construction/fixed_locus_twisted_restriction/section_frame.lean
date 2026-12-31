module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.local_iso
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.tensor_section.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FreeTrivialisationSections
public section
open CategoryTheory Opposite
namespace HodgeAtoms.Stack
universe u

/-- A section is a basis on the slice when it generates bijectively
on a covering presieve of each object of that slice. -/
theorem bigJFixed_section_frame {C : Type u} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} (L : SheafOfModules.{u} R) (U : C)
    (s : L.val.obj (op U))
    (h : ∀ (V : C) (f : V ⟶ U), ∃ S : Presieve V, Sieve.generate S ∈ J V ∧
      ∀ {W : C} (i : W ⟶ V), S i → Function.Bijective
        (fun r : R.obj.obj (op W) => r • L.val.map (i ≫ f).op s)) :
    ∀ (V : C) (f : V ⟶ U), Function.Bijective
      (fun r : R.obj.obj (op V) => r • L.val.map f.op s) := by
  let sec : (L.over U).val.sections :=
    PresheafOfModules.sectionsMk (fun Z => L.val.map Z.unop.hom.op s) (by
      intro A B g
      change L.val.map g.unop.left.op (L.val.map A.unop.hom.op s) = _
      rw [← L.val.map_comp_apply, ← op_comp, g.unop.w])
  let φ : SheafOfModules.unit (R.over U) ⟶ L.over U :=
    ⟨(L.over U).val.unitHomEquiv.symm sec⟩
  have hi : IsIso φ := by
    apply bigJFixed_local_iso
    intro V
    obtain ⟨S,hS,hb⟩ := h V.left V.hom
    refine ⟨fun {_} i => S i.left, ?_, ?_⟩
    · change Sieve.overEquiv V _ ∈ J V.left
      refine J.superset_covering ?_ hS
      rw [Sieve.generate_le_iff]
      intro W i hi
      let g : Over.mk (i ≫ V.hom) ⟶ V := Over.homMk i rfl
      let T : Presieve V := fun {_} k => S k.left
      exact ⟨_, g, 𝟙 W, Sieve.le_generate T _ g hi, (Category.id_comp i).symm⟩
    · intro W i hi
      have he := hb i.left hi
      rw [i.w] at he
      exact he
  intro V f
  exact Stacks.SheafOfModules.bijective_val_app_of_isIso φ (op (Over.mk f))
end HodgeAtoms.Stack
