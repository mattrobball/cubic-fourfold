module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.conormal_cycle

public section

open CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C : Type w} [SmallCategory C] {τ : GrothendieckTopology C}
  [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify τ AddCommGrpCat.{w}] [τ.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf τ CommRingCat.{w}} (φ : A ⟶ B)

open Simplicial Stacks.CategoryTheory.Sheaf

open Stacks.Sites.Conormal

set_option backward.isDefEq.respectTransparency false in
/-- On kernel sections the canonical comparison sends the project cycle to
the image of the conormal generator by the standard map from the single. -/
theorem traceKernel_naive_conormal [Presheaf.IsLocallySurjective τ φ.hom] :
    let c := (cotangentComplexComparison_with_faces φ).choose_spec.choose_spec.choose;
      ∀ (V : C) (a : kernelIdeal φ.hom (op V)),
        ((c.hom ≫ canonicalNaiveComparison.{w,w,w} τ φ).f (-1)).val.app (op V)
          (cotangentConormalCycleValue φ V a.val) =
        ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) (-1)
          (Stacks.Sites.Conormal.conormalSheaf.{w,w,w,w} τ A B φ)).inv ≫
          (Stacks.SheafOfModules.conormalToNaiveCotangentComplex τ A B φ).f (-1)).val.app (op V)
            (conormalClass.{w,w,w,w} τ A A B (𝟙 A) φ (op V) a) := by
  intro c V a
  have hc := cotangentComplexComparison_conormalCycle φ
  have ha : (φ.hom.app (op V)).hom a.val = 0 := RingHom.mem_ker.mp a.property
  rw [HomologicalComplex.comp_f, hc V a.val ha,
    Stacks.SheafOfModules.conormalToNaiveCotangentComplex_f_negOne, Iso.inv_hom_id_assoc]
  unfold naiveConormalClass
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ModuleCat.comp_apply]
  erw [Stacks.SheafOfModules.conormalToNaiveCotangentConormal_conormalClass]
  apply congrArg
  apply congrArg
  exact Subtype.ext (coefficientRelation_coe τ φ (op V) a.val ha)

end HodgeAtoms.Stack
