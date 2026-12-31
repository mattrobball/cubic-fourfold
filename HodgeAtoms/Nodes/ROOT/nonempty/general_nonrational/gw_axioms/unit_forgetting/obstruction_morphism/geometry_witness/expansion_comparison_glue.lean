module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.section_data_public.Family
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack_is_stack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.universal_curve.family_hom_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.expansion_pull_hom

public import Mathlib.CategoryTheory.Sites.SheafOfTypes

public section

open CategoryTheory Limits Opposite AlgebraicGeometry
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace HodgeAtoms.Stack

open MarkedCurveSections

universe u

/-- Local uniqueness over the fixed contraction makes the comparisons
compatible on overlaps and gives one global comparison. -/
theorem expansionComparison_glue {n : ℕ} {S : Scheme.{u}}
    {Z : Scheme.{u}ᵒᵖ ⥤ Type u} (sep : Presieve.IsSeparated Scheme.fppfTopology Z)
    {X Y : Family n S}
    (r : (familyOf X).space.left.obj ⟶ Z)
    (c : (familyOf Y).space.left.obj ⟶ Z)
    {R : Sieve S} (hR : R ∈ Scheme.fppfTopology S)
    (hloc : ∀ ⦃T : Scheme.{u}⦄ (g : T ⟶ S), R g →
      ∃! a : ((markedCurveStack n).map g.op.toLoc).toFunctor.obj X ⟶
          ((markedCurveStack n).map g.op.toLoc).toFunctor.obj Y,
        (familyHom a).left.hom ≫ pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c =
          pullback.fst (familyOf X).space.hom.hom (yoneda.map g) ≫ r) :
    ∃! a : X ⟶ Y, (familyHom a).left.hom ≫ c = r := by
  have := markedCurveStack_isStack.{u} n
  let a := fun ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (hg : R g) => (hloc g hg).exists.choose
  have ha := fun ⦃T : Scheme.{u}⦄ (g : T ⟶ S) (hg : R g) => (hloc g hg).exists.choose_spec
  obtain ⟨b, hb⟩ := Pseudofunctor.IsPrestack.exists_map_eq
    (F := markedCurveStack n) (M := X) (N := Y) hR a
    (fun _ g hg _ h k hk e => (hloc k hk).unique
      (expansionPullHom_over r c g g h k k e e (a g hg) (ha g hg)) (ha k hk))
  refine ⟨b, ?_, ?_⟩
  · let p : (familyOf X).space.left.obj ⟶ yoneda.obj S := (familyOf X).space.hom.hom
    have local_eq {T : Scheme.{u}} (g : T ⟶ S) (hg : R g) :
        pullback.fst p (yoneda.map g) ≫ (familyHom b).left.hom ≫ c =
        pullback.fst p (yoneda.map g) ≫ r := by
      have h := ha g hg
      change (familyHom (a g hg)).left.hom ≫
        pullback.fst (familyOf Y).space.hom.hom (yoneda.map g) ≫ c = _ at h
      erw [← hb g hg, ← Category.assoc, familyHom_restrict_fst n g b, Category.assoc] at h
      exact h
    apply NatTrans.ext
    funext T
    obtain ⟨T⟩ := T
    apply ConcreteCategory.hom_ext
    intro x
    let z : yoneda.obj T ⟶ (familyOf X).space.left.obj := yonedaEquiv.symm x
    let f := yoneda.preimage (z ≫ p)
    apply (sep _ (Scheme.fppfTopology.pullback_stable f hR)).ext
    intro V g hg
    let t := pullback.lift (yoneda.map g ≫ z) (𝟙 (yoneda.obj V))
      (show (yoneda.map g ≫ z) ≫ p = 𝟙 _ ≫ yoneda.map (g ≫ f) by
        rw [Category.assoc, Category.id_comp, yoneda.map_comp]; unfold f; rw [Functor.map_preimage])
    have hh := congrArg (fun m => t ≫ m) (local_eq (g ≫ f) hg)
    dsimp only [t] at hh
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc] at hh
    rw [Category.assoc, Category.assoc] at hh
    have e := congrArg yonedaEquiv hh
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality,
      yonedaEquiv_comp, yonedaEquiv_comp] at e
    simpa only [z, Equiv.apply_symm_apply] using e
  · intro d hd
    apply Pseudofunctor.IsPrestack.hom_ext (F := markedCurveStack n) hR
    intro T g hg
    rw [hb g hg]
    refine (hloc g hg).unique ?_ (ha g hg)
    erw [← Category.assoc, familyHom_restrict_fst n g d, Category.assoc, hd]
    rfl

end HodgeAtoms.Stack
