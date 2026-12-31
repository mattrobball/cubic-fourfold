module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.prestack
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.glue_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.iso_of_pullbacks
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families_public.markedCurveFamilies

/-!
# The genus-zero marked prestable curve families form an fppf stack
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite

namespace HodgeAtoms

namespace Stack

universe u

/-- The pseudofunctor of genus-zero `n`-marked prestable curve families (with algebraic-space
total spaces) on all schemes is a stack for the fppf topology: isomorphisms of families glue,
and fppf descent data of families are effective. -/
@[blueprint "def.stack_layer.marked_curve_families.is_stack"]
theorem markedCurveFamilies_isStack (n : ℕ) :
    (markedCurveFamilies.{u} n).IsStack Scheme.fppfTopology := by
  refine { toIsPrestack := markedCurveFamilies_isPrestack n, essSurj_of_sieve := ?_ }
  intro T R hR
  refine ⟨?_⟩
  intro D
  let f (i : R.arrows.category) : i.obj.left ⟶ T := i.obj.hom
  have hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology T := by
    simpa only [f, Sieve.ofArrows_category] using hR
  let P : (markedCurveFamiliesAnyGenus.{u} n).ObjectProperty :=
    ⟨fun _ X => X.of.GenusZero⟩
  have : P.IsClosedUnderMapObj := ⟨fun hM _ => MarkedCurveFamily.GenusZero.pullback _ hM⟩
  let D' : (markedCurveFamiliesAnyGenus.{u} n).DescentData f :=
    (Pseudofunctor.StrongTrans.mapDescentData P.ι f).obj D
  obtain ⟨X, π, s, a, hX, hs, ha, ha_marking, hcompat⟩ :=
    markedCurveFamilies_glueSheaf n f hf D'
  obtain ⟨G, hG, e, he_base, he_marking⟩ :=
    markedCurveFamily_fppfRecognition f hf X hX π s hs
      (fun i ↦ (D.obj i).obj.of) (fun i ↦ (D.obj i).property) a ha ha_marking
  let G' : (markedCurveFamilies.{u} n).obj (.mk (op T)) := ⟨⟨G⟩, hG⟩
  refine ⟨G', markedCurveDescent_isoOfPullbacks (P := P) n f D G'
    (fun i ↦ a i ≫ e.hom) ?_ ?_ ?_⟩
  · intro i
    change IsPullback (a i ≫ e.hom) (D.obj i).obj.of.space.hom.hom
      G.space.hom.hom (yoneda.map (f i))
    refine (ha i).of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact (Category.id_comp _).symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
    · exact (Category.comp_id _).trans he_base.symm
    · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · intro i j
    change ((D.obj i).obj.of.marking j).hom ≫ (a i ≫ e.hom) =
      yoneda.map (f i) ≫ (G.marking j).hom
    have h := congrArg (fun b ↦ b ≫ e.hom) (ha_marking i j)
    exact Eq.trans (Category.assoc _ _ _).symm
      (Eq.trans h (Eq.trans (Category.assoc _ _ _)
        (congrArg (fun b ↦ yoneda.map (f i) ≫ b) (he_marking j))))
  · intro V q i k g h hg hh
    let transition := (D.hom q g h hg hh).hom.iso.hom.1.left.hom
    let proj₁ := pullback.fst (D.obj i).obj.of.space.hom.hom (yoneda.map g)
    let proj₂ := pullback.fst (D.obj k).obj.of.space.hom.hom (yoneda.map h)
    change transition ≫ proj₂ ≫ a k ≫ e.hom = proj₁ ≫ a i ≫ e.hom
    have hD' : (D'.hom q g h hg hh).iso.hom.1.left.hom = transition := by
      simp only [D', Pseudofunctor.StrongTrans.mapPullHom_def]
      change (𝟙 _ ≫ (D.hom q g h hg hh).hom ≫ 𝟙 _).iso.hom.1.left.hom = transition
      rw [Category.id_comp, Category.comp_id]
    have hcompare := congrArg (fun b ↦ b ≫ e.hom) (hcompat V q i k g h hg hh)
    rw [hD'] at hcompare
    exact Eq.trans
      (congrArg (fun b ↦ transition ≫ b) (Category.assoc proj₂ (a k) e.hom).symm)
      (Eq.trans (Category.assoc _ _ _).symm
        (Eq.trans hcompare (Category.assoc _ _ _)))

end Stack

end HodgeAtoms
