module
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.GroupScheme.AbelianTorsion.Cube.OpenSubgroup
public section
open CategoryTheory Limits AlgebraicGeometry
namespace HodgeAtoms

/-- A geometric node in the image of the intersection of two chart
branches lifts to a rational point on both branches with the same image. -/
theorem bigJFixed_chart_node {K : Type} [Field K] [IsAlgClosed K]
    {X Z L R : Scheme.{0}} (p : Z ⟶ X) (l : L ⟶ Z) (r : R ⟶ Z)
    [LocallyOfFiniteType p] [LocallyOfFiniteType l] [LocallyOfFiniteType r]
    (x : Spec (.of K) ⟶ X)
    (hit : x (IsLocalRing.closedPoint K) ∈ p '' (Set.range l ∩ Set.range r)) :
    ∃ (a : Spec (.of K) ⟶ L) (b : Spec (.of K) ⟶ R), a ≫ l = b ≫ r ∧ a ≫ l ≫ p = x := by
  let j := pullback.fst l r ≫ l ≫ p
  obtain ⟨z,⟨⟨u,hu⟩,⟨v,hv⟩⟩,hz⟩ := hit
  obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := l) (g := r) u v (hu.trans hv.symm)
  have eq : j w = x (IsLocalRing.closedPoint K) := by
    simp only [j,Scheme.Hom.comp_apply,hw,hu,hz]
  obtain ⟨y,_,_⟩ := Scheme.Pullback.exists_preimage_pullback (f := j) (g := x) w _ eq
  let A := Over.mk (pullback.snd j x)
  have : LocallyOfFiniteType A.hom := by
    change LocallyOfFiniteType (pullback.snd j x)
    unfold j
    infer_instance
  obtain ⟨t,_⟩ := Stacks.Groupoids.exists_comp_mem_of_nonempty (k := K) (A := A) ⊤ ⟨y,trivial⟩
  let s := t.left ≫ pullback.fst j x
  refine ⟨s ≫ pullback.fst l r,s ≫ pullback.snd l r,by simp [pullback.condition],?_⟩
  rw [Category.assoc]
  change (t.left ≫ pullback.fst j x) ≫ j = x
  have ht : t.left ≫ pullback.snd j x = 𝟙 _ := t.w
  rw [Category.assoc,pullback.condition,← Category.assoc,ht,Category.id_comp]
end HodgeAtoms
