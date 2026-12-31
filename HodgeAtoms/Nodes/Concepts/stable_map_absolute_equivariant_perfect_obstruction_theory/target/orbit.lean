module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.over_tensor_is_pullback

public section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
namespace HodgeAtoms
universe u

/-- Two lifted evaluations give the same map to the associated bundle
along a curve arrow if both coordinates change by the same group element. -/
theorem associatedBundleOrbitEquation {S : Scheme.{u}} {G U X B : Over S}
    {actU : G ⊗ U ⟶ U} {actX : G ⊗ X ⟶ X} {π : U ⟶ B} {Y : Over B.left}
    {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (ha : IsAlgebraicAssociatedBundle actU actX π Y cover)
    {D : Over S} {D' : Scheme.{u}} (c : D.left ⟶ D')
    (j : D.left ⟶ (U ⊗ X).left) (k : D' ⟶ (U ⊗ X).left)
    (g : D ⟶ G) (u : D ⟶ U) (x : D ⟶ X)
    (hj : j ≫ (fst U X).left = u.left) (hx : j ≫ (snd U X).left = x.left)
    (hk : c ≫ k ≫ (fst U X).left = (lift g u ≫ actU).left)
    (hy : c ≫ k ≫ (snd U X).left = (lift g x ≫ actX).left) :
    c ≫ k ≫ cover.left = j ≫ cover.left := by
  have hd := ((isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp ha).2
  let a := lift (G ◁ fst U X ≫ actU) (G ◁ snd U X ≫ actX)
  let t := lift g (lift u x)
  have h₁ : t ≫ a ≫ fst U X = lift g u ≫ actU := by
    dsimp only [t, a]
    rw [lift_fst, lift_whiskerLeft_assoc, lift_fst]
  have h₂ : t ≫ a ≫ snd U X = lift g x ≫ actX := by
    dsimp only [t, a]
    rw [lift_snd, lift_whiskerLeft_assoc, lift_snd]
  have eq : c ≫ k = (t ≫ a).left := by
    apply (isPullback_overTensor U X).hom_ext
    · rw [Category.assoc, hk, ← h₁, ← Category.assoc]
      rfl
    · rw [Category.assoc, hy, ← h₂, ← Category.assoc]
      rfl
  have ej : j = (lift u x).left := by
    apply (isPullback_overTensor U X).hom_ext
    · rw [hj]
      exact (congrArg CommaMorphism.left (lift_fst u x)).symm
    · rw [hx]
      exact (congrArg CommaMorphism.left (lift_snd u x)).symm
  rw [← Category.assoc, eq, ej]
  have w : (t ≫ a) ≫ cover = lift u x ≫ cover := by
    rw [Category.assoc, show a ≫ cover = _ from hd, ← Category.assoc]
    exact congrArg (· ≫ cover) (lift_snd g (lift u x))
  exact congrArg CommaMorphism.left w

end HodgeAtoms
