module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.DescentDatum
public import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor
import HodgeAtoms.Nodes.def.stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms
open Stack
universe u

/-- Moving the torsor coordinate determines a unique simultaneous translation
of the fibre. These translations give the descent action on the product. -/
theorem exists_associated_descent {S : Scheme.{u}} {G U B : Over S} [GrpObj G]
    [ModObj G U] (π : U ⟶ B) [hπ : IsFppfGTorsor (G := G) π]
    (Y : Over S) [ModObj G Y] :
    ∃ D : TauCeti.DescentDatum π (Over.mk (fst U Y)),
      ∀ {Z : Over S} (r : Z ⟶ pullback π (fst U Y ≫ π)) (g : Z ⟶ G),
        g • (r ≫ pullback.snd _ _ ≫ fst U Y) = r ≫ pullback.fst _ _ →
        r ≫ D.act = lift (r ≫ pullback.fst _ _) (g • (r ≫ pullback.snd _ _ ≫ snd U Y)) := by
  let a := pullback.fst π (fst U Y ≫ π)
  let b := pullback.snd π (fst U Y ≫ π)
  obtain ⟨m, hm, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π (b ≫ fst U Y) a
    (by rw [Category.assoc]; exact pullback.condition.symm)
  let t := lift a (m • (b ≫ snd U Y))
  have hmove {Z : Over S} (r : Z ⟶ pullback π (fst U Y ≫ π)) (g : Z ⟶ G)
      (hg : g • (r ≫ b ≫ fst U Y) = r ≫ a) :
      r ≫ t = lift (r ≫ a) (g • (r ≫ b ≫ snd U Y)) := by
    have hm' : (r ≫ m) • (r ≫ b ≫ fst U Y) = r ≫ a := by
      rw [← hm, Hom.smul_def, Hom.smul_def, comp_lift_assoc]
    have he := IsFppfGTorsor.existsUnique_smul_eq (G := G) π (r ≫ b ≫ fst U Y) (r ≫ a)
      (by simp only [Category.assoc, a, b, pullback.condition])
    rw [← he.unique hm' hg]
    simp only [t, comp_lift, Hom.smul_def, comp_lift_assoc]
  have ht : t ≫ fst U Y = a := lift_fst _ _
  refine ⟨⟨t, ht, ?_, ?_⟩, hmove⟩
  · let r := pullback.lift (f := π) (g := fst U Y ≫ π) (fst U Y) (𝟙 _) (by simp)
    change r ≫ t = 𝟙 _
    rw [hmove r (1 : U ⊗ Y ⟶ G) (by simp [r, a, b])]
    simp [r, a, b]
  · let c := pullback.fst π (a ≫ π)
    let d := pullback.snd π (a ≫ π)
    obtain ⟨g, hg, -⟩ := IsFppfGTorsor.existsUnique_smul_eq (G := G) π (d ≫ a) c
      (by rw [Category.assoc]; exact pullback.condition.symm)
    have hd : (d ≫ m) • (d ≫ b ≫ fst U Y) = d ≫ a := by
      simpa only [Hom.smul_def, comp_lift_assoc] using congrArg (d ≫ ·) hm
    let r := pullback.lift (f := π) (g := fst U Y ≫ π) c (d ≫ t)
      (by rw [Category.assoc, ← Category.assoc t, ht]; exact pullback.condition)
    let r' := pullback.lift (f := π) (g := fst U Y ≫ π) c (d ≫ b)
      (by rw [Category.assoc, show b ≫ fst U Y ≫ π = a ≫ π from pullback.condition.symm]
          exact pullback.condition)
    change r ≫ t = r' ≫ t
    have hr : g • (r ≫ b ≫ fst U Y) = r ≫ a := by
      simp only [r, b, a, pullback.lift_snd_assoc, Category.assoc, ht, pullback.lift_fst]; exact hg
    have hr' : (g * (d ≫ m)) • (r' ≫ b ≫ fst U Y) = r' ≫ a := by
      rw [mul_smul, show r' ≫ b ≫ fst U Y = d ≫ b ≫ fst U Y by simp [r', b], hd, hg]
      exact (pullback.lift_fst _ _ _).symm
    rw [hmove r g hr, hmove r' _ hr', mul_smul]
    simp only [r, r', a, b, pullback.lift_fst, pullback.lift_snd_assoc, Category.assoc,
      t, lift_snd, Hom.smul_def, comp_lift_assoc]

end HodgeAtoms
