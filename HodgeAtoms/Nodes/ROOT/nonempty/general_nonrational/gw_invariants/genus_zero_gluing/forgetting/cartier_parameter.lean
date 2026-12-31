module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Pullbacks

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- In the common étale chart, collision is equality of the two evaluation sections
after arbitrary base change. The two pullback squares control the same lifted section. -/
theorem forgettingCartier_eval_collision
    {A : Type u} [CommRing A] {S C U T : Scheme.{u}}
    {b : Spec (.of A) ⟶ S} {δ μ : S ⟶ C} {a : A}
    {t : U ⟶ C} {g : U ⟶ Spec (.of (Polynomial A))}
    {l m : Spec (.of A) ⟶ U}
    (pl : IsPullback l b t δ) (hm : m ≫ t = b ≫ μ)
    (ql : IsPullback l (𝟙 _) g (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))))
    (qm : IsPullback m (𝟙 _) g (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))))
    (z : T ⟶ Spec (.of A)) :
    z ≫ b ≫ δ = z ≫ b ≫ μ ↔
      z ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a)) =
      z ≫ Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A))) := by
  let σ (x : A) := Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom x))
  let d := Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))
  have sec (x : A) : σ x ≫ d = 𝟙 _ := by
    have hc : (Polynomial.evalRingHom x).comp (algebraMap A (Polynomial A)) = RingHom.id A :=
      RingHom.ext fun _ ↦ Polynomial.eval_C
    dsimp only [σ, d]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hc, CommRingCat.ofHom_id, Spec.map_id]
  have hl : l ≫ g = σ a := ql.w.trans (Category.id_comp _)
  have hk : m ≫ g = σ 0 := qm.w.trans (Category.id_comp _)
  change _ ↔ z ≫ σ a = z ≫ σ 0
  constructor
  · intro h
    have w : (z ≫ m) ≫ t = (z ≫ b) ≫ δ := by rw [Category.assoc, hm, Category.assoc, h]
    let y := pl.lift _ _ w
    have hy : y ≫ l = z ≫ m := pl.lift_fst _ _ w
    have he : y ≫ σ a = z ≫ σ 0 := by rw [← hl, ← Category.assoc, hy, Category.assoc, hk]
    have ey : y = z := by
      simpa only [Category.assoc, sec, Category.comp_id] using
        congrArg (fun f => f ≫ d) he
    exact ey ▸ he
  · intro h
    have w : (z ≫ m) ≫ g = z ≫ σ a := by rw [Category.assoc, hk, h]
    have hy : z ≫ l = z ≫ m := by
      have e : ql.lift _ _ w = z := (Category.comp_id _).symm.trans (ql.lift_snd _ _ w)
      exact (congrArg (fun f => f ≫ l) e.symm).trans (ql.lift_fst _ _ w)
    rw [← pl.w, ← hm, ← Category.assoc, hy, Category.assoc]

end HodgeAtoms.Stack
