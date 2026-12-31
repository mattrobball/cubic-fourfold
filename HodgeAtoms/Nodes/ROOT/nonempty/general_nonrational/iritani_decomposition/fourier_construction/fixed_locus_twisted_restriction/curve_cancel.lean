module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_vertical

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- Compose the comparison on the source with a vertical identification
on the target. The two factors of the target map are retained separately. -/
theorem bigJFixed_curve_cancel {X Y : SchPseudofunctor.{0}}
    {k m : ℕ} (σ : Fin k ≃ Fin m) {A B : Scheme.{0}} (i : A ⟶ B)
    (τ : X ⟶ Y) (r : X ⟶ X)
    (K : CoGrothendieck Y ⥤ Scheme.{0}) (H : CoGrothendieck X ⥤ Scheme.{0})
    (j : ∀ z : CoGrothendieck Y, K.obj z ⟶ z.base) (b : ∀ z : CoGrothendieck X, H.obj z ⟶ z.base)
    (d : ∀ z : CoGrothendieck Y, Fin k → (z.base ⟶ K.obj z))
    (p : ∀ z : CoGrothendieck X, Fin m → (z.base ⟶ H.obj z))
    (t : ∀ z, K.obj z ⟶ B)
    (D : CoGrothendieck X → Scheme.{0}) (v : ∀ z, H.obj z ⟶ D z) (w : ∀ z, D z ⟶ A) :
    let L := CoGrothendieck.map τ
    let R := CoGrothendieck.map r
    (∃ u : L ⋙ K ≅ R ⋙ H,
      (∀ z, u.hom.app z ≫ b (R.obj z) = j (L.obj z)) ∧
      (∀ z, u.hom.app z ≫ v (R.obj z) ≫ w (R.obj z) ≫ i = t (L.obj z)) ∧
      ∀ z l, d (L.obj z) l ≫ u.hom.app z = p (R.obj z) (σ l)) →
    (∃ e : R ⋙ H ≅ H,
      (∀ z, e.hom.app z ≫ b z = b (R.obj z)) ∧
      (∀ z, e.hom.app z ≫ v z ≫ w z = v (R.obj z) ≫ w (R.obj z)) ∧
      ∀ z l, p (R.obj z) l ≫ e.hom.app z = p z l) →
    ∀ goal : Prop,
      (∀ u : ∀ z, K.obj (L.obj z) ≅ H.obj z,
        (∀ {z z'} (f : z ⟶ z'), K.map (L.map f) ≫ (u z').hom = (u z).hom ≫ H.map f) →
        (∀ z, (u z).hom ≫ b z = j (L.obj z)) →
        (∀ z l, d (L.obj z) l ≫ (u z).hom = p z (σ l)) →
        (∀ z, (u z).hom ≫ v z ≫ w z ≫ i = t (L.obj z)) → goal) → goal := by
  rintro L R ⟨u,hb,ht,hm⟩ ⟨e,hb',ht',hm'⟩ goal h
  refine h (fun z => u.app z ≪≫ e.app z) (fun f => (u ≪≫ e).hom.naturality f) ?_ ?_ ?_
  · intro z
    exact (Category.assoc _ _ _).trans ((congrArg (u.hom.app z ≫ ·) (hb' z)).trans (hb z))
  · intro z l
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ e.hom.app z) (hm z l)).trans (hm' z (σ l)))
  · intro z
    have H' := congrArg (· ≫ i) (ht' z)
    simp only [Category.assoc] at H'
    exact (Category.assoc _ _ _).trans ((congrArg (u.hom.app z ≫ ·) H').trans (ht z))
end HodgeAtoms.Stack
