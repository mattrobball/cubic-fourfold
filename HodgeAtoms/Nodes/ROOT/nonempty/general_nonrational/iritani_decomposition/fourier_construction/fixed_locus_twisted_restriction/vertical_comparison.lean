module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.curve_cancel

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry
open Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

variable {X Y : SchPseudofunctor.{0}}
    {k m : ℕ} (σ : Fin k ≃ Fin m) {A B : Scheme.{0}} (i : A ⟶ B)
    (τ : X ⟶ Y)
    (K : CoGrothendieck Y ⥤ Scheme.{0}) (H : CoGrothendieck X ⥤ Scheme.{0})
    (j : ∀ z : CoGrothendieck Y, K.obj z ⟶ z.base) (b : ∀ z : CoGrothendieck X, H.obj z ⟶ z.base)
    (d : ∀ z : CoGrothendieck Y, Fin k → (z.base ⟶ K.obj z))
    (p : ∀ z : CoGrothendieck X, Fin m → (z.base ⟶ H.obj z))
    (t : ∀ z, K.obj z ⟶ B)
    (D : CoGrothendieck X → Scheme.{0}) (v : ∀ z, H.obj z ⟶ D z) (w : ∀ z, D z ⟶ A)

/-- A comparison of the two families over the test schemes respecting the
change of target and the permutation of markings. -/
def BigJFixedCurveComparison : Prop :=
    let L := CoGrothendieck.map τ
    ∃ u : ∀ z, K.obj (L.obj z) ≅ H.obj z,
        (∀ {z z'} (f : z ⟶ z'), K.map (L.map f) ≫ (u z').hom = (u z).hom ≫ H.map f) ∧
        (∀ z, (u z).hom ≫ b z = j (L.obj z)) ∧
        (∀ z l, d (L.obj z) l ≫ (u z).hom = p z (σ l)) ∧
        (∀ z, (u z).hom ≫ v z ≫ w z ≫ i = t (L.obj z))

/-- The naturality, base, marking and target conditions on the comparison. -/
theorem bigJFixedCurveComparison_iff :
    BigJFixedCurveComparison σ i τ K H j b d p t D v w ↔
    let L := CoGrothendieck.map τ
    ∃ u : ∀ z, K.obj (L.obj z) ≅ H.obj z,
        (∀ {z z'} (f : z ⟶ z'), K.map (L.map f) ≫ (u z').hom = (u z).hom ≫ H.map f) ∧
        (∀ z, (u z).hom ≫ b z = j (L.obj z)) ∧
        (∀ z l, d (L.obj z) l ≫ (u z).hom = p z (σ l)) ∧
        (∀ z, (u z).hom ≫ v z ≫ w z ≫ i = t (L.obj z)) := Iff.rfl

/-- Remove a vertical change of family from a reindexed comparison. -/
theorem bigJFixed_vertical_comparison {X Y : SchPseudofunctor.{0}}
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
    BigJFixedCurveComparison σ i τ K H j b d p t D v w := by
  intro L R h he
  apply (bigJFixedCurveComparison_iff σ i τ K H j b d p t D v w).mpr
  exact bigJFixed_curve_cancel σ i τ r K H j b d p t D v w h he _
    (fun u hn hb hm ht => ⟨u, hn, hb, hm, ht⟩)
end HodgeAtoms.Stack
