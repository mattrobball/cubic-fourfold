module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_universal
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.glue_tests
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_extend

public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- Compatible local values on split tests descend uniquely if the admissible
bases are closed under refinement and include a split étale cover. -/
theorem markedLift_split_glue {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    (F : CommRingCat.{u} ⥤ Type v) (good : ∀ A : CommRingCat.{u}, (R ⟶ A) → Prop)
    (stable : ∀ (A B : CommRingCat.{u}) (a : R ⟶ A) (p : A ⟶ B), good A a → good B (a ≫ p))
    (glue : ∀ (R : CommRingCat.{u}) (ι : Type u) (A : ι → CommRingCat.{u}) (f : ∀ i, R ⟶ A i),
      (∀ i, Etale (Spec.map (f i))) →
      (∀ x : Spec R, ∃ i, ∃ y : Spec (A i), Spec.map (f i) y = x) →
      ∀ x : ∀ i, F.obj (A i), (∀ i j (B : CommRingCat.{u}) (p : A i ⟶ B) (q : A j ⟶ B),
        f i ≫ p = f j ≫ q → F.map p (x i) = F.map q (x j)) →
      ∃! t, ∀ i, F.map (f i) t = x i) :
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
      Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
    let D {A : CommRingCat.{u}} (P : ModuleCat.{u} A) := CommRingCat.of (TrivSqZeroExt A P)
    let j {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : A ⟶ D P :=
      CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)
    let d {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : D P ⟶ A :=
      CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom
    (∃ (ι : Type u) (A : ι → CommRingCat.{u}) (a : ∀ i, R ⟶ A i)
        (P : ∀ i, ModuleCat.{u} (A i)) (g : ∀ i, D N ⟶ D (P i)),
      (∀ i, good (A i) (a i)) ∧
      (∀ i, a i ≫ j (P i) = j N ≫ g i) ∧ (∀ i, g i ≫ d (P i) = d N ≫ a i) ∧
      (∀ i, Etale (Spec.map (g i))) ∧ (∀ x : Spec (D N), ∃ i, ∃ y, Spec.map (g i) y = x)) →
    ∀ z : ∀ (A : CommRingCat.{u}) (a : R ⟶ A), good A a →
        ∀ (P : ModuleCat.{u} A) (g : D N ⟶ D P),
        a ≫ j P = j N ≫ g → g ≫ d P = d N ≫ a → F.obj (D P),
      (∀ (A B : CommRingCat.{u}) (a : R ⟶ A) (b : R ⟶ B) (ha : good A a) (hb : good B b)
        (P : ModuleCat.{u} A) (Q : ModuleCat.{u} B) (g : D N ⟶ D P) (h : D N ⟶ D Q)
        (hg : a ≫ j P = j N ≫ g) (hg' : g ≫ d P = d N ≫ a)
        (hh : b ≫ j Q = j N ≫ h) (hh' : h ≫ d Q = d N ≫ b)
        (u : A ⟶ B) (m : D P ⟶ D Q), a ≫ u = b → j P ≫ m = u ≫ j Q →
          g ≫ m = h → m ≫ d Q = d P ≫ u →
          F.map m (z A a ha P g hg hg') = z B b hb Q h hh hh') →
      ∃! t : F.obj (D N), ∀ (A : CommRingCat.{u}) (a : R ⟶ A) (ha : good A a)
          (P : ModuleCat.{u} A) (g : D N ⟶ D P)
          (hg : a ≫ j P = j N ≫ g) (hg' : g ≫ d P = d N ≫ a),
          F.map g t = z A a ha P g hg hg' := by
  intro D j d cover z hz
  obtain ⟨ι, A, a, P, g, ha, hg, hg', he, hs⟩ := cover
  let x := fun i => z (A i) (a i) (ha i) (P i) (g i) (hg i) (hg' i)
  have comp (i : ι) (B : CommRingCat.{u}) (b : R ⟶ B) (hb : good B b)
      (Q : ModuleCat.{u} B) (h : D N ⟶ D Q)
      (hh : b ≫ j Q = j N ≫ h) (hh' : h ≫ d Q = d N ≫ b)
      (T : CommRingCat.{u}) (p : D (P i) ⟶ T) (q : D Q ⟶ T) (e : g i ≫ p = h ≫ q) :
      F.map p (x i) = F.map q (z B b hb Q h hh hh') := by
    have ht : good T (j N ≫ g i ≫ p) := by
      rw [← Category.assoc, ← hg, Category.assoc]
      exact stable _ _ _ _ (ha i)
    obtain ⟨v, hv⟩ := markedLift_split_extend N F good z hz T (g i ≫ p) ht
    exact (hv (A i) (a i) (ha i) (P i) (g i) (hg i) (hg' i) p rfl).trans
      (hv B b hb Q h hh hh' q e.symm).symm
  obtain ⟨t, _, hu, hv⟩ := markedLift_glue_tests F glue (D N) ι (fun i => D (P i))
    g he hs x (fun i l => comp i (A l) (a l) (ha l) (P l) (g l) (hg l) (hg' l))
  refine ⟨t, ?_, fun t' ht' => hu t' (fun i =>
    ht' (A i) (a i) (ha i) (P i) (g i) (hg i) (hg' i))⟩
  intro B b hb Q h hh hh'
  exact hv (D Q) h _ (fun i => comp i B b hb Q h hh hh')

end HodgeAtoms.Stack
