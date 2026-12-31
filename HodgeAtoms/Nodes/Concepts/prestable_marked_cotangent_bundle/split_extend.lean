module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_universal
import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.pushout_map

public noncomputable section

open CategoryTheory

namespace HodgeAtoms.Stack

universe u v

set_option backward.isDefEq.respectTransparency false

/-- On an arbitrary affine overlap one can evaluate natural data on split
extensions by taking a split pushout over the overlap ring. Every factorization
through a split extension gives that same evaluation. -/
theorem markedLift_split_extend {R : CommRingCat.{u}} (N : ModuleCat.{u} R)
    (F : CommRingCat.{u} ⥤ Type v) (good : ∀ A : CommRingCat.{u}, (R ⟶ A) → Prop) :
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : Module (MulOpposite A) P :=
      Module.compHom P (RingEquiv.toOpposite A).symm.toRingHom
    letI {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : IsCentralScalar A P := ⟨fun _ _ => rfl⟩
    let D {A : CommRingCat.{u}} (P : ModuleCat.{u} A) := CommRingCat.of (TrivSqZeroExt A P)
    let j {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : A ⟶ D P :=
      CommRingCat.ofHom (TrivSqZeroExt.inlHom A P)
    let d {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : D P ⟶ A :=
      CommRingCat.ofHom (TrivSqZeroExt.fstHom A A P).toRingHom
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
      ∀ (B : CommRingCat.{u}) (k : D N ⟶ B), good B (j N ≫ k) →
        ∃ v : F.obj B, ∀ (A : CommRingCat.{u}) (a : R ⟶ A) (ha : good A a)
          (P : ModuleCat.{u} A) (g : D N ⟶ D P)
          (hg : a ≫ j P = j N ≫ g) (hg' : g ≫ d P = d N ≫ a)
          (p : D P ⟶ B), g ≫ p = k → F.map p (z A a ha P g hg hg') = v := by
  intro D j d z hz B k hb
  have hd {A : CommRingCat.{u}} (P : ModuleCat.{u} A) : j P ≫ d P = 𝟙 _ := by
    ext x
    rfl
  let b := j N ≫ k
  obtain ⟨Q, h, sq, hh⟩ := markedLift_split_pushout b N
  let q := sq.desc (𝟙 B) k (Category.comp_id _)
  have hq : j Q ≫ q = 𝟙 B := sq.inl_desc _ _ _
  have hq' : h ≫ q = k := sq.inr_desc _ _ _
  refine ⟨F.map q (z B b hb Q h sq.w hh), ?_⟩
  intro A a ha P g hg hg' p hp
  obtain ⟨P₀, g₀, sq₀, hg₀⟩ := markedLift_split_pushout a N
  obtain ⟨m, hm, hm', hm'', _⟩ := markedLift_pushout_map sq₀ hg (d N) (d P₀) (d P)
    (hd P₀) (hd P) hg₀ hg' (𝟙 A) (Category.comp_id a)
  have hmz := hz A A a a ha ha P₀ P g₀ g sq₀.w hg₀ hg hg' (𝟙 A) m
    (Category.comp_id a) hm hm' hm''
  let u := j P ≫ p
  have hu : a ≫ u = b := by
    dsimp only [u, b]
    rw [← Category.assoc, hg, Category.assoc, hp]
  obtain ⟨n, hn, hn', hn'', hnq⟩ := markedLift_pushout_map sq₀ sq.w (d N) (d P₀) (d Q)
    (hd P₀) (hd Q) hg₀ hh u hu
  have hnz := hz A B a b ha hb P₀ Q g₀ h sq₀.w hg₀ sq.w hh u n hu hn hn' hn''
  have eq : m ≫ p = n ≫ q := by
    apply hnq
    · rw [← Category.assoc, hm, Category.id_comp, hq, Category.comp_id]
    · rw [← Category.assoc, hm', hp, hq']
  rw [← hmz, ← hnz, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, eq]

end HodgeAtoms.Stack
