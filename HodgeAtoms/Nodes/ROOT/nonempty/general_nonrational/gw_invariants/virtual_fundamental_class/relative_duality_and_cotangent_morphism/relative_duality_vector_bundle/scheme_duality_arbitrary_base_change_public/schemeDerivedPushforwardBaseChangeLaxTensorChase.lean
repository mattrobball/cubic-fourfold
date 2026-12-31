module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Monoidal.Functor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.traceDualityMorphism_baseChange

public section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ w

/-- In a family of oplax monoidal functors, the comparison between two equal members respects
the tensor comparisons. -/
theorem oplax_eqToIso_tensor {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A] {ι : Type w} (F : ι → B ⥤ A)
    [∀ i, (F i).OplaxMonoidal] {i j : ι} (h : i = j) (U V : B) :
    (eqToIso (congrArg F h)).hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ (F j) U V =
      Functor.OplaxMonoidal.δ (F i) U V ≫
        ((eqToIso (congrArg F h)).hom.app U ⊗ₘ (eqToIso (congrArg F h)).hom.app V) := by
  subst h
  simp

/-- A square of oplax monoidal functors, two of them strong, whose comparison factors through
two composites that respect the tensor comparisons, itself respects the tensor comparisons. -/
theorem oplax_square_tensor_of_comp
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
    {B' : Type u₃} [Category.{v₃} B'] [MonoidalCategory B']
    {A' : Type u₄} [Category.{v₄} A'] [MonoidalCategory A']
    (L : B ⥤ A) (L' : B' ⥤ A') (G : B ⥤ B') (K : A ⥤ A') (H₁ H₂ : B ⥤ A')
    [L.OplaxMonoidal] [L'.OplaxMonoidal] [G.Monoidal] [K.Monoidal]
    [H₁.OplaxMonoidal] [H₂.OplaxMonoidal]
    (p : G ⋙ L' ≅ H₁) (e : H₁ ≅ H₂) (q : L ⋙ K ≅ H₂) (s : G ⋙ L' ⟶ L ⋙ K)
    (hs : s = p.hom ≫ e.hom ≫ q.inv) (U V : B)
    (hp : L'.map (Functor.OplaxMonoidal.δ G U V) ≫
        Functor.OplaxMonoidal.δ L' (G.obj U) (G.obj V) ≫ (p.hom.app U ⊗ₘ p.hom.app V) =
      p.hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ H₁ U V)
    (he : e.hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ H₂ U V =
      Functor.OplaxMonoidal.δ H₁ U V ≫ (e.hom.app U ⊗ₘ e.hom.app V))
    (hq : K.map (Functor.OplaxMonoidal.δ L U V) ≫
        Functor.OplaxMonoidal.δ K (L.obj U) (L.obj V) ≫ (q.hom.app U ⊗ₘ q.hom.app V) =
      q.hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ H₂ U V) :
    L'.map (Functor.LaxMonoidal.μ G U V) ≫ s.app (U ⊗ V) ≫
        K.map (Functor.OplaxMonoidal.δ L U V) =
      Functor.OplaxMonoidal.δ L' (G.obj U) (G.obj V) ≫ (s.app U ⊗ₘ s.app V) ≫
        Functor.LaxMonoidal.μ K (L.obj U) (L.obj V) := by
  have key : s.app (U ⊗ V) ≫ K.map (Functor.OplaxMonoidal.δ L U V) ≫
      Functor.OplaxMonoidal.δ K (L.obj U) (L.obj V) ≫ (q.hom.app U ⊗ₘ q.hom.app V) =
      L'.map (Functor.OplaxMonoidal.δ G U V) ≫
        Functor.OplaxMonoidal.δ L' (G.obj U) (G.obj V) ≫
          (s.app U ⊗ₘ s.app V) ≫ (q.hom.app U ⊗ₘ q.hom.app V) := by
    have h2 : (s.app U ⊗ₘ s.app V) ≫ (q.hom.app U ⊗ₘ q.hom.app V) =
        (p.hom.app U ⊗ₘ p.hom.app V) ≫ (e.hom.app U ⊗ₘ e.hom.app V) := by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom]
      simp [hs]
    have h3 : s.app (U ⊗ V) ≫ q.hom.app (U ⊗ V) =
        p.hom.app (U ⊗ V) ≫ e.hom.app (U ⊗ V) := by
      simp [hs]
    rw [hq, h2, reassoc_of% h3, he, reassoc_of% hp]
  have key' : s.app (U ⊗ V) ≫ K.map (Functor.OplaxMonoidal.δ L U V) ≫
      Functor.OplaxMonoidal.δ K (L.obj U) (L.obj V) =
      L'.map (Functor.OplaxMonoidal.δ G U V) ≫
        Functor.OplaxMonoidal.δ L' (G.obj U) (G.obj V) ≫ (s.app U ⊗ₘ s.app V) := by
    have hi : (q.hom.app U ⊗ₘ q.hom.app V) ≫ (q.inv.app U ⊗ₘ q.inv.app V) = 𝟙 _ := by
      rw [tensorHom_comp_tensorHom]
      simp
    have := congrArg (· ≫ (q.inv.app U ⊗ₘ q.inv.app V)) key
    simp only [Category.assoc, hi] at this
    exact (by simpa only [Functor.comp_obj, Category.comp_id] using this)
  have h4 := congrArg (fun t => L'.map (Functor.LaxMonoidal.μ G U V) ≫ t ≫
    Functor.LaxMonoidal.μ K (L.obj U) (L.obj V)) key'
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id] at h4
  rw [h4, ← Functor.map_comp_assoc, Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Base change along strong pullbacks respects the tensor comparisons of the right adjoints, when
the comparison of the two composite pullbacks factors through two members of a
family of oplax monoidal functors, equal to each other, and respects the tensor comparisons. -/
theorem baseChange_lax_tensor_of_comp
    {B : Type u₁} [Category.{v₁} B] [MonoidalCategory B]
    {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
    {B' : Type u₃} [Category.{v₃} B'] [MonoidalCategory B']
    {A' : Type u₄} [Category.{v₄} A'] [MonoidalCategory A']
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) {L' : B' ⥤ A'} {R' : A' ⥤ B'} (adj' : L' ⊣ R')
    (G : B ⥤ B') (K : A ⥤ A') {ι : Type w} (F : ι → B ⥤ A') {i j : ι} (h : i = j)
    [L.OplaxMonoidal] [L'.OplaxMonoidal] [G.OplaxMonoidal] [K.OplaxMonoidal]
    [∀ i, (F i).OplaxMonoidal]
    (hG : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ G X Y)) (hG' : IsIso (Functor.OplaxMonoidal.η G))
    (hK : ∀ X Y, IsIso (Functor.OplaxMonoidal.δ K X Y)) (hK' : IsIso (Functor.OplaxMonoidal.η K))
    (p : G ⋙ L' ≅ F i) (q : L ⋙ K ≅ F j) (s : G ⋙ L' ⟶ L ⋙ K)
    (b : R ⋙ G ⟶ K ⋙ R')
    (hb : ∀ X : A, L'.map (b.app X) ≫ adj'.counit.app (K.obj X) =
      s.app (R.obj X) ≫ K.map (adj.counit.app X))
    (hs : s = p.hom ≫ (eqToIso (congrArg F h)).hom ≫ q.inv)
    (hp : ∀ U V, L'.map (Functor.OplaxMonoidal.δ G U V) ≫
        Functor.OplaxMonoidal.δ L' (G.obj U) (G.obj V) ≫ (p.hom.app U ⊗ₘ p.hom.app V) =
      p.hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ (F i) U V)
    (hq : ∀ U V, K.map (Functor.OplaxMonoidal.δ L U V) ≫
        Functor.OplaxMonoidal.δ K (L.obj U) (L.obj V) ≫ (q.hom.app U ⊗ₘ q.hom.app V) =
      q.hom.app (U ⊗ V) ≫ Functor.OplaxMonoidal.δ (F j) U V)
    (X Y : A) :
    letI := hG
    letI := hG'
    letI : G.Monoidal := Functor.Monoidal.ofOplaxMonoidal G
    letI := hK
    letI := hK'
    letI : K.Monoidal := Functor.Monoidal.ofOplaxMonoidal K
    letI := adj.rightAdjointLaxMonoidal
    letI := adj'.rightAdjointLaxMonoidal
    Functor.LaxMonoidal.μ G (R.obj X) (R.obj Y) ≫ G.map (Functor.LaxMonoidal.μ R X Y) ≫
        b.app (X ⊗ Y) =
      (b.app X ⊗ₘ b.app Y) ≫ Functor.LaxMonoidal.μ R' (K.obj X) (K.obj Y) ≫
        R'.map (Functor.LaxMonoidal.μ K X Y) := by
  letI := hG
  letI := hG'
  letI : G.Monoidal := Functor.Monoidal.ofOplaxMonoidal G
  letI := hK
  letI := hK'
  letI : K.Monoidal := Functor.Monoidal.ofOplaxMonoidal K
  exact baseChange_lax_tensor (adj := adj) (adj' := adj') (K := K) (G := G) s b hb
    (fun U V => oplax_square_tensor_of_comp L L' G K (F i) (F j) p (eqToIso (congrArg F h)) q s hs U V (hp U V)
      (oplax_eqToIso_tensor F h U V) (hq U V)) X Y

end HodgeAtoms
