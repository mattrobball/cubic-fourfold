module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import StacksFrontier.AlgebraicGeometry.Schemes.ZariskiAndSeparation.Separated

/-!
# Separatedness of affine good quotients

A good quotient `Y` of `W` is separated over a base if two points of `Y` over the same point of the
base have affine neighbourhoods `A` and `B` whose intersection is described, in both, by the
nonvanishing of invariant functions on `W` that are inverse to each other there.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

universe u

namespace HodgeAtoms

/-- The pullbacks of the function `s` along the two morphisms `a` and `b` agree. For the action
morphism and the projection of a group action this says that `s` is an invariant function. -/
def SectionsAgree {P X : Scheme.{u}} (a b : P ⟶ X) {O : X.Opens} (s : Γ(X, O)) : Prop :=
  ∀ (V : P.Opens) (ha : V ≤ a ⁻¹ᵁ O) (hb : V ≤ b ⁻¹ᵁ O), a.appLE O V ha s = b.appLE O V hb s

theorem sectionsAgree_iff {P X : Scheme.{u}} (a b : P ⟶ X) {O : X.Opens} (s : Γ(X, O)) :
    SectionsAgree a b s ↔ ∀ (V : P.Opens) (ha : V ≤ a ⁻¹ᵁ O) (hb : V ≤ b ⁻¹ᵁ O),
      a.appLE O V ha s = b.appLE O V hb s := by
  rw [SectionsAgree]

/-- An invariant function over the preimage of an open of a good quotient is the pullback of a
function on this open. -/
theorem exists_app_eq_of_sectionsAgree {S : Scheme.{u}} (G : Over S) [GrpObj G] {W Y : Over S}
    [ModObj G W] (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p)
    (hgood : affineGoodQuotient G W Y inferInstance p hp) {O : Y.left.Opens}
    (s : Γ(W.left, p.left ⁻¹ᵁ O))
    (hs : SectionsAgree (γ[G, W]).left (snd G W).left s) : ∃ t, p.left.app O t = s := by
  refine (affineGoodQuotient_sectionwise G W Y p (congrArg Over.Hom.left hp) hgood O).2 s ?_
  rw [Scheme.Hom.app_eq_appLE]
  exact hs _ _ _

private theorem exists_restrict_eq_pow_mul {X : Scheme.{u}} {A D : X.Opens} (hA : IsAffineOpen A)
    (f : Γ(X, A)) (hD : D = X.basicOpen f) (hDA : D ≤ A) (z : Γ(X, D)) :
    ∃ (n : ℕ) (y : Γ(X, A)), X.presheaf.map (homOfLE hDA).op y =
      X.presheaf.map (homOfLE hDA).op f ^ n * z := by
  subst hD
  exact exists_eq_pow_mul_of_isAffineOpen X A hA f z

/-- If the intersection of an affine open `A` with an open `B` is the nonvanishing locus of a
function on `A` whose inverse extends to `B`, then the functions on the intersection are generated
by those on `A` and on `B`. -/
private theorem sectionTensorMap_surjective {X : Scheme.{u}} {A B : X.Opens}
    (hA : IsAffineOpen A) (f : Γ(X, A)) (g : Γ(X, B)) (hf : X.basicOpen f = A ⊓ B)
    (hfg : X.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op f *
      X.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op g = 1) :
    Function.Surjective (Stacks.AlgebraicGeometry.sectionTensorMap X A B) := by
  intro z
  obtain ⟨n, y, hy⟩ := exists_restrict_eq_pow_mul hA f hf.symm inf_le_left z
  refine ⟨y ⊗ₜ[ℤ] (g ^ n), ?_⟩
  have h1 : Stacks.AlgebraicGeometry.sectionTensorMap X A B (y ⊗ₜ[ℤ] (g ^ n)) =
      X.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op y *
        X.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op (g ^ n) := by
    exact Algebra.TensorProduct.lift_tmul _ _ _ _ _
  rw [h1, hy, map_pow, mul_right_comm, ← mul_pow, hfg, one_pow, one_mul]

/-- Let `p : W ⟶ Y` be an affine good quotient and `r : Y ⟶ T` a morphism. Suppose that any two
points of `Y` with the same image in `T` have affine neighbourhoods `A` and `B` over an affine open
of `T`, and invariant functions `s` on the preimage of `A` and `t` on the preimage of `B` such that
`s` is nonzero exactly over `A ⊓ B` and `s * t = 1` there. Then `r` is separated. -/
theorem isSeparated_of_affineGoodQuotient {S : Scheme.{u}} (G : Over S) [GrpObj G] {W Y : Over S}
    [ModObj G W] (p : W ⟶ Y) (hp : γ[G, W] ≫ p = snd G W ≫ p)
    (hgood : affineGoodQuotient G W Y inferInstance p hp) {T : Scheme.{u}} (r : Y.left ⟶ T)
    (h : ∀ y₁ y₂ : Y.left, r y₁ = r y₂ → ∃ (A B : Y.left.Opens) (C : T.Opens),
      y₁ ∈ A ∧ y₂ ∈ B ∧ IsAffineOpen A ∧ IsAffineOpen B ∧ IsAffineOpen C ∧
      A ≤ r ⁻¹ᵁ C ∧ B ≤ r ⁻¹ᵁ C ∧
      ∃ (s : Γ(W.left, p.left ⁻¹ᵁ A)) (t : Γ(W.left, p.left ⁻¹ᵁ B)),
        SectionsAgree (γ[G, W]).left (snd G W).left s ∧
        SectionsAgree (γ[G, W]).left (snd G W).left t ∧
        W.left.basicOpen s = p.left ⁻¹ᵁ A ⊓ p.left ⁻¹ᵁ B ∧
        W.left.presheaf.map (homOfLE inf_le_left : p.left ⁻¹ᵁ A ⊓ p.left ⁻¹ᵁ B ⟶ _).op s *
          W.left.presheaf.map (homOfLE inf_le_right : p.left ⁻¹ᵁ A ⊓ p.left ⁻¹ᵁ B ⟶ _).op t = 1) :
    IsSeparated r := by
  refine Stacks.AlgebraicGeometry.isSeparated_of_affine_intersections r fun y₁ y₂ hy => ?_
  obtain ⟨A, B, C, h₁, h₂, hA, hB, hC, hAC, hBC, s, t, hs, ht, hst, hst1⟩ := h y₁ y₂ hy
  obtain ⟨f, rfl⟩ := exists_app_eq_of_sectionsAgree G p hp hgood s hs
  obtain ⟨g, rfl⟩ := exists_app_eq_of_sectionsAgree G p hp hgood t ht
  have hsurj : Surjective p.left := hgood.2.1
  have hf : Y.left.basicOpen f = A ⊓ B := by
    rw [← Scheme.preimage_basicOpen] at hst
    ext y
    obtain ⟨x, rfl⟩ := p.left.surjective y
    exact iff_of_eq (congrArg (fun O : W.left.Opens => x ∈ O) hst)
  have hfg : Y.left.presheaf.map (homOfLE (inf_le_left : A ⊓ B ≤ A)).op f *
      Y.left.presheaf.map (homOfLE (inf_le_right : A ⊓ B ≤ B)).op g = 1 := by
    apply (affineGoodQuotient_sectionwise G W Y p (congrArg Over.Hom.left hp) hgood (A ⊓ B)).1
    rw [map_mul, map_one]
    refine Eq.trans ?_ hst1
    congr 1
    · exact ConcreteCategory.congr_hom
        (p.left.naturality (homOfLE (inf_le_left : A ⊓ B ≤ A)).op) f
    · exact ConcreteCategory.congr_hom
        (p.left.naturality (homOfLE (inf_le_right : A ⊓ B ≤ B)).op) g
  exact ⟨A, B, C, h₁, h₂, hA, hB, hC, hAC, hBC, hf ▸ hA.basicOpen f,
    sectionTensorMap_surjective hA f g hf hfg⟩

end HodgeAtoms
