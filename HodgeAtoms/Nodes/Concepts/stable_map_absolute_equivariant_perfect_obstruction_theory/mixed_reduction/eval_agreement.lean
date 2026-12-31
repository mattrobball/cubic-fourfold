module
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.associated_point

public section
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj GrpObj

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- On the overlap, compare a section and its image under the ratio of
the two identifications. The action computes the second evaluation in one
chart. The mixed family computes it in the other chart over the same
associated-bundle point. -/
theorem mixedActionEvaluationAgreement {S : Scheme.{0}} {G U X B : Over S}
    [GrpObj G] [ModObj G U] [ModObj G X]
    {π : U ⟶ B} {Y : Over B.left} {cover : U ⊗ X ⟶ (Over.map B.hom).obj Y}
    (h : IsAlgebraicAssociatedBundle γ[G,U] γ[G,X] π Y cover)
    {W : Scheme.{0}} {k : W ⟶ S} (g : Over.mk k ⟶ G) (u : Over.mk k ⟶ U)
    {A D : Scheme.{0}ᵒᵖ ⥤ Type}
    (a : A ⟶ yoneda.obj (U ⊗ X).left) (b : D ⟶ yoneda.obj (U ⊗ X).left)
    (p : A ⟶ yoneda.obj W) (q : D ⟶ yoneda.obj W)
    (x : A ⟶ yoneda.obj X.left) (y : D ⟶ yoneda.obj X.left)
    (ha : a ≫ yoneda.map (fst U X).left = p ≫ yoneda.map u.left)
    (hb : b ≫ yoneda.map (fst U X).left = q ≫ yoneda.map (g • u).left)
    (hx : a ≫ yoneda.map (snd U X).left = x) (hy : b ≫ yoneda.map (snd U X).left = y)
    (l : A ⟶ D) (hl : l ≫ b ≫ yoneda.map cover.left = a ≫ yoneda.map cover.left)
    (σ σ' : yoneda.obj W ⟶ A) (ξ : yoneda.obj W ⟶ D)
    (hσ : σ ≫ p = 𝟙 _) (hσ' : σ' ≫ p = 𝟙 _) (hξ : ξ ≫ q = 𝟙 _)
    (htr : σ' ≫ l = ξ)
    (hact : ∀ z : Over.mk k ⟶ X, σ ≫ x = yoneda.map z.left →
      ξ ≫ y = yoneda.map (g • z).left) :
    σ' ≫ x = σ ≫ x := by
  let j := yoneda.preimage (σ ≫ a)
  let j' := yoneda.preimage (σ' ≫ a)
  let t := yoneda.preimage (ξ ≫ b)
  have hu : j ≫ (fst U X).left = u.left := by
    apply yoneda.map_injective
    simp only [j, yoneda.map_comp, yoneda.map_preimage, Category.assoc, ha,
      ← Category.assoc σ p, hσ, Category.id_comp]
  have hu' : j' ≫ (fst U X).left = u.left := by
    apply yoneda.map_injective
    simp only [j', yoneda.map_comp, yoneda.map_preimage, Category.assoc, ha,
      ← Category.assoc σ' p, hσ', Category.id_comp]
  have ht : t ≫ (fst U X).left = (g • u).left := by
    apply yoneda.map_injective
    simp only [t, yoneda.map_comp, yoneda.map_preimage, Category.assoc, hb,
      ← Category.assoc ξ q, hξ, Category.id_comp]
  have he : t ≫ cover.left = j' ≫ cover.left := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp]
    simp only [t, j', yoneda.map_preimage, Category.assoc, ← htr, hl]
  have over (w : W ⟶ (U ⊗ X).left) (hw : w ≫ (fst U X).left = u.left) :
      (w ≫ (snd U X).left) ≫ X.hom = k := by
    rw [Category.assoc, Over.w, ← (fst U X).w, ← Category.assoc, hw]
    exact u.w
  let z : Over.mk k ⟶ X := Over.homMk _ (over j hu)
  let z' : Over.mk k ⟶ X := Over.homMk _ (over j' hu')
  have hz : σ ≫ x = yoneda.map z.left := by
    change _ = yoneda.map (j ≫ _)
    simp only [j, yoneda.map_comp, yoneda.map_preimage, Category.assoc, hx]
  have hz' : σ' ≫ x = yoneda.map z'.left := by
    change _ = yoneda.map (j' ≫ _)
    simp only [j', yoneda.map_comp, yoneda.map_preimage, Category.assoc, hx]
  have ee := associatedChartPointTransport h g u z' j' t hu' rfl ht he
  have ez : g • z' = g • z := by
    ext
    apply yoneda.map_injective
    rw [← ee, ← hact z hz]
    simp only [t, yoneda.map_comp, yoneda.map_preimage, Category.assoc, hy]
  have eq := congrArg (g⁻¹ • ·) ez
  rw [inv_smul_smul, inv_smul_smul] at eq
  rw [hz', hz, eq]

end HodgeAtoms
