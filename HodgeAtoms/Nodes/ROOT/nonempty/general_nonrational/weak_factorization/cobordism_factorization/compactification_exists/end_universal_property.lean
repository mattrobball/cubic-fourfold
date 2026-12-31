module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.end_limit_point

/-!
# The universal property of a contracted end
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)

/-- Let a group `G` act on a scheme `Z` over a field, let `j : G ⟶ A` have dense range and let
`z : 1 ⟶ A` be a point. Let `D` be an invariant open of `Z` on which the action extends to a map
`c : A × D ⟶ Z` whose restriction to `z` is a map `l : D ⟶ X` followed by a map `e : X ⟶ Z` with
image in `D`. Then a map `f : T ⟶ Z` has image in `D` exactly when its orbit map extends to
`A × T` with restriction to `z` factoring through `e`. -/
theorem range_subset_iff_exists_extension {G A X Z : Over 𝐒} [GrpObj G] [ModObj G Z]
    (e : X ⟶ Z) (D : Z.left.Opens)
    (hD : (ModObj.smul (M := G) (X := Z)).left ⁻¹ᵁ D ≤ (snd G Z).left ⁻¹ᵁ D)
    (he : Set.range e.left ⊆ (D : Set Z.left))
    (j : G ⟶ A) (hj : DenseRange j.left) (z : 𝟙_ (Over 𝐒) ⟶ A)
    (c : A ⊗ Over.mk (D.ι ≫ Z.hom) ⟶ Z) (l : Over.mk (D.ι ≫ Z.hom) ⟶ X)
    (hc : j ▷ Over.mk (D.ι ≫ Z.hom) ≫ c =
      G ◁ (Over.homMk D.ι rfl : Over.mk (D.ι ≫ Z.hom) ⟶ Z) ≫ ModObj.smul (M := G) (X := Z))
    (h0 : ((λ_ (Over.mk (D.ι ≫ Z.hom))).inv ≫ z ▷ Over.mk (D.ι ≫ Z.hom)) ≫ c = l ≫ e)
    {T : Over 𝐒} (f : T ⟶ Z) :
    Set.range f.left ⊆ Set.range D.ι ↔
      ∃ (F : A ⊗ T ⟶ Z) (g : T ⟶ X),
        j ▷ T ≫ F = G ◁ f ≫ ModObj.smul (M := G) (X := Z) ∧
        ((λ_ T).inv ≫ z ▷ T) ≫ F = g ≫ e := by
  constructor
  · intro hf
    let f' : T ⟶ Over.mk (D.ι ≫ Z.hom) := Over.homMk (IsOpenImmersion.lift D.ι f.left hf) (by
      change IsOpenImmersion.lift D.ι f.left hf ≫ D.ι ≫ Z.hom = T.hom
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w f])
    have hf' : f' ≫ (Over.homMk D.ι rfl : Over.mk (D.ι ≫ Z.hom) ⟶ Z) = f :=
      Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)
    refine ⟨A ◁ f' ≫ c, f' ≫ l, ?_, ?_⟩
    · rw [← whisker_exchange_assoc, hc, ← whiskerLeft_comp_assoc, hf']
    · rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
        Category.assoc, ← h0, Category.assoc]
  · rintro ⟨F, g, hF, hg⟩
    rw [Scheme.Opens.range_ι]
    refine range_subset_of_limit_subset D hD j hj z f F hF ?_
    rw [hg]
    rintro _ ⟨t, rfl⟩
    exact he ⟨g.left t, rfl⟩

end HodgeAtoms
