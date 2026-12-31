module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.smooth_ambient_cone_quotient_equivalence.atlas_square

public section

open CategoryTheory Limits

namespace HodgeAtoms.Stack.SmoothAmbientConeQuotient

/-- A map of pullback objects with fixed projections determines the middle
isomorphism when both projection categories are thin and the outside
identifications agree after transport. -/
theorem heq_of_pullback_map {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {F : A ⥤ C} {G : B ⥤ C} {a a' : A} {b b' : B}
    {X X' Y Y' Z Z' : C} (f : X ≅ Y) (g : X' ≅ Y')
    (i : G.obj b ≅ Z) (j : G.obj b' ≅ Z')
    (ha : a = a') (hb : b = b')
    (p : F.obj a = X) (p' : F.obj a' = X')
    (q : Y = Z) (q' : Y' = Z') (r : Z = Z')
    (hi : i.inv ≫ eqToHom (congrArg G.obj hb) ≫ j.hom = eqToHom r)
    (fa : ∀ u v : a ⟶ a', u = v) (fb : ∀ u v : b ⟶ b', u = v)
    (φ : (⟨a, b, eqToIso p ≪≫ f ≪≫ eqToIso q ≪≫ i.symm⟩ : CategoricalPullback F G) ⟶
      (⟨a', b', eqToIso p' ≪≫ g ≪≫ eqToIso q' ≪≫ j.symm⟩ : CategoricalPullback F G)) :
    HEq f.hom g.hom := by
  have h := φ.w
  have hf : φ.fst = eqToHom ha := fa _ _
  have hg : φ.snd = eqToHom hb := fb _ _
  rw [hf, hg, eqToHom_map, eqToHom_map] at h
  exact heq_of_atlas_square f.hom g.hom i j (congrArg F.obj ha) (congrArg G.obj hb)
    p p' q q' r hi h

end HodgeAtoms.Stack.SmoothAmbientConeQuotient
