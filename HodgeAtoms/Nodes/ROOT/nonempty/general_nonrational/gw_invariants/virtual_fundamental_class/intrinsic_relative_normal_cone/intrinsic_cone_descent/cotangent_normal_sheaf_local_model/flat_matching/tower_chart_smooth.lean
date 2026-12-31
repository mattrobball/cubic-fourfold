module
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.smooth_projection

public section
open CategoryTheory DerivedCategory
namespace HodgeAtoms.Stack

/-- An isomorphism to a single object presents a nonpositive cochain complex by a projection compatible with a given comparison. -/
theorem chartTower_smooth
    {E : Type*} [Category* E] [Abelian E] [HasDerivedCategory E]
    {X : CochainComplex E ℤ} [X.IsStrictlyLE 0] {N : E} {P : DerivedCategory E}
    (j : P ≅ Q.obj X) (s : P ≅ (singleFunctor E 0).obj N) :
    (Q.obj X).IsGE 0 ∧ ∃ p : X ⟶ (CochainComplex.singleFunctor _ 0).obj N,
      QuasiIso p ∧ j.hom ≫ Q.map p = s.hom := by
  let e := j.symm ≪≫ s
  obtain ⟨p, hq, hp⟩ := exists_smoothCochainProjection e
  refine ⟨DerivedCategory.TStructure.t.isGE_of_iso e.symm 0, p, hq, ?_⟩
  change Q.map p ≫ 𝟙 _ = e.hom at hp
  rw [Category.comp_id] at hp
  rw [hp]
  exact j.hom_inv_id_assoc _

/-- The counit and projected tower augmentation give the comparison square for the ordinary differential. -/
theorem towerProjection_test
    {A B : Type*} [Category* A] [Category* B] (F : A ⥤ B)
    {X Y Z : A} {U V W T : B} (e : U ≅ F.obj X)
    (b : X ⟶ Y) [IsIso b] (a : Y ⟶ Z)
    (ζ : F.obj Y ⟶ V) [IsIso ζ] (p : V ⟶ T) (c : F.obj Z ⟶ W)
    (ψ : W ⟶ T) (q : U ⟶ T)
    (hp : ((e ≪≫ F.mapIso (asIso b)) ≪≫ asIso ζ).hom ≫ p = q)
    (h : F.map a ≫ c ≫ ψ = ζ ≫ p) :
    e.hom ≫ F.map (b ≫ a) ≫ c ≫ ψ = q := by
  rw [F.map_comp, Category.assoc, h]
  simpa only [Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc] using hp

end HodgeAtoms.Stack
