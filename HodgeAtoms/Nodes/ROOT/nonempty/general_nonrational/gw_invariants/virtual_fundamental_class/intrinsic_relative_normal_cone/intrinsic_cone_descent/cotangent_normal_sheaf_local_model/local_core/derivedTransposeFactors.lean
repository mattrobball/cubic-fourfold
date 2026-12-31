module

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.lift.double_nat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.cochain_double_choose_eq

public section

open CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The restriction of a two-term presentation after a transpose is represented
by its cochain map through any isomorphic additive functor. -/
theorem derivedTransposeFactors
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F O : C ⥤ D) [F.Additive] [O.Additive] [PreservesFiniteLimits O] [PreservesFiniteColimits O]
    (e : F ≅ O) (n : ℤ) {a : Arrow C} {b : Arrow D}
    (t : b ⟶ O.mapArrow.obj a) (t' : b ⟶ F.mapArrow.obj a)
    (hl : t'.left ≫ e.hom.app a.left = t.left)
    (hr : t'.right ≫ e.hom.app a.right = t.right) :
    let d := cochainDoubleFunctor D n
    let Q := DerivedCategory.Q (C := D)
    let X := (cochainDoubleFunctor C n).obj a
    (Q.map (d.map t) ≫ (derivedTwoTermRestrictionIso O n (Iso.refl (O.mapArrow.obj a))).hom) ≫
        O.mapDerivedCategoryFactors.hom.app X =
      Q.map (d.map t' ≫ (cochainDoubleFunctorMapComplexIso F n).hom.app a) ≫
        Q.map ((NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)).hom.app X) := by
  intro d Q X
  let p : F.mapArrow.obj a ⟶ O.mapArrow.obj a :=
    ⟨e.hom.app a.left, e.hom.app a.right, (e.hom.naturality a.hom).symm⟩
  have ht : t' ≫ p = t := Arrow.hom_ext _ _ hl hr
  dsimp only [X, Q, d]
  rw [derivedTwoTermRestrictionIso_hom_eq]
  simp only [Iso.trans_hom, CategoryTheory.Functor.mapIso_hom, Iso.refl_hom,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.app_hom, Category.assoc,
    Iso.inv_hom_id_app]
  erw [Category.comp_id, ← DerivedCategory.Q.map_comp, ← DerivedCategory.Q.map_comp, natIso_mapHomologicalComplex_cochainDouble_expand,
    Category.assoc, Iso.hom_inv_id_app_assoc, ← Category.assoc, ← (cochainDoubleFunctor D n).map_comp, ht]

end HodgeAtoms.Stack
