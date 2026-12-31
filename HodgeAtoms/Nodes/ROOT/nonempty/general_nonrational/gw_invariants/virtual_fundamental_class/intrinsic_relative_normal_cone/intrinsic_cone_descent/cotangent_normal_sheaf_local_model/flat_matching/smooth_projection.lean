module

public import StacksFrontier.AlgebraicGeometry.TopDegreeBaseChange.TopSingleProjection
import StacksFrontier.Algebra.Homology.DerivedCategory.HomEqualDegree

public section
open CategoryTheory DerivedCategory Stacks.TopSingleProjection

namespace HodgeAtoms.Stack

universe w

/-- Realize the smooth comparison by a chain projection from the polynomial model.
Its component in degree zero is the top projection followed by the induced map. -/
theorem exists_smoothCochainProjection {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {X : CochainComplex E ℤ} [X.IsStrictlyLE 0] {G : E}
    (e : Q.obj X ≅ (singleFunctor E 0).obj G) :
    ∃ p : X ⟶ (CochainComplex.singleFunctor E 0).obj G,
      QuasiIso p ∧ Q.map p ≫ (singleFunctorIsoCompQ E 0).inv.app G = e.hom := by
  let g : X.homology 0 ⟶ G := (homologyFunctorFactors E 0).inv.app X ≫
    (DerivedCategory.homologyFunctor E 0).map e.hom ≫
    (singleFunctorCompHomologyFunctorIso E 0).hom.app G
  let p := toSingleTop X 0 ≫ (HomologicalComplex.single E (ComplexShape.up ℤ) 0).map g
  have h : QToSingle p = e.hom := by
    have : (Q.obj X).IsLE 0 := (isLE_Q_obj_iff X 0).mpr inferInstance
    apply Stacks.DerivedCategory.eq_of_isLE_of_isGE_of_homologyFunctor_map_eq 0
    apply (cancel_mono ((singleFunctorCompHomologyFunctorIso E 0).hom.app G)).mp
    refine (homologyMap_QToSingle_comp (toSingleTop X 0) g).trans ?_
    rw [← Category.assoc (HomologicalComplex.homologyMap _ _),
      homologyMap_toSingleTop, Category.id_comp]
    unfold g
    rw [Iso.hom_inv_id_app_assoc]
  have h' : IsIso (Q.map p) := by
    change IsIso (QToSingle p)
    rw [h]
    infer_instance
  exact ⟨p, (isIso_Q_map_iff_quasiIso E p).mp h', (Category.comp_id (Q.map p)).trans h⟩

end HodgeAtoms.Stack
