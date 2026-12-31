module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_mate_of_zariski
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_base_change_comparison_of_cell.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance] _root_.Child1
set_option backward.isDefEq.respectTransparency false

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)

/-- A commutative scheme square satisfying lifted Zariski base change also
satisfies étale base change for the corresponding cell of scheme stacks. -/
theorem schemeCell_isIso_of_liftedZariski
    {X S Y T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (p : Y ⟶ X) (q : Y ⟶ T)
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact q] [QuasiSeparated q]
    (w : p ≫ f = q ≫ g)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Y).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap p).vcomp (schemeStackMap f)) ((schemeStackMap q).vcomp (schemeStackMap g)))
    (h : ∀ K, (∀ i : ℤ, SheafOfModules.isQuasicoherent
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)
        ((DerivedCategory.homologyFunctor _ i).obj K)) →
      IsIso ((mateEquiv
        (derivedPullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).derivedAdj
        (derivedPullbackDirectImageAdjunction _ _
          (zariskiLiftedRingedToposMorphism.{u, u + 1} q)).derivedAdj
        ((liftedZariskiTriangle q g _ rfl).symm ≪≫ liftedZariskiTriangle p f _ w).hom).app K))
    (M : DerivedCategory (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack X).toSchPseudofunctor))))
    (hM : ∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj M).IsQuasicoherent) :
    IsIso ((dmDerivedBaseChangeComparisonOfCell (schemeStackMap f) (schemeStackMap g)
      (schemeStackMap p) (schemeStackMap q) cell DM[X] DM[S] DM[Y] DM[T]
      (dmDerivedPullbackCompIso (schemeStackMap g) (schemeStackMap q) DM[S] DM[T] DM[Y])
      (dmDerivedPullbackCompIso (schemeStackMap f) (schemeStackMap p) DM[S] DM[X] DM[Y])).app M) := by
  rw [dmDerivedBaseChangeComparisonOfCell_eq]
  refine etaleMate_isIso_of_zariski f g p q
    ((liftedZariskiTriangle q g _ rfl).symm ≪≫ liftedZariskiTriangle p f _ w).hom _ ?_ h M hM
  intro K
  let : Category (StackInGroupoids.Hom (schemeStack Y) (schemeStack S)) :=
    Pseudofunctor.StrongTrans.homCategory
  let δ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack Y).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap q).vcomp (schemeStackMap g)) (schemeStackMap (q ≫ g)) :=
    eqToIso (schemeStackMap_comp_eq q g).symm
  have ha := liftedZariskiTriangle_inv_app q g _ rfl δ K
  have hb := liftedZariskiTriangle_inv_app p f _ w (cell ≪≫ δ) K
  obtain ⟨-, -, -, -, -, -, -, comp⟩ :=
    dmEtaleDerivedPullbackCoherence.{u}.choose_spec.choose_spec
  rw [dmEtaleDerivedTriangleComparison_eq, comp] at ha
  rw [dmEtaleDerivedTriangleComparison_eq, comp, dmEtaleDerivedPullbackVerticalComposition] at hb
  let V := ringedToposTotalLeftPullback _ _ (etaleZariskiRingedToposMorphism Y)
  apply (cancel_mono (V.map ((liftedZariskiTriangle p f _ w).inv.app K))).mp
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, V,
    Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app, Category.comp_id]
  rw [← ha, ← hb]
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.hom_inv_id_app_assoc, Iso.inv_hom_id_app_assoc]

end HodgeAtoms.SchemeEtaleZariski
