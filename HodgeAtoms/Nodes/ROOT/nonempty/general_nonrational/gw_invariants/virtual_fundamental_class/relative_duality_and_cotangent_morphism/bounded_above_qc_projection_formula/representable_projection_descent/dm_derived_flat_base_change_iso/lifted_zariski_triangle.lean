module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_derived_pullback_comparison_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.SchemeEtaleZariski

universe u

set_option backward.isDefEq.respectTransparency false

local notation "DM[" X "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
local notation "L[" m "]" => ringedToposTotalLeftPullback _ _ m
local notation "c[" f "]" => schemeEtaleZariskiDerivedPullbackComparison f

/-- Pullback along a specified composite on the lifted Zariski sites,
compared with pullback in two stages. -/
def liftedZariskiTriangle {X Y S : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ S) (r : X ⟶ S) (hr : a ≫ b = r) :
    L[(zariskiLiftedRingedToposMorphism.{u, u + 1} r)] ≅ L[(zariskiLiftedRingedToposMorphism.{u, u + 1} b)] ⋙ L[(zariskiLiftedRingedToposMorphism.{u, u + 1} a)] := by
  subst r
  let bZ := zariskiLiftedRingedToposMorphism.{u, u + 1} b
  let aZ := zariskiLiftedRingedToposMorphism.{u, u + 1} a
  let abZ := zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b)
  letI : (modulePullback _ _ bZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose
  letI : (modulePullback _ _ aZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose
  letI : (modulePullback _ _ abZ).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose
  letI : (modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ bZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ bZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ aZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ aZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ abZ).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ abZ).choose_spec.2
  letI : Functor.HasLeftDerivedFunctor
      ((modulePullback _ _ (RingedToposMorphism.comp bZ aZ)).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) :=
    (modulePullback_preserves_kflat_and_quasi_iso _ _ (RingedToposMorphism.comp bZ aZ)).choose_spec.2
  exact totalPullbackTwoMorphismComparison.{u + 1}
      (zariskiLiftedRingedToposMorphism_comp_iso_nonempty a b).some ≪≫
    totalPullbackCompositionComparison.{u + 1} bZ aZ

/-- The inverse topology comparisons intertwine the two triangle maps. -/
theorem liftedZariskiTriangle_inv_app {X Y S : Scheme.{u}}
    (a : X ⟶ Y) (b : Y ⟶ S) (r : X ⟶ S) (hr : a ≫ b = r)
    (δ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      ((schemeStackMap a).vcomp (schemeStackMap b)) (schemeStackMap r)) :
    ∀ K, (dmEtaleDerivedTriangleComparison (schemeStackMap b) (schemeStackMap a)
      (schemeStackMap r) δ DM[Y] DM[S] DM[X]).hom.app
        (L[etaleZariskiRingedToposMorphism S].obj K) ≫ c[r].inv.app K =
      L[inducedEtaleRingedToposMorphism (schemeStackMap a) DM[Y] DM[X]].map
        (c[b].inv.app K) ≫ c[a].inv.app (L[(zariskiLiftedRingedToposMorphism.{u, u + 1} b)].obj K) ≫
        L[etaleZariskiRingedToposMorphism X].map ((liftedZariskiTriangle a b r hr).inv.app K) := by
  subst r
  have hδ : δ = @eqToIso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack X).toSchPseudofunctor) (G := (schemeStack S).toSchPseudofunctor))
      _ _ (schemeStackMap_comp_eq a b).symm := by
    ext t x
    exact Discrete.hom_eq
  subst δ
  intro K
  have e := schemeEtaleZariskiDerivedPullbackComparison_comp a b
    (zariskiLiftedRingedToposMorphism_comp_iso_nonempty a b).some
  have h := congrArg (fun i => i.inv.app K) e
  simp only [Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Functor.comp_obj,
    Category.id_comp, Category.assoc] at h
  exact h

end HodgeAtoms.SchemeEtaleZariski
