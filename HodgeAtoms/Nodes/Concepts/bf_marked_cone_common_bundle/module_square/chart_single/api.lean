module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.single_exact
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.pullback_top_homology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api
public section
open CategoryTheory Limits DerivedCategory
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
universe u v
variable {A B C : Type v} [Category.{u} A] [Category.{u} B] [Category.{u} C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory.{u} A] [HasDerivedCategory.{u} B] [HasDerivedCategory.{u} C]
  (P : A ⥤ B) (F : A ⥤ C) (G : B ⥤ C)
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

local notation "D[" F "]" => Functor.mapDerivedCategory F
local notation "QF[" F "]" => Functor.mapDerivedCategoryFactors F
local notation "C[" F "]" => Functor.mapHomologicalComplex F (ComplexShape.up ℤ)
open HomologicalComplex

omit [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [PreservesFiniteLimits P] [PreservesFiniteColimits P]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- The termwise comparison of a functor with a composite on single complexes. -/
theorem markedChartCochainSingle (d : F ≅ P ⋙ G) (n : ℤ) (X : A) :
    let c := ComplexShape.up ℤ
    (Functor.mapHomologicalComplexCompIso d.symm c).inv.app ((single _ c n).obj X) ≫
      (C[G]).map ((singleMapHomologicalComplex P c n).hom.app X) ≫
      (singleMapHomologicalComplex G c n).hom.app (P.obj X) =
    (singleMapHomologicalComplex F c n).hom.app X ≫ (single _ c n).map (d.hom.app X) := by
  intro c
  apply HomologicalComplex.to_single_hom_ext
  simp only [comp_f, Functor.mapHomologicalComplexCompIso_inv_app_f, Iso.symm_inv,
    Functor.mapHomologicalComplex_map_f, singleMapHomologicalComplex_hom_app_self,
    single_map_f_self, Functor.map_comp, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← G.map_comp_assoc (singleObjXSelf c n (P.obj X)).inv, Iso.inv_hom_id,
    G.map_id, Category.id_comp]
  exact (d.hom.naturality_assoc (singleObjXSelf c n X).hom _).symm

/-- A derived chart comparison normalized on cochains agrees with the
ordinary comparison on modules in any one degree. -/
theorem markedChartSingle (d : F ≅ P ⋙ G) (t : D[F] ≅ D[P] ⋙ D[G])
    (ht : ∀ X, t.hom.app (Q.obj X) ≫ (D[G]).map ((QF[P]).hom.app X) ≫
        (QF[G]).hom.app ((C[P]).obj X) =
      (QF[F]).hom.app X ≫ Q.map ((Functor.mapHomologicalComplexCompIso d.symm
        (ComplexShape.up ℤ)).inv.app X)) (n : ℤ) (X : A) :
    t.hom.app ((DerivedCategory.singleFunctor _ n).obj X) ≫
      (D[G]).map ((P.mapDerivedCategorySingleFunctor n).hom.app X) ≫
        (G.mapDerivedCategorySingleFunctor n).hom.app (P.obj X) =
      (F.mapDerivedCategorySingleFunctor n).hom.app X ≫
        (DerivedCategory.singleFunctor _ n).map (d.hom.app X) := by
  let c := ComplexShape.up ℤ
  let Y := (single A c n).obj X
  let p := (singleMapHomologicalComplex P c n).hom.app X
  let g := (singleMapHomologicalComplex G c n).hom.app (P.obj X)
  let f := (singleMapHomologicalComplex F c n).hom.app X
  have hn := (QF[G]).hom.naturality p
  simp only [Functor.comp_map] at hn
  rw [mapDerivedCategorySingle_hom_eq_factors, mapDerivedCategorySingle_hom_eq_factors,
    mapDerivedCategorySingle_hom_eq_factors]
  change t.hom.app (Q.obj Y) ≫ (D[G]).map ((QF[P]).hom.app Y ≫ Q.map p) ≫
    (QF[G]).hom.app ((single _ c n).obj (P.obj X)) ≫ Q.map g =
      ((QF[F]).hom.app Y ≫ Q.map f) ≫ Q.map ((single _ c n).map (d.hom.app X))
  rw [Functor.map_comp, Category.assoc, reassoc_of% hn, reassoc_of% ht]
  simp only [Category.assoc, ← Q.map_comp]
  rw [markedChartCochainSingle P F G d n X]

end HodgeAtoms.Stack

open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)
universe w

namespace HodgeAtoms.Stack

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}
variable [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]

variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]

/-- The normalized exact model of a ringed pullback has the canonical
comparison on a single module. -/
theorem markedExactRingedSingle
    (h : RingedToposMorphism R S)
    [(modulePullback R S h).Additive]
    (P : SheafOfModules.{w} (ringCatSheaf R) ⥤ SheafOfModules.{w} (ringCatSheaf S))
    [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    (β : modulePullback R S h ≅ P) (k : ringedToposTotalLeftPullback R S h ≅ P.mapDerivedCategory)
    (hk : ∀ X, k.hom.app (Q.obj X) = (ringedToposPullbackCochainComparison R S h).app X ≫
      Q.map ((NatTrans.mapHomologicalComplex β.hom (.up ℤ)).app X) ≫
        P.mapDerivedCategoryFactors.inv.app X) (n : ℤ) (X : SheafOfModules.{w} (ringCatSheaf R)) :
    k.hom.app ((DerivedCategory.singleFunctor _ n).obj X) ≫
      (P.mapDerivedCategorySingleFunctor n).hom.app X =
    ringedToposSinglePullbackComparison h n X ≫
      (DerivedCategory.singleFunctor _ n).map (β.hom.app X) := by
  have H := derivedSingleCochainComparison_iso (modulePullback R S h) P
    (ringedToposTotalLeftPullback R S h) P.mapDerivedCategory
    (ringedToposPullbackCochainComparison R S h) P.mapDerivedCategoryFactors.hom
    k.hom β (fun Y => by
      have he := hk Y
      rw [← Category.assoc] at he
      exact (P.mapDerivedCategoryFactors.app Y).eq_comp_inv.mp he) n X
  rw [mapDerivedCategorySingle_hom_eq_factors]
  rw [derivedSingleCochainComparison_eq_public] at H
  exact H

end HodgeAtoms.Stack
