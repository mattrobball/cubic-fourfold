module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.NormalChartTransitivityData
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.transitivityLift.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.conormalTruncation.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isTwoTermConormalTriangleWith
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison
import StacksFrontier.Algebra.Homology.DerivedCategory.MapDerivedCategoryHomology
import StacksFrontier.AlgebraicGeometry.Duality.KoszulHighDegreeOrthogonality
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.GlobalSectionsAlongIsomorphism

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open DerivedCategory (homologyFunctor)
open HomologicalComplex

namespace HodgeAtoms.Stack

universe w w'

variable {E : Type*} [Category* E] [Abelian E]

/-- A chain map from a single object which is invertible in the supporting
degree receives every chain map from a single object in that degree. -/
theorem factor_from_single_of_isIso {A B : E} {K : CochainComplex E ℤ} (n : ℤ)
    (j : (single E (.up ℤ) n).obj B ⟶ K) (hj : IsIso (j.f n))
    (f : (single E (.up ℤ) n).obj A ⟶ K) :
    ∃ g : A ⟶ B, (single E (.up ℤ) n).map g ≫ j = f := by
  refine ⟨(singleObjXSelf (.up ℤ) n A).inv ≫ f.f n ≫ inv (j.f n) ≫
    (singleObjXSelf (.up ℤ) n B).hom, ?_⟩
  apply from_single_hom_ext
  rw [comp_f, single_map_f_self]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, IsIso.inv_hom_id, Category.comp_id]

variable [HasDerivedCategory.{w} E]

/-- A conormal comparison lifts all chain maps out of degree zero, even
when the single object differs from the degree-zero term of the double. -/
theorem isConormalTransitivityComparison.lift_single {M G : E} {d : M ⟶ G}
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : LU ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G}
    {conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧}
    {μ : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))}
    (h : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
      smoothIso conormalTruncIso μ) {A : E}
    (f : (CochainComplex.singleFunctor E 0).obj A ⟶
      (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) :
    ∃ u : DerivedCategory.Q.obj ((CochainComplex.singleFunctor E 0).obj A) ⟶ LU,
      u ≫ μ = DerivedCategory.Q.map f := by
  obtain ⟨⟨X, Y, Z, i, p, k⟩, -, hx, hy, hz, ht, h₁, -⟩ := h
  dsimp only at hx hy hz
  subst X Y Z
  obtain ⟨j, hj, hi⟩ := ht.2.1
  have hj' : IsIso (j.f 0) := by
    rw [hj]
    let e := singleObjXSelf (.up ℤ) 0 G ≪≫
      (doubleXIso₁ d (show (ComplexShape.up ℤ).Rel (-1) 0 from rfl) (by decide)).symm
    exact inferInstanceAs (IsIso e.hom)
  obtain ⟨g, hg⟩ := factor_from_single_of_isIso 0 j hj' f
  simp only [eqToIso_refl, Iso.refl_hom, Iso.refl_inv, Category.id_comp,
    Category.comp_id] at hi
  change i = (DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G ≫ DerivedCategory.Q.map j at hi
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h₁
  rw [hi] at h₁
  refine ⟨DerivedCategory.Q.map ((single E (.up ℤ) 0).map g) ≫
    (DerivedCategory.singleFunctorIsoCompQ E 0).inv.app G ≫ smoothIso.inv ≫
      ambientMap ≫ etaleIso.inv, ?_⟩
  rw [← hg, Functor.map_comp]
  simp only [Category.assoc, h₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id_app_assoc]

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory.{w'} D]

/-- An equivalence of abelian categories detects transitivity data for a given
map, allowing a chain isomorphism between the transported double and the
double of the transported differential. -/
theorem NormalChartTransitivityData.exists_of_equivalence
    (F : E ⥤ D) [F.Additive] [F.IsEquivalence]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    {M G : E} (d : M ⟶ G) {L : DerivedCategory.{w} E}
    (μ : L ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)))
    (e : (F.mapHomologicalComplex (.up ℤ)).obj
        ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d)) ≅
      (cochainDoubleFunctor D (-1)).obj (Arrow.mk (F.map d)))
    (chart : NormalChartTransitivityData (F.map d) (F.mapDerivedCategory.obj L))
    (hc : chart.conormalMap = F.mapDerivedCategory.map μ ≫
      (F.mapDerivedCategoryFactors.app _ ≪≫ DerivedCategory.Q.mapIso e).hom) :
    ∃ data : NormalChartTransitivityData d L, data.conormalMap = μ := by
  let K := (cochainDoubleFunctor E (-1)).obj (Arrow.mk d)
  let a := F.mapDerivedCategoryFactors.app K ≪≫ DerivedCategory.Q.mapIso e
  have H := chart.transitivityComparison
  rw [hc] at H
  obtain ⟨b, hb⟩ := H.exists_truncation_iso
  have : F.mapDerivedCategory.IsEquivalence :=
    Stacks.DerivedFunctor.isEquivalence_mapDerivedCategory F
  apply NormalChartTransitivityData.exists_of_lift d μ
  · intro i hi
    have h : IsIso ((homologyFunctor D i).map (F.mapDerivedCategory.map μ ≫ a.hom)) := by
      rw [show F.mapDerivedCategory.map μ ≫ a.hom = _ from hb, Functor.map_comp]
      have := Stacks.DerivedTruncation.isIso_homologyMap_truncGEπ
        (F.mapDerivedCategory.obj L) (-1) i hi
      infer_instance
    rw [Functor.map_comp, isIso_comp_right_iff,
      Stacks.CategoryTheory.Functor.isIso_homologyFunctor_map_mapDerivedCategory_map_iff] at h
    exact isIso_of_reflects_iso _ F
  · intro j _
    let S := (CochainComplex.singleFunctor E 0).obj G
    let s := (singleMapHomologicalComplex F (.up ℤ) 0).app G
    let y := (F.mapHomologicalComplex (.up ℤ)).map j ≫ e.hom
    obtain ⟨v, hv⟩ := H.lift_single (s.inv ≫ y)
    let r := F.mapDerivedCategoryFactors.hom.app S ≫ DerivedCategory.Q.map s.hom ≫ v
    refine ⟨F.mapDerivedCategory.preimage
      (F.mapDerivedCategory.map ((DerivedCategory.singleFunctorIsoCompQ E 0).hom.app G) ≫ r), ?_⟩
    apply F.mapDerivedCategory.map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_comp, Category.assoc]
    apply congrArg (_ ≫ ·)
    apply (cancel_mono a.hom).mp
    rw [Category.assoc]
    change (_ ≫ _ ≫ v) ≫ (F.mapDerivedCategory.map μ ≫ a.hom) = _
    rw [Category.assoc, Category.assoc, show v ≫ (F.mapDerivedCategory.map μ ≫ a.hom) =
      DerivedCategory.Q.map (s.inv ≫ y) from hv, ← Functor.map_comp, s.hom_inv_id_assoc]
    change _ = F.mapDerivedCategory.map (DerivedCategory.Q.map j) ≫
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map e.hom
    rw [F.mapDerivedCategoryFactors_hom_naturality_assoc, ← Functor.map_comp]

end HodgeAtoms.Stack
