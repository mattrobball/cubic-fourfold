module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.integral_ulift
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.FundamentalClass
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.projection
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison.ulift_int_homology_iso_eq_map_iso

public section

open CategoryTheory AlgebraicTopology.Singular

/-- The comparison isomorphisms commute with the projection to relative homology. -/
@[blueprint "proper_degree_integral_projection"]
theorem proper_degree_integral_projection (P : TopPair.{0}) (n : ℕ) :
    (TauCeti.uliftIntHomologyIso P.fst n).hom ≫ relativeHomologyProjection ℤ P n =
      P.singularHomologyπ (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≫
        (HodgeAtoms.relativeHomologyULiftIntegralIso P n).hom := by
  rw [HodgeAtoms.uliftIntHomologyIso_eq_mapIso]
  let c := HodgeAtoms.relativeHomologyTauCetiIso ℤ P n
  let u := (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ).toModuleIso
  let a : (TopCat.toSSet.obj P.fst).homology (ModuleCat.of ℤ (ULift.{0} ℤ)) n ≅
      Homology ℤ P.fst n :=
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) n).mapIso u).app P.fst
  let R := ModuleCat.of ℤ (ULift.{0} ℤ)
  let S := ModuleCat.of ℤ ℤ
  let F := TopPair.singularChainComplexFunctor (ModuleCat.{0} ℤ)
  let eR : (F.obj R).obj P ≅ P.singularChainComplex R :=
    eqToIso (TopPair.singularChainComplexFunctor_obj_obj P R)
  let eS : (F.obj S).obj P ≅ P.singularChainComplex S :=
    eqToIso (TopPair.singularChainComplexFunctor_obj_obj P S)
  let d : P.singularChainComplex R ≅ P.singularChainComplex S :=
    eR.symm ≪≫ (F.mapIso u).app P ≪≫ eS
  let J : P.singularHomology R n ≅ P.singularHomology S n :=
    (HomologicalComplex.homologyFunctor _ _ n).mapIso d
  have hJ : (HodgeAtoms.relativeHomologyULiftIntegralIso P n).hom = J.hom ≫ c.inv := rfl
  let v : P.singularChainComplex R ⟶ P.singularChainComplex S :=
    ((SSetPair.chainComplexFunctor (ModuleCat.{0} ℤ)).map u.hom).app (TopPair.toSSetPair.obj P)
  have hv : (F.map u.hom).app P = eR.hom ≫ v ≫ eS.inv :=
    TopPair.singularChainComplexFunctor_map_app P u.hom
  have hd : d.hom = v := by
    change eR.inv ≫ (F.map u.hom).app P ≫ eS.hom = v
    rw [hv]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  have hπ : a.hom ≫ P.singularHomologyπ S n = P.singularHomologyπ R n ≫ J.hom := by
    have h := (TopPair.singularChainComplexπ_coefficient_naturality P u.hom).trans
      (congrArg (fun g => P.singularChainComplexπ R ≫ g) hd.symm)
    have hh := congrArg (fun g => HomologicalComplex.homologyMap g n) h
    exact (HomologicalComplex.homologyMap_comp _ _ n).symm.trans
      (hh.trans (HomologicalComplex.homologyMap_comp _ _ n))
  have hproj : relativeHomologyProjection ℤ P n ≫ c.hom = P.singularHomologyπ S n :=
    HodgeAtoms.relativeHomologyProjection_comp_relativeHomologyTauCetiIso ℤ P n
  have hstart : (a.hom ≫ relativeHomologyProjection ℤ P n) ≫ c.hom =
      a.hom ≫ P.singularHomologyπ S n :=
    (Category.assoc a.hom _ _).trans
      (congrArg (fun (g : Homology ℤ P.fst n ⟶ P.singularHomology S n) => a.hom ≫ g) hproj)
  have hcomp : (HodgeAtoms.relativeHomologyULiftIntegralIso P n).hom ≫ c.hom = J.hom := by
    rw [hJ, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hend : (P.singularHomologyπ R n ≫ (HodgeAtoms.relativeHomologyULiftIntegralIso P n).hom)
      ≫ c.hom = P.singularHomologyπ R n ≫ J.hom :=
    (Category.assoc _ _ _).trans (congrArg (fun g => P.singularHomologyπ R n ≫ g) hcomp)
  exact (cancel_mono c.hom).mp (hstart.trans (hπ.trans hend.symm))
