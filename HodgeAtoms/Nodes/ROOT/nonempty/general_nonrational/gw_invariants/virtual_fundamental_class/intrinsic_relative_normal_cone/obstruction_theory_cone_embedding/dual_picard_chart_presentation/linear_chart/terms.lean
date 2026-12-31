module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.sigma_module
public import HodgeAtoms.Nodes.«def».chow.refined_gysin_geometry_exists.fully_faithful

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "R(" T ")" =>
  ringCatSheaf (structureSheafCommRing (schemeStack T).toSchPseudofunctor)

/-- An arrow of finite locally free étale modules on each summand is the realization
of the restrictions of a single arrow of vector bundles on the disjoint union. -/
theorem exists_etaleArrow_coproduct {I : Type} (V : I → Scheme.{0})
    (A B : ∀ i, SheafOfModules.{1} R(V i)) (d : ∀ i, A i ⟶ B i)
    (ha : ∀ i, SheafOfModules.isFiniteLocallyFree R(V i) (A i))
    (hb : ∀ i, SheafOfModules.isFiniteLocallyFree R(V i) (B i)) :
    ∃ (M N : FiniteLocallyFreeSheaf (∐ V)) (D : M ⟶ N)
      (a : ∀ i, (normalChartEtaleModule (V i)).obj
        ((Scheme.Modules.pullback (Sigma.ι V i)).obj M.obj) ≅ A i)
      (b : ∀ i, (normalChartEtaleModule (V i)).obj
        ((Scheme.Modules.pullback (Sigma.ι V i)).obj N.obj) ≅ B i),
      ∀ i, (normalChartEtaleModule (V i)).map
        ((Scheme.Modules.pullback (Sigma.ι V i)).map D.hom) ≫ (b i).hom =
          (a i).hom ≫ d i := by
  choose L hL e using fun i => exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree
    (V i) (A i) (ha i)
  choose K hK f using fun i => exists_normalChartEtaleModule_iso_of_isFiniteLocallyFree
    (V i) (B i) (hb i)
  let l := fun i => (e i).some
  let k := fun i => (f i).some
  choose u hu using fun i =>
    (normalChartEtaleModule_map_bijective_of_isFiniteLocallyFree (V i) (hL i) (hK i)).2
      ((l i).hom ≫ d i ≫ (k i).inv)
  let L' : ∀ i, FiniteLocallyFreeSheaf (V i) := fun i => ⟨L i, hL i⟩
  let K' : ∀ i, FiniteLocallyFreeSheaf (V i) := fun i => ⟨K i, hK i⟩
  let u' : ∀ i, L' i ⟶ K' i := fun i => ObjectProperty.homMk (u i)
  obtain ⟨M, N, D, m, n, comm⟩ := exists_finiteLocallyFree_coproduct V L' K' u'
  let F := fun i => (Scheme.Modules.isFiniteLocallyFree (V i)).ι
  let c := fun i => (FiniteLocallyFreeSheaf.pullbackCompιIso (Sigma.ι V i)).symm
  let a := fun i => (c i).app M ≪≫ (F i).mapIso (m i)
  let b := fun i => (c i).app N ≪≫ (F i).mapIso (n i)
  refine ⟨M, N, D, fun i => (normalChartEtaleModule (V i)).mapIso (a i) ≪≫ l i,
    fun i => (normalChartEtaleModule (V i)).mapIso (b i) ≪≫ k i, ?_⟩
  intro i
  have h : (Scheme.Modules.pullback (Sigma.ι V i)).map D.hom ≫ (b i).hom =
      (a i).hom ≫ u i := by
    have ht := (c i).hom.naturality D
    change (Scheme.Modules.pullback (Sigma.ι V i)).map D.hom ≫ (c i).hom.app N =
      (c i).hom.app M ≫ (F i).map ((FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).map D) at ht
    simp only [a, b, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
    rw [reassoc_of% ht, ← Functor.map_comp, comm, Functor.map_comp]
    rfl
  simp only [Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, hu]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
