module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.Grp.AB

@[expose] public section

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits TopCat TopologicalSpace

universe u

/-- For every abelian sheaf `F`, cochain complex `L` of abelian sheaves in degrees `≥ 0` and
monomorphism `ι : F ⟶ L⁰` with `F → L⁰ → L¹` exact (in particular for every acyclic resolution),
degree-zero homology of the global-sections complex of `L` is naturally isomorphic to the global
sections of `F`. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.noetherian_cohomology_filtered_colimit.acyclic_resolution_computes_cohomology.child3"]
theorem acyclic_resolution_zero_homology (X : TopCat.{u}) :
    let Γ : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
      CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
    ∃ e : ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (_ : (ShortComplex.mk ι (L.d 0 1) hι).Exact),
        Γ.obj F ≅ ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj L).homology 0,
      ∀ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι : F ⟶ L.X 0) [Mono ι] (hι : ι ≫ L.d 0 1 = 0)
        (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact)
        (F' : Sheaf AddCommGrpCat.{u} X) (L' : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
        (ι' : F' ⟶ L'.X 0) [Mono ι'] (hι' : ι' ≫ L'.d 0 1 = 0)
        (hex' : (ShortComplex.mk ι' (L'.d 0 1) hι').Exact)
        (f : F ⟶ F') (g : L ⟶ L') (_ : ι ≫ g.f 0 = f ≫ ι'),
        (e F L ι hι hex).hom ≫ HomologicalComplex.homologyMap
            ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 =
          Γ.map f ≫ (e F' L' ι' hι' hex').hom := by
  classical
  let G : Sheaf AddCommGrpCat.{u} X ⥤ AddCommGrpCat.{u} :=
    CategoryTheory.Sheaf.Γ (Opens.grothendieckTopology X) AddCommGrpCat.{u}
  let A {F : Sheaf AddCommGrpCat.{u} X} {L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ}
      (ι : F ⟶ L.X 0) (hι : ι ≫ L.d 0 1 = 0) :=
    ShortComplex.mk ι (L.d 0 1) hι
  let C (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) :=
    ((G.mapHomologicalComplex (ComplexShape.up ℕ)).obj L)
  let S (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) := (C L).sc' 0 0 1
  have hzero (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ) : (S L).f = 0 := by
    simp [S, C]
  let hker {F : Sheaf AddCommGrpCat.{u} X} {L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ}
      (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
      (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) :
      IsLimit (KernelFork.ofι (G.map ι) (by
        change G.map ι ≫ G.map (L.d 0 1) = 0
        simp [← G.map_comp, hι])) := by
    letI : PreservesFiniteLimits G := inferInstance
    letI : Mono (A ι hι).f := hm
    have hmap : ((A ι hι).map G).Exact := by
      exact hex.map_of_mono_of_preservesKernel G
        (inferInstance : Mono (A ι hι).f)
        (inferInstance : PreservesLimit (parallelPair ((A ι hι).g) 0) G)
    letI : Mono ((A ι hι).map G).f :=
      preserves_mono_of_preservesLimit G ι
    exact hmap.fIsKernel
  let hdata {F : Sheaf AddCommGrpCat.{u} X} {L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ}
      (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
      (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) :
      ShortComplex.LeftHomologyData (S L) := by
    let hd := ShortComplex.LeftHomologyData.ofIsLimitKernelFork
      (S L) (hzero L) _ (hker ι hm hι hex)
    exact {
      K := G.obj F
      H := G.obj F
      i := G.map ι
      π := 𝟙 _
      wi := by
        change G.map ι ≫ G.map (L.d 0 1) = 0
        simp [← G.map_comp, hι]
      hi := hker ι hm hι hex
      wπ := hd.wπ
      hπ := hd.hπ
    }
  let θ (F : Sheaf AddCommGrpCat.{u} X) (L : CochainComplex (Sheaf AddCommGrpCat.{u} X) ℕ)
      (ι : F ⟶ L.X 0) (hm : Mono ι) (hι : ι ≫ L.d 0 1 = 0)
      (hex : (ShortComplex.mk ι (L.d 0 1) hι).Exact) : G.obj F ≅ (C L).homology 0 :=
    (hdata ι hm hι hex).homologyIso.symm ≪≫
      ((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).symm
  refine ⟨θ, ?_⟩
  intro F L ι hm hι hex F' L' ι' hm' hι' hex' f g h
  let ψ : S L ⟶ S L' :=
    (HomologicalComplex.shortComplexFunctor' AddCommGrpCat (ComplexShape.up ℕ) 0 0 1).map
      ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g)
  let γ : ShortComplex.LeftHomologyMapData ψ (hdata ι hm hι hex) (hdata ι' hm' hι' hex') := {
    φK := G.map f
    φH := G.map f
    commi := by
      change G.map f ≫ G.map ι' = G.map ι ≫ G.map (g.f 0)
      rw [← G.map_comp, ← G.map_comp, h]
    commf' := by
      have hmono : Mono (G.map ι) := Limits.mono_of_isLimit_fork (hker ι hm hι hex)
      have hmono' : Mono (G.map ι') := Limits.mono_of_isLimit_fork (hker ι' hm' hι' hex')
      have h₁ : (hdata ι hm hι hex).f' = 0 := by
        apply (cancel_mono (G.map ι)).1
        rw [ShortComplex.LeftHomologyData.f'_i]
        simp [hzero]
      have h₂ : (hdata ι' hm' hι' hex').f' = 0 := by
        apply (cancel_mono (G.map ι')).1
        rw [ShortComplex.LeftHomologyData.f'_i]
        simp [hzero]
      rw [h₁, h₂]
      simp
    commπ := by simp [hdata]
  }
  let : (S L).HasHomology := inferInstance
  let : (S L').HasHomology := inferInstance
  have hleft := γ.homologyMap_comm
  have hleft' : (hdata ι hm hι hex).homologyIso.inv ≫ ShortComplex.homologyMap ψ =
      G.map f ≫ (hdata ι' hm' hι' hex').homologyIso.inv := by
    apply (cancel_mono (hdata ι' hm' hι' hex').homologyIso.hom).1
    calc
      _ = (hdata ι hm hι hex).homologyIso.inv ≫
          (ShortComplex.homologyMap ψ ≫ (hdata ι' hm' hι' hex').homologyIso.hom) := by rw [Category.assoc]
      _ = (hdata ι hm hι hex).homologyIso.inv ≫
          ((hdata ι hm hι hex).homologyIso.hom ≫ G.map f) := by rw [hleft]
      _ = _ := by simp
  have hcomplex :
      HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 ≫
          ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).hom =
        ((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).hom ≫
          ShortComplex.homologyMap ψ := by
    let cMap := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map g
    have hsc :
        ShortComplex.homologyMap
            ((HomologicalComplex.shortComplexFunctor AddCommGrpCat (ComplexShape.up ℕ) 0).map cMap) ≫
          ShortComplex.homologyMap
            ((HomologicalComplex.natIsoSc' AddCommGrpCat (ComplexShape.up ℕ) 0 0 1
              (by simp) (by simp)).hom.app (C L')) =
        ShortComplex.homologyMap
            ((HomologicalComplex.natIsoSc' AddCommGrpCat (ComplexShape.up ℕ) 0 0 1
              (by simp) (by simp)).hom.app (C L)) ≫
          ShortComplex.homologyMap ψ := by
      rw [← ShortComplex.homologyMap_comp, ← ShortComplex.homologyMap_comp]
      congr 1
      exact (HomologicalComplex.natIsoSc' AddCommGrpCat (ComplexShape.up ℕ) 0 0 1
        (by simp) (by simp)).hom.naturality cMap
    simpa [HomologicalComplex.homologyMap, HomologicalComplex.homologyIsoSc',
      ShortComplex.homologyMapIso, HomologicalComplex.isoSc',
      HomologicalComplex.homology, HomologicalComplex.homology_sc'_eq_homology, ψ] using hsc
  apply (cancel_mono ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).hom).1
  change (hdata ι hm hι hex).homologyIso.inv ≫
      ((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).inv ≫
        HomologicalComplex.homologyMap ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 ≫
          ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).hom =
    G.map f ≫ (hdata ι' hm' hι' hex').homologyIso.inv ≫
      ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).inv ≫
        ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).hom
  calc
    _ = ((hdata ι hm hι hex).homologyIso.inv ≫
        ((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).inv) ≫
          (HomologicalComplex.homologyMap
            ((G.mapHomologicalComplex (ComplexShape.up ℕ)).map g) 0 ≫
              ((C L').homologyIsoSc' 0 0 1 (by simp) (by simp)).hom) := by
                simp [Category.assoc]
    _ = ((hdata ι hm hι hex).homologyIso.inv ≫
        ((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).inv) ≫
          (((C L).homologyIsoSc' 0 0 1 (by simp) (by simp)).hom ≫
            ShortComplex.homologyMap ψ) := by rw [hcomplex]
    _ = (hdata ι hm hι hex).homologyIso.inv ≫ ShortComplex.homologyMap ψ := by
      simp [Category.assoc]
    _ = G.map f ≫ (hdata ι' hm' hι' hex').homologyIso.inv := hleft'
    _ = _ := by simp

end
