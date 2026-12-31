module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.Linear

public section

open CategoryTheory

namespace HodgeAtoms

universe u v w

/-- A termwise scalar chain endomorphism induces scalar multiplication on homology,
transported along the chain isomorphism and the homology-preservation isomorphism for the
forgetful functor from modules to abelian groups. -/
@[blueprint "dolbeault_canonical_isomorphism_linear.homology_scalar_action"]
theorem dolbeaultHomology_scalar_action
    {R : Type u} [CommRing R]
    {ι : Type w} {s : ComplexShape ι} (q : ι)
    {K : HomologicalComplex (ModuleCat.{v} R) s}
    {G : HomologicalComplex AddCommGrpCat.{v} s}
    (e : G ≅ ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).obj K)
    (c : R) (b : G ⟶ G)
    (hb : ∀ (r : ι) (y : G.X r),
      e.hom.f r (b.f r y) = (c • (show K.X r from e.hom.f r y) : K.X r)) :
    ∀ y : G.homology q,
      (HomologicalComplex.homologyMapIso e q ≪≫
        (K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom
        (HomologicalComplex.homologyMap b q y) =
        (c • (show K.homology q from
          (HomologicalComplex.homologyMapIso e q ≪≫
            (K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom y) : K.homology q) := by
  have hchain : b ≫ e.hom =
      e.hom ≫ ((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K) := by
    apply HomologicalComplex.hom_ext
    intro r
    ext y
    simpa using hb r y
  have hhom : HomologicalComplex.homologyMap b q ≫ HomologicalComplex.homologyMap e.hom q =
      HomologicalComplex.homologyMap e.hom q ≫
        HomologicalComplex.homologyMap
          (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K)) q := by
    have h := congrArg (fun f => HomologicalComplex.homologyMap f q) hchain
    simpa [HomologicalComplex.homologyMap_comp] using h
  have hsmul : HomologicalComplex.homologyMap (c • 𝟙 K) q = c • 𝟙 (K.homology q) := by
    rw [HomologicalComplex.homologyMap_smul, HomologicalComplex.homologyMap_id]
  have hnat : HomologicalComplex.homologyMap
        (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K)) q ≫
        ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom =
      ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom ≫
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (HomologicalComplex.homologyMap (c • 𝟙 K) q) := by
    have h := CategoryTheory.ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) s q).map (c • 𝟙 K))
      (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})
    have hobj : (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} s q).obj
          (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).obj K) =
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapShortComplex.obj
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) s q).obj K) := rfl
    have hbridge : (HomologicalComplex.shortComplexFunctor AddCommGrpCat.{v} s q).map
          (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K)) =
        (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapShortComplex.map
          ((HomologicalComplex.shortComplexFunctor (ModuleCat.{v} R) s q).map (c • 𝟙 K)) := rfl
    simpa [HomologicalComplex.homologyMap, HomologicalComplex.sc, hobj, hbridge] using h
  intro y
  have hm : HomologicalComplex.homologyMap b q ≫ HomologicalComplex.homologyMap e.hom q ≫
        ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom =
      HomologicalComplex.homologyMap e.hom q ≫
        ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom ≫
          (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (c • 𝟙 (K.homology q)) := by
    calc HomologicalComplex.homologyMap b q ≫ HomologicalComplex.homologyMap e.hom q ≫
          ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom
        = (HomologicalComplex.homologyMap e.hom q ≫
            HomologicalComplex.homologyMap
              (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K)) q) ≫
              ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom := by
          rw [← Category.assoc, hhom]
      _ = HomologicalComplex.homologyMap e.hom q ≫
            (HomologicalComplex.homologyMap
              (((forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).mapHomologicalComplex s).map (c • 𝟙 K)) q ≫
              ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom) := by
          simp [Category.assoc]
      _ = HomologicalComplex.homologyMap e.hom q ≫
            (((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom ≫
              (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (HomologicalComplex.homologyMap (c • 𝟙 K) q)) := by
          rw [hnat]
      _ = HomologicalComplex.homologyMap e.hom q ≫
            ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom ≫
              (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (c • 𝟙 (K.homology q)) := by
          simp [hsmul]
  calc (HomologicalComplex.homologyMapIso e q ≪≫
          (K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom
          (HomologicalComplex.homologyMap b q y)
      = (ConcreteCategory.hom (HomologicalComplex.homologyMap b q ≫ HomologicalComplex.homologyMap e.hom q ≫
          ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom)) y := by
        simp [HomologicalComplex.homologyMapIso_hom]
    _ = (ConcreteCategory.hom (HomologicalComplex.homologyMap e.hom q ≫
          ((K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom ≫
            (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}).map (c • 𝟙 (K.homology q)))) y := by
        rw [hm]
    _ = (c • (show K.homology q from
          (HomologicalComplex.homologyMapIso e q ≪≫
            (K.sc q).mapHomologyIso (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})).hom y) : K.homology q) := by
        rfl

end HodgeAtoms
