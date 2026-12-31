module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cech_to_sheaf_cohomology_comparison.child2
import HodgeConjecture.Lemmas.Algebra.Homology.MapExtendNaturality

public section

open CategoryTheory Limits Opposite TopologicalSpace HomologicalComplex

namespace HodgeAtoms

/-- Passing from natural to integer indices in global sections commutes with a
map from an arbitrary complex to an injective resolution. -/
theorem cechDeRham_globalExtension (X : TopCat.{0})
    {F : TopCat.Sheaf AddCommGrpCat.{0} X} (R : InjectiveResolution F)
    {S : CochainComplex (TopCat.Sheaf AddCommGrpCat.{0} X) ℕ}
    (t : S ⟶ R.cocomplex) (n : ℕ) :
    let Γ := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor X
    let U := TopCat.Sheaf.forget AddCommGrpCat X
    let E := (evaluation (Opens X)ᵒᵖ AddCommGrpCat).obj (op ⊤)
    let e : U ⋙ E ≅ Γ := Iso.refl _
    let K := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj S
    let eΓ : (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (S.extend ComplexShape.embeddingUpNat) ≅ K.extend ComplexShape.embeddingUpNat :=
      mapExtendCanonicalIso Γ S ComplexShape.embeddingUpNat ≪≫
      (ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat).mapIso
        ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).app S).symm
    ∀ v : K.homology n,
      homologyMap ((Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map
        (extendMap t ComplexShape.embeddingUpNat)) (n : ℤ)
        ((homologyMapIso eΓ (n : ℤ)).symm.addCommGroupIsoToAddEquiv
          ((K.extendHomologyIso ComplexShape.embeddingUpNat
            (j := n) (j' := (n : ℤ)) rfl).symm.addCommGroupIsoToAddEquiv v)) =
      (cechToSheafCohomologyComparison_globalSections_homology_iso X R n).hom
        (homologyMap ((Γ.mapHomologicalComplex (ComplexShape.up ℕ)).map t) n v) := by
  intro Γ U E e K eΓ v
  let g := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).map t
  let g' := (Γ.mapHomologicalComplex (ComplexShape.up ℤ)).map
    (extendMap t ComplexShape.embeddingUpNat)
  let L := (Γ.mapHomologicalComplex (ComplexShape.up ℕ)).obj R.cocomplex
  have hcomp : ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).app S).hom =
      𝟙 K := by
    ext i
    rfl
  have he : eΓ.inv = (mapExtendCanonicalIso Γ S ComplexShape.embeddingUpNat).inv := by
    let P := ComplexShape.embeddingUpNat.extendFunctor AddCommGrpCat
    have hh : P.map (X := K) (Y := K)
        ((Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℕ)).app S).hom =
        𝟙 (P.obj K) :=
      (congrArg (fun f : K ⟶ K => P.map f) hcomp).trans (P.map_id K)
    let a := (mapExtendCanonicalIso Γ S ComplexShape.embeddingUpNat).inv
    exact (congrArg (fun f : P.obj K ⟶ P.obj K => f ≫ a) hh).trans (Category.id_comp a)
  have hmap :
      homologyMap eΓ.inv (n : ℤ) ≫ homologyMap g' (n : ℤ) =
      homologyMap (extendMap g ComplexShape.embeddingUpNat) (n : ℤ) ≫
        homologyMap (mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv
          (n : ℤ) := by
    rw [he, ← homologyMap_comp, ← homologyMap_comp]
    exact congrArg (fun f => homologyMap f (n : ℤ))
      (mapExtendCanonicalIso_inv_naturality Γ t ComplexShape.embeddingUpNat).symm
  have hnat :
      (K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap (extendMap g ComplexShape.embeddingUpNat) (n : ℤ) =
      homologyMap g n ≫
        (L.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc,
      ← extendHomologyIso_hom_naturality g ComplexShape.embeddingUpNat
        (j := n) (j' := (n : ℤ)) rfl,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h :
      (K.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
        homologyMap eΓ.inv (n : ℤ) ≫ homologyMap g' (n : ℤ) =
      homologyMap g n ≫
        (L.extendHomologyIso ComplexShape.embeddingUpNat (j := n) (j' := (n : ℤ)) rfl).inv ≫
          homologyMap (mapExtendCanonicalIso Γ R.cocomplex ComplexShape.embeddingUpNat).inv
            (n : ℤ) := by
    rw [hmap, ← Category.assoc, hnat, Category.assoc]
  exact ConcreteCategory.congr_hom h v

end HodgeAtoms
