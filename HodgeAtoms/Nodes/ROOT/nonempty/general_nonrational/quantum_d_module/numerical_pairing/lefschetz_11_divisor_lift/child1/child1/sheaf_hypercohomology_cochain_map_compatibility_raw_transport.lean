module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicGeometry.Cohomology.SingularComparison
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain
public import Other.AlgebraicGeometry.Cohomology.GlobalSections
public import Other.AlgebraicGeometry.Cohomology.SingularComparison

import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.GlobalRestriction
import HodgeConjecture.Mathlib.Algebra.Homology.MapExtend

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open AlgebraicTopology.Singular TopologicalSpace

/-- Raw transport for the integral-to-rational sheaf comparison: transporting an
integral global-sections homology class along the extended sheafification of a map
of raw singular-cochain presheaf complexes commutes with the transfers to
natural-indexed global singular-cochain homology and with top-open sheafification
of raw classes. -/
@[blueprint "sheaf_hypercohomology_cochain_map_compatibility_raw_transport"]
theorem sheafHypercohomologyCochainMapCompatibility_rawTransport
    (X : Over (AlgebraicGeometry.Spec ↧ℂ)) (k : ℕ)
    (θ : singularCochainPresheafComplex ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)) ⟶
      singularCochainPresheafComplex ℚ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X)))
    (y : (TopCat.Sheaf.globalSectionsComplexInt
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))
        (AlgebraicGeometry.ComplexPoint.singularCochainSheafComplexInt X ℤ)).homology
      (k : ℤ))
    (v : (AlgebraicTopology.Singular.globalRawSingularCochainComplex ℤ
        (TopCat.of (AlgebraicGeometry.ComplexPoint X))).homology k) :
    let T : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
    let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
    letI : G.Additive :=
      (fun (Y : TopCat.{0}) => (inferInstance :
        (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
    let eZ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T)
      ComplexShape.embeddingUpNat
    let eQ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℚ T)
      ComplexShape.embeddingUpNat
    let hZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso
      ComplexShape.embeddingUpNat (j := k) rfl
    let hQ := (globalSingularCochainSheafComplex ℚ T).extendHomologyIso
      ComplexShape.embeddingUpNat (j := k) rfl
    let gNat := ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat).mapHomologicalComplex
      (ComplexShape.up ℕ)).map θ
    let g := HomologicalComplex.extendMap gNat ComplexShape.embeddingUpNat
    let bInt := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map g
    let F := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map θ
    hZ.hom (HomologicalComplex.homologyMap eZ.hom (k : ℤ) y) =
        HomologicalComplex.homologyMap
          (topOpenToGlobalSingularCochainSheafComplex ℤ T) k v →
    hQ.hom (HomologicalComplex.homologyMap eQ.hom (k : ℤ)
        (HomologicalComplex.homologyMap bInt (k : ℤ) y)) =
      HomologicalComplex.homologyMap (topOpenToGlobalSingularCochainSheafComplex ℚ T) k
        (HomologicalComplex.homologyMap F k v) := by
  dsimp only
  intro h
  let T : TopCat.{0} := TopCat.of (AlgebraicGeometry.ComplexPoint X)
  let G := TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor T
  haveI : G.Additive :=
    (fun (Y : TopCat.{0}) => (inferInstance :
      (TopCat.Sheaf.IsFlasque.BoundedBelowComplex.globalSectionsFunctor Y).Additive)) T
  let e := ComplexShape.embeddingUpNat
  let eZ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℤ T) e
  let eQ := HomologicalComplex.mapExtendCanonicalIso G (singularCochainSheafComplex ℚ T) e
  let extZ := (globalSingularCochainSheafComplex ℤ T).extendHomologyIso e (j := k) rfl
  let extQ := (globalSingularCochainSheafComplex ℚ T).extendHomologyIso e (j := k) rfl
  let gNat := ((presheafToSheaf (Opens.grothendieckTopology T) AddCommGrpCat).mapHomologicalComplex
    (ComplexShape.up ℕ)).map θ
  let g := HomologicalComplex.extendMap gNat e
  let bInt := (G.mapHomologicalComplex (ComplexShape.up ℤ)).map g
  let b := (G.mapHomologicalComplex (ComplexShape.up ℕ)).map gNat
  let Ftop := (((evaluation (Opens T)ᵒᵖ AddCommGrpCat).obj (.op ⊤)).mapHomologicalComplex
    (ComplexShape.up ℕ)).map θ
  let qZ := topOpenToGlobalSingularCochainSheafComplex ℤ T
  let qQ := topOpenToGlobalSingularCochainSheafComplex ℚ T
  have h' : extZ.hom (HomologicalComplex.homologyMap eZ.hom (k : ℤ) y) =
      HomologicalComplex.homologyMap qZ k v := h
  have hTransport :
      extQ.hom (HomologicalComplex.homologyMap eQ.hom (k : ℤ)
          (HomologicalComplex.homologyMap bInt (k : ℤ) y)) =
        HomologicalComplex.homologyMap b k
          (extZ.hom (HomologicalComplex.homologyMap eZ.hom (k : ℤ) y)) := by
    have hMap : bInt ≫ eQ.hom = eZ.hom ≫ HomologicalComplex.extendMap b e :=
      HomologicalComplex.mapExtendCanonicalIso_naturality G
        (singularCochainSheafComplex ℤ T) e gNat
    let H := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℤ) (k : ℤ)
    have hHom : H.map bInt ≫ H.map eQ.hom =
        H.map eZ.hom ≫ H.map (HomologicalComplex.extendMap b e) :=
      (H.map_comp bInt eQ.hom).symm.trans
        ((congrArg H.map hMap).trans (H.map_comp eZ.hom (HomologicalComplex.extendMap b e)))
    have hApply :
        HomologicalComplex.homologyMap eQ.hom (k : ℤ)
            (HomologicalComplex.homologyMap bInt (k : ℤ) y) =
          HomologicalComplex.homologyMap (HomologicalComplex.extendMap b e) (k : ℤ)
            (HomologicalComplex.homologyMap eZ.hom (k : ℤ) y) :=
      ConcreteCategory.congr_hom hHom y
    exact (congrArg (fun z => extQ.hom z) hApply).trans
      (ConcreteCategory.congr_hom
        (HomologicalComplex.extendHomologyIso_hom_naturality b e (j := k) (hj' := rfl))
        (HomologicalComplex.homologyMap eZ.hom (k : ℤ) y))
  have hSquare : Ftop ≫ qQ = qZ ≫ b := by
    ext1 j
    let J := Opens.grothendieckTopology T
    let Fpresh := presheafToSheaf J AddCommGrpCat
    change (θ.f j).app (.op ⊤) ≫ qQ.f j =
      qZ.f j ≫ (Fpresh.map (θ.f j)).hom.app (.op ⊤)
    rw [show qQ.f j = (CategoryTheory.toSheafify J
        (singularCochainPresheaf ℚ T j)).app (.op ⊤) from
        topOpenToGlobalSingularCochainSheafComplex_f ℚ j,
      show qZ.f j = (CategoryTheory.toSheafify J
        (singularCochainPresheaf ℤ T j)).app (.op ⊤) from
        topOpenToGlobalSingularCochainSheafComplex_f ℤ j]
    exact congrArg (fun f => f.app (.op ⊤))
      ((sheafificationAdjunction J AddCommGrpCat).unit.naturality (θ.f j))
  let HN := HomologicalComplex.homologyFunctor AddCommGrpCat (ComplexShape.up ℕ) k
  have hComp : HN.map Ftop ≫ HN.map qQ = HN.map qZ ≫ HN.map b :=
    (HN.map_comp Ftop qQ).symm.trans
      ((congrArg HN.map hSquare).trans (HN.map_comp qZ b))
  have hRaw :
      HomologicalComplex.homologyMap qQ k (HomologicalComplex.homologyMap Ftop k v) =
        HomologicalComplex.homologyMap b k (HomologicalComplex.homologyMap qZ k v) :=
    ConcreteCategory.congr_hom hComp v
  change extQ.hom (HomologicalComplex.homologyMap eQ.hom (k : ℤ)
      (HomologicalComplex.homologyMap bInt (k : ℤ) y)) =
    HomologicalComplex.homologyMap qQ k (HomologicalComplex.homologyMap Ftop k v)
  rw [hTransport, h']
  exact hRaw.symm
