module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Lemmas.AlgebraicTopology.Singular.Sheaf.SubdivisionCochain

public section

open CategoryTheory AlgebraicTopology.Singular TopologicalSpace
open scoped Simplicial

namespace HodgeAtoms.TwistInvariance

universe u

/-- The cochain comparison evaluates a top-open simplex by first including it in the space. -/
@[blueprint "betti_constant_sheaf_complexification_equiv.coefficient_map_compatibility.raw_to_betti.top_open_simplex"]
theorem singularCochainComplexIsoTopOpen_simplex
    (R : Type u) [CommRing R] (T : TopCat.{u}) (k : ℕ)
    (v : (SingularCochainComplex R T).X k)
    (σ : (TopCat.toSSet.obj ((Opens.toTopCat T).obj (⊤ : Opens T))) _⦋k⦌) :
    let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj (⊤ : Opens T))
    let S' := TopCat.toSSet.obj T
    let incl := TopCat.toSSet.map (Opens.inclusionTopIso T).hom
    let w : Module.Dual R ((TopOpenSingularChainComplex R T).X k) :=
      (singularCochainComplexIsoTopOpen R T).hom.f k v
    let φ : Module.Dual R ((SingularChainComplex R T).X k) := v
    w ((SSet.ιChainComplex (R := ModuleCat.of R R) S σ).hom 1) =
      φ ((SSet.ιChainComplex (R := ModuleCat.of R R) S' (incl.app _ σ)).hom 1) := by
  let C := ModuleCat.of R R
  let S := TopCat.toSSet.obj ((Opens.toTopCat T).obj (⊤ : Opens T))
  let S' := TopCat.toSSet.obj T
  let incl := TopCat.toSSet.map (Opens.inclusionTopIso T).hom
  let u := (S.ιChainComplex (R := C) σ).hom (1 : R)
  let u' := (S'.ιChainComplex (R := C) (incl.app _ σ)).hom (1 : R)
  let φ : Module.Dual R ((SingularChainComplex R T).X k) := v
  change (show Module.Dual R ((TopOpenSingularChainComplex R T).X k) from
    (singularCochainComplexIsoTopOpen R T).hom.f k v) u = φ u'
  have hTop :
      topologicalSubsetInclusion T ((⊤ : Opens T) : Set T) =
        (Opens.inclusionTopIso T).hom := by
    have h := (openToTop_comp_inclusionTopIso T (𝟙 (⊤ : Opens T))).symm
    simp at h
    exact h
  have hChain : (topOpenSingularChainComplexIso R T).hom =
      SSet.chainComplexMap incl C := by
    have h := openSingularChainToTop_comp_topOpenIso R T (𝟙 (⊤ : Opens T))
    simp at h
    have hTop' : topologicalSubsetInclusion T Set.univ =
        (Opens.inclusionTopIso T).hom := hTop
    rw [hTop'] at h
    exact h
  have hGenerator : (SSet.chainComplexMap incl C).f k u = u' := by
    have h := SSet.ι_chainComplexMap_f S S' incl C σ
    simpa only [u, u', ConcreteCategory.comp_apply] using
      ConcreteCategory.congr_hom h (1 : R)
  have hDual :
      (singularCochainComplexIsoTopOpen R T).hom =
        HomologicalComplex.linearDualMap (topOpenSingularChainComplexIso R T).hom := by
    simp only [singularCochainComplexIsoTopOpen.eq_def, HomologicalComplex.linearDualIso.eq_def]
  rw [hDual, hChain]
  show φ ((SSet.chainComplexMap incl C).f k u) = φ u'
  exact congrArg φ hGenerator

end HodgeAtoms.TwistInvariance
