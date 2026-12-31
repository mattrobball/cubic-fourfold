module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.tower_first_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.generator_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.truncation_base_change
public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite HomologicalComplex
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u
open DerivedCategory

/-- The tower boundary is determined by testing the induced ordinary
differential on the relations. A monomorphism on the degree-zero
homology of the first term suffices for this test. -/
theorem towerBoundary_of_projection
    {D C : Type (u+1)} [SmallCategory D] [SmallCategory C]
    {K : GrothendieckTopology D} {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A₀ B₀ : Sheaf K CommRingCat.{u+1}} {B : Sheaf J CommRingCat.{u+1}}
    (t : A₀ ⟶ B₀) (g : RingedToposMorphism B₀ B)
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf
      ((ringedInverseImage g.geometric).obj B₀)))]
    [HasDerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))] :
    let a := (ringedInverseImage g.geometric).map t
    let φ := g.structureMap
    ∀ {e : (DerivedCategory.TStructure.t.truncGE (-1)).obj
        (DerivedCategory.Q.obj (cotangentCochainComplexOfSheafMap φ)) ≅
      ((DerivedCategory.singleFunctor _ 0).obj (cotangentKernelInQuotientRing φ))⟦(1 : ℤ)⟧}
    (_he : isCotangentConormalTruncation φ e)
    (r : (cotangentTowerRow a φ).X₃ ⟶ cotangentCochainComplexOfSheafMap φ)
    (hr : IsCotangentTowerComparison a φ r)
    {I : DerivedCategory.{u+1} (SheafOfModules.{u+1} (ringCatSheaf B))}
    (k : I ≅ Q.obj (cotangentTowerRow a φ).X₃)
    (d : I ⟶ (Q.obj (cotangentTowerRow a φ).X₁)⟦(1 : ℤ)⟧),
    let S := cotangentTowerRow a φ
    let hS := cotangentTowerRow_shortExact a φ
    let Y := towerStages a.hom φ.hom
    let n := op (SimplexCategory.mk 0)
    let M := Y ⋙ towerLeftAug a.hom φ.hom ⋙ PresheafCotangent.augmentedDifferentials (a.hom ≫ φ.hom)
    let L := cotangentCochainComplexOfSheafMap φ
    let E := SheafOfModules.{u+1} (ringCatSheaf B)
    let H := DerivedCategory.homologyFunctor E (-1)
    letI := towerThirdSheaf_isIso a φ r hr
    let v := H.map (inv (Q.map r)) ≫ (DerivedCategory.homologyFunctor E 0).shiftMap
      (k.inv ≫ d) (-1) 0 (by decide) ≫ (homologyFunctorFactors E 0).hom.app S.X₁
    let θ := H.map ((DerivedCategory.TStructure.t.truncGEπ (-1)).app (Q.obj L) ≫ e.hom ≫
        (((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).app
          (cotangentKernelInQuotientRing φ)).hom) ≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso E (-1)).hom.app
          (cotangentKernelInQuotientRing φ)
    ∀ (G : E) (p : S.X₁.homology 0 ⟶ G) (_ : Mono p) (p₀ : S.X₁.X 0 ⟶ G)
      (c : cotangentKernelInQuotientRing φ ⟶ G),
      S.X₁.homologyπ 0 ≫ p = S.X₁.iCycles 0 ≫ p₀ →
      v ≫ p = θ ≫ c →
      (∀ l : (sheafDifferentialPair a).1 ⟶ (SheafOfModules.restrictScalars.{u+1}
        ((sheafCompose J (forget₂ CommRingCat RingCat.{u+1})).map φ)).obj G,
        (∀ (V : C) (y : (Y.obj n).left.left.right.obj (op V)),
          let gen := PresheafCotangent.generator ((towerLeftAug a.hom φ.hom).obj (Y.obj n)) (op V)
          let aug := (Y.obj n).hom.left.right.app (op V)
          (p₀.val.app (op V)).hom ((towerCochainSection B M 0).app (op V) (gen y)) =
            (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (aug y))) →
        ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
          (c.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
            (l.val.app (op V)).hom ((sheafDifferentialPair a).2.d (cotangentKernelSectionValue φ s))) →
      H.map d = H.map (k.hom ≫ (triangleOfSES hS).mor₃) := by
  intro a φ e he r hr I k d S hS Y n M L E H v θ G p hp p₀ c hcomp hv hc
  have hz : S.X₁.d (-1) 0 ≫ p₀ = 0 := by
    rw [← S.X₁.toCycles_i (-1) 0, Category.assoc, ← hcomp, toCycles_comp_homologyπ_assoc, zero_comp]
  obtain ⟨l, hl⟩ := towerFirstProjection_sections t g G p₀ hz
  refine towerBoundary_of_generator_law a φ he r hr k d G p hp p₀ c hcomp hv ?_
  intro V s gen aug
  obtain ⟨hs, heval⟩ := hl V
  obtain ⟨x, hx⟩ := hs (cotangentKernelSectionValue φ s)
  obtain ⟨y, hy⟩ := hs 0
  refine ⟨x, y, hx, hy, ?_⟩
  have h := hc l (fun U => (hl U).2) V s
  have h₁ := heval x
  have h₂ := heval y
  rw [hx] at h₁
  rw [hy, map_zero, map_zero] at h₂
  let q := (towerCochainSection B M 0).app (op V)
  change (c.val.app (op V)).hom (cotangentKernelSectionClass φ s) =
    (p₀.val.app (op V)).hom (q.hom (gen x - gen y))
  have hdiff := (congrArg (p₀.val.app (op V)).hom (map_sub q.hom (gen x) (gen y))).trans
    (map_sub (p₀.val.app (op V)).hom (q.hom (gen x)) (q.hom (gen y)))
  have hzero : (p₀.val.app (op V)).hom (q.hom (gen y)) = 0 := h₂
  exact h.trans (h₁.symm.trans (hdiff.trans (sub_eq_self.mpr hzero)).symm)

end HodgeAtoms.Stack
