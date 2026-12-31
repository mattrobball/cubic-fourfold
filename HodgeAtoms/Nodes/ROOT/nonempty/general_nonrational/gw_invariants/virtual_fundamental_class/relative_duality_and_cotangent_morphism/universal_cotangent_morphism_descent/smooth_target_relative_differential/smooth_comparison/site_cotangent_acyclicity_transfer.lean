module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_ring_sheaves
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.DerivedCompletionRinged.ConstantToposHom
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangleGeneral
public import StacksFrontier.Cotangent.SheavesOfRings.HenselianStalkVanishing
public import StacksFrontier.Cotangent.SheavesOfRings.PresheafBaseCohomologyRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.geometric_morphism_to_topos
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Smooth
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SitePointStalkAcyclic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkCommRingNaturality
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.StalkInverseImageModules
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TrivialRingSheafModules
import StacksFrontier.CategoryTheory.Sites.LocalImageSheaf
import StacksFrontier.CategoryTheory.Sites.Point.OfToposPoint
import StacksFrontier.CategoryTheory.Sites.Point.Topos
import StacksFrontier.CategoryTheory.Sites.Point.ToposPoints
import StacksFrontier.CategoryTheory.Sites.Topos.MorphismOfTopoiRing
import StacksFrontier.CategoryTheory.Sites.Topos.ToposEquivalence
import StacksFrontier.Cotangent.HomologyZero
import StacksFrontier.Cotangent.SmoothUnconditional
import TauCeti.CategoryTheory.Sites.Point.ConstantSheaf

/-!
# Site-level cotangent vanishing and acyclicity transfer

General site-level lemmas for StacksFrontier's `Stacks.CategoryTheory.Sheaf.cotangentComplex`:
1. Local subsingleton vanishing of module sheafification (on a covering presieve at each object).
2. Vanishing of `H^i(L_{B/A})` (`i ≠ 0`) for locally smooth maps and full acyclicity for locally
   étale maps (using a presheaf base `R ⟶ A.obj` with `J.W a`).
3. Acyclicity of `L_{R/R₀}` implies `IsCotangentAcyclicAt` at every point of the site.
4. Comparison of the project's `CategoryTheory.Sheaf.ringedInverseImage f` with StacksFrontier's
   `Stacks.MorphismOfTopoi.inverseImageRing`, transfer of `IsCotangentAcyclicAt` along a geometric
   morphism, and identification of the inverse image of a constant ring sheaf.
5. Transfer of a conservative family of points along a dense subsite functor.
6. Tower descent of cotangent homology vanishing via the fundamental triangle.
-/

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory

universe u v w

namespace HodgeAtoms.Stack

section LocalVanishing

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

private theorem isZero_moduleSheafification_of_locally_subsingleton
    {B : Sheaf J CommRingCat.{u}}
    (M : PresheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B).obj)
    (hloc : ∀ T : C, ∃ (R : Presieve T), Sieve.generate R ∈ J T ∧
      ∀ ⦃W : C⦄ (h : W ⟶ T), R h → Subsingleton (M.obj (op W))) :
    IsZero ((Stacks.CategoryTheory.Sheaf.moduleSheafification.{u, u, u} J (B := B)).obj M) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  let R := Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} B
  let N := (Stacks.CategoryTheory.Sheaf.moduleSheafification.{u, u, u} J (B := B)).obj M
  refine Stacks.SheafOfModules.isZero_of_forall_subsingleton_sections N fun V => ?_
  cases V with
  | op T =>
    have hzero : ∀ x : N.val.obj (op T), x = 0 := by
      intro x
      let PAb : Cᵒᵖ ⥤ AddCommGrpCat.{u} := (PresheafOfModules.toPresheaf.{u} R.obj).obj M
      let Q : Sheaf J AddCommGrpCat.{u} := (presheafToSheaf J AddCommGrpCat.{u}).obj PAb
      let u : PAb ⟶ Q.obj := toSheafify J PAb
      have hsurj : Presheaf.IsLocallySurjective J u :=
        Stacks.Sites.LocalImage.isLocallySurjective_toSheafify J PAb
      have hS₁ : Presheaf.imageSieve u (x : Q.obj.obj (op T)) ∈ J T :=
        hsurj.imageSieve_mem x
      have hsepT := Q.property.isSeparated T (Presheaf.imageSieve u (x : Q.obj.obj (op T))) hS₁
      refine hsepT _ _ fun W h hh => ?_
      obtain ⟨m, hm⟩ := hh
      obtain ⟨RP, hRP, hsub⟩ := hloc W
      have hsepW := Q.property.isSeparated W (Sieve.generate RP) hRP
      have hWh : (Q.obj.map h.op) (x : Q.obj.obj (op T)) = 0 := by
        refine hsepW _ _ fun W' g hg => ?_
        obtain ⟨W₀, g₁, g₂, hg₂, rfl⟩ := hg
        have : Subsingleton (PAb.obj (op W₀)) := hsub g₂ hg₂
        have hm0 : (PAb.map g₂.op) m = 0 := Subsingleton.elim _ 0
        have hnat : (Q.obj.map g₂.op) (u.app (op W) m) = u.app (op W₀) ((PAb.map g₂.op) m) :=
          (ConcreteCategory.congr_hom (u.naturality g₂.op) m).symm
        have hW₀ : (Q.obj.map g₂.op) ((Q.obj.map h.op) (x : Q.obj.obj (op T))) = 0 := by
          rw [← hm, hnat, hm0, map_zero]
        have hcomp : (Q.obj.map (g₁ ≫ g₂).op) ((Q.obj.map h.op) (x : Q.obj.obj (op T))) =
            (Q.obj.map g₁.op) ((Q.obj.map g₂.op) ((Q.obj.map h.op) (x : Q.obj.obj (op T)))) := by
          rw [op_comp, Q.obj.map_comp]
          rfl
        rw [hcomp, hW₀, map_zero, map_zero]
      rw [hWh]
      exact (map_zero (Q.obj.map h.op).hom).symm
    exact Subsingleton.intro fun x y => (hzero x).trans (hzero y).symm

private theorem subsingleton_of_isZero_moduleCat {R : Type u} [Ring R] {M : ModuleCat.{u} R}
    (h : IsZero M) : Subsingleton M := by
  refine Subsingleton.intro fun x y => ?_
  have h0 : (𝟙 M : M ⟶ M) = 0 := h.eq_of_src _ _
  have hx : x = 0 := by
    simpa using ConcreteCategory.congr_hom h0 x
  have hy : y = 0 := by
    simpa using ConcreteCategory.congr_hom h0 y
  exact hx.trans hy.symm

/-- If `a : R ⟶ A.obj` is inverted by sheafification and every object has a covering presieve
on whose domains `(a ≫ f.hom)(W)` is smooth, then `H^i(L_{B/A}) = 0` for all `i ≠ 0`. -/
public theorem isZero_homology_cotangentComplex_of_locally_smooth
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : R ⟶ A.obj) (ha : J.W a)
    (hsmooth : ∀ T : C, ∃ (RP : Presieve T), Sieve.generate RP ∈ J T ∧
      ∀ ⦃W : C⦄ (h : W ⟶ T), RP h → ((a ≫ f.hom).app (op W)).hom.Smooth)
    (i : ℤ) (hi : i ≠ 0) :
    IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J f).homology i) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  refine IsZero.of_iso ?_ (Stacks.CategoryTheory.Sheaf.presheafBaseCohomologySheafIso.{u, u, u} J f a ha i).symm
  refine isZero_moduleSheafification_of_locally_subsingleton J _ fun T => ?_
  obtain ⟨RP, hRP, hSm⟩ := hsmooth T
  refine ⟨RP, hRP, fun W h hh => ?_⟩
  let _ : Algebra (R.obj (op W)) (B.obj.obj (op W)) := ((a ≫ f.hom).app (op W)).hom.toAlgebra
  have : Algebra.Smooth (R.obj (op W)) (B.obj.obj (op W)) := hSm h hh
  have hz : IsZero ((Stacks.CommAlgCat.cotangentComplex.{u, u} (R.obj (op W))
      (Stacks.CategoryTheory.Sheaf.sectionsAlgebra (⊥ : GrothendieckTopology C)
        (Stacks.CategoryTheory.Sheaf.presheafBaseHom.{u, u, u} J f a) (op W))).homology i) :=
    Stacks.CommAlgCat.isZero_homology_cotangentComplex_of_smooth_unconditional
      (R.obj (op W)) (B.obj.obj (op W)) i hi
  have hzObj : IsZero (((Stacks.CategoryTheory.Sheaf.presheafBaseCotangentModuleComplex.{u, u, u}
      J f a).homology i).obj (op W)) :=
    hz.of_iso (Stacks.CategoryTheory.Sheaf.presheafBaseHomologyObjIso.{u, u, u} J f a i (op W)).symm
  exact subsingleton_of_isZero_moduleCat hzObj

/-- If `a : R ⟶ A.obj` is inverted by sheafification and every object has a covering presieve
on whose domains `(a ≫ f.hom)(W)` is étale, then `L_{B/A}` is acyclic. -/
public theorem acyclic_cotangentComplex_of_locally_etale
    {A B : Sheaf J CommRingCat.{u}} (f : A ⟶ B)
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (a : R ⟶ A.obj) (ha : J.W a)
    (hetale : ∀ T : C, ∃ (RP : Presieve T), Sieve.generate RP ∈ J T ∧
      ∀ ⦃W : C⦄ (h : W ⟶ T), RP h → ((a ≫ f.hom).app (op W)).hom.Etale) :
    (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J f).Acyclic := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  by_cases hi : i = 0
  · subst hi
    refine IsZero.of_iso ?_
      (Stacks.CategoryTheory.Sheaf.presheafBaseCohomologySheafIso.{u, u, u} J f a ha 0).symm
    refine isZero_moduleSheafification_of_locally_subsingleton J _ fun T => ?_
    obtain ⟨RP, hRP, hEt⟩ := hetale T
    refine ⟨RP, hRP, fun W h hh => ?_⟩
    let _ : Algebra (R.obj (op W)) (B.obj.obj (op W)) := ((a ≫ f.hom).app (op W)).hom.toAlgebra
    have : Algebra.FormallyUnramified (R.obj (op W)) (B.obj.obj (op W)) :=
      ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 (hEt h hh)).1
    have : Subsingleton (KaehlerDifferential (R.obj (op W)) (B.obj.obj (op W))) :=
      Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
    let e0 := (Stacks.CommAlgCat.cotangentComplex_homologyZeroIso.{u, u} (R.obj (op W))
        (Stacks.CategoryTheory.Sheaf.sectionsAlgebra (⊥ : GrothendieckTopology C)
          (Stacks.CategoryTheory.Sheaf.presheafBaseHom.{u, u, u} J f a) (op W))).symm ≪≫
      Stacks.CategoryTheory.Sheaf.presheafBaseHomologyObjIso.{u, u, u} J f a 0 (op W)
    refine Subsingleton.intro fun x y => ?_
    have hxy : e0.inv.hom x = e0.inv.hom y := Subsingleton.elim _ _
    have hxy' := congrArg e0.hom.hom hxy
    have hx : e0.hom.hom (e0.inv.hom x) = x := ConcreteCategory.congr_hom e0.inv_hom_id x
    have hy : e0.hom.hom (e0.inv.hom y) = y := ConcreteCategory.congr_hom e0.inv_hom_id y
    exact hx.symm.trans (hxy'.trans hy)
  · refine isZero_homology_cotangentComplex_of_locally_smooth J f a ha (fun T => ?_) i hi
    obtain ⟨RP, hRP, hEt⟩ := hetale T
    exact ⟨RP, hRP, fun W h hh => ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 (hEt h hh)).2⟩

end LocalVanishing

section StalkAcyclicity

private theorem acyclic_of_restrictScalars_acyclic {R S : Type u} [Ring R] [Ring S] (φ : R →+* S)
    {K : CochainComplex (ModuleCat.{u} S) ℤ}
    (hK : (((ModuleCat.restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).obj K).Acyclic) :
    K.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff]
  intro x hx
  have h' := hK i
  rw [HomologicalComplex.exactAt_iff, ShortComplex.moduleCat_exact_iff] at h'
  exact h' x hx

/-- If the sheaf-level cotangent complex `L_{R/R₀}` is acyclic, then `g : R₀ ⟶ R` is
cotangent-acyclic at every point `Φ` of the site. -/
public theorem isCotangentAcyclicAt_of_acyclic_cotangentComplex
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {R₀ R : Sheaf J CommRingCat.{u}} (g : R₀ ⟶ R)
    (hg : (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J g).Acyclic)
    (Φ : J.Point.{u}) :
    Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u} g Φ := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  have h1 := Stacks.acyclic_map_sheafModuleFiber (R := Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R) Φ hg
  have h2 : (((ModuleCat.restrictScalars
        (Stacks.Sheaves.StalkInverseImage.stalkRingEquiv
          (Stacks.CategoryTheory.Sheaf.sitePointToposMorphism.{u, u, u} J Φ)
          (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)
          Stacks.CategoryTheory.Sheaf.pointSitePoint Φ
          (Stacks.CategoryTheory.Sheaf.sitePointSheafFiberIso.{u, u, u} J Φ)).toRingHom).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj
      (((ModuleCat.restrictScalars
          (RingCat.Hom.hom (Stacks.pointBotRingFiberIso
            (Stacks.CategoryTheory.Sheaf.pointSiteObj : Stacks.Sheaves.RingedPoint.PointSite.{u, u})
            (Stacks.Sheaves.ToposPushforward.inverseImageRingSheaf
              (Stacks.CategoryTheory.Sheaf.sitePointToposMorphism.{u, u, u} J Φ)
              (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R)).obj).hom)).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj
        (Stacks.CategoryTheory.Sheaf.pointCotangentComplex.{u, u, u} J g Φ))).Acyclic := by
    intro i
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    have hi := (HomologicalComplex.exactAt_iff_isZero_homology _ i).1 (h1 i)
    exact hi.of_iso ((HomologicalComplex.homologyFunctor _ _ i).mapIso
      (Stacks.CategoryTheory.Sheaf.stalkCotangentComplexRingIso.{u, u, u} J g Φ)).symm
  have h3 : (Stacks.CategoryTheory.Sheaf.pointCotangentComplex.{u, u, u} J g Φ).Acyclic :=
    acyclic_of_restrictScalars_acyclic _ (acyclic_of_restrictScalars_acyclic _ h2)
  let A₀ := Stacks.CategoryTheory.Sheaf.pointRing.{u, u, u} J Φ R₀
  let A := ((Stacks.CategoryTheory.Sheaf.sitePointToposMorphism.{u, u, u} J Φ).inverseImageRing.obj R).obj.obj
    (op Stacks.CategoryTheory.Sheaf.pointSiteObj)
  let _ : Algebra A₀ A :=
    (((Stacks.CategoryTheory.Sheaf.sitePointToposMorphism.{u, u, u} J Φ).inverseImageRing.map g).hom.app
      (op Stacks.CategoryTheory.Sheaf.pointSiteObj)).hom.toAlgebra
  refine ⟨A₀, A, inferInstance, inferInstance, inferInstance,
    (Stacks.CategoryTheory.Sheaf.pointRingEquivStalk.{u, u, u} J Φ R₀).symm,
    (Stacks.CategoryTheory.Sheaf.pointRingEquivStalk.{u, u, u} J Φ R).symm, ?_, h3⟩
  intro x
  have hnat := Stacks.CategoryTheory.Sheaf.pointRingEquivStalk_naturality.{u, u, u} Φ g
    ((Stacks.CategoryTheory.Sheaf.pointRingEquivStalk.{u, u, u} J Φ R₀).symm x)
  rw [RingEquiv.apply_symm_apply] at hnat
  have hnat' := congrArg (Stacks.CategoryTheory.Sheaf.pointRingEquivStalk.{u, u, u} J Φ R).symm hnat
  rw [RingEquiv.symm_apply_apply] at hnat'
  exact hnat'.symm

end StalkAcyclicity

section GeometricMorphismTransfer

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private noncomputable def ringedInverseImage_sections_eq_inverseImageRing
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (O : Sheaf J CommRingCat.{u}) (X : Dᵒᵖ) :
    ((Sheaf.ringedInverseImage f).obj O).obj.obj X ≃+*
      ((geometricMorphismToMorphismOfTopoi f).inverseImageRing.obj O).obj.obj X := by
  letI : @BraidedCategory (Sheaf J (Type u)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : @BraidedCategory (Sheaf K (Type u)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  letI : PreservesFiniteLimits f.L := f.preservesFiniteLimits
  letI : PreservesFiniteProducts f.L := inferInstance
  letI : f.L.Braided := Functor.Braided.ofChosenFiniteProducts f.L
  let RO := (Sheaf.sheafCommRingEquivCommRingObj J).functor.obj O
  letI := RO.commRingObj
  let Rring : Sheaf J RingCat.{u} := Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} O
  let S : Sheaf J (Type u) := RO.X
  let eProd : S ⊗ S ⟶ Stacks.CategoryTheory.Sheaf.ringSheaf Rring ⨯ Stacks.CategoryTheory.Sheaf.ringSheaf Rring :=
    Limits.prod.lift (CartesianMonoidalCategory.fst S S) (CartesianMonoidalCategory.snd S S)
  have hAdd : eProd ≫ Stacks.CategoryTheory.Sheaf.ringAddHom Rring = AddMonObj.add (X := S) := by
    refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun U p => ?_
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
        (Stacks.CategoryTheory.Sheaf.ringAddHom Rring)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p) =
      (AddMonObj.add (X := S)).hom.app U p
    have hp : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p =
        Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
          (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) p.1 p.2 := by
      rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p)]
      congr 1
      · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
      · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
    rw [hp]
    erw [Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringAddHom]
    rfl
  have hMul : eProd ≫ Stacks.CategoryTheory.Sheaf.ringMulHom Rring = MonObj.mul (X := S) := by
    refine Stacks.CategoryTheory.Sheaf.hom_ext_sections fun U p => ?_
    change (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map
        (Stacks.CategoryTheory.Sheaf.ringMulHom Rring)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p) =
      (MonObj.mul (X := S)).hom.app U p
    have hp : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p =
        Stacks.CategoryTheory.Functor.prodObjMk (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
          (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
          (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) p.1 p.2 := by
      rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd
        (P := Stacks.CategoryTheory.Sheaf.sectionsFunctor J U)
        ((Stacks.CategoryTheory.Sheaf.sectionsFunctor J U).map eProd p)]
      congr 1
      · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
      · rw [← Functor.map_comp_apply]; simp [eProd]; rfl
    rw [hp]
    erw [Stacks.CategoryTheory.Sheaf.sectionsFunctor_map_ringMulHom]
    rfl
  let P : Sheaf J (Type u) ⥤ Type u := f.L ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor K X
  letI : PreservesFiniteProducts P := inferInstance
  have hProdPt : ∀ (x y : (f.L.obj S).obj.obj X),
      P.map eProd ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
        Stacks.CategoryTheory.Functor.prodObjMk (P := P)
          (A := Stacks.CategoryTheory.Sheaf.ringSheaf Rring)
          (B := Stacks.CategoryTheory.Sheaf.ringSheaf Rring) x y := by
    intro x y
    rw [← Stacks.CategoryTheory.Functor.prodObjMk_map_fst_map_snd (P := P)
      (P.map eProd ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)))]
    congr 1
    · erw [← P.map_comp_apply]
      have hf : eProd ≫ Limits.prod.fst = CartesianMonoidalCategory.fst S S := by simp [eProd]; rfl
      rw [hf]
      exact congrArg (fun m => m.hom.app X (x, y)) (Functor.Monoidal.μ_fst f.L S S)
    · erw [← P.map_comp_apply]
      have hs : eProd ≫ Limits.prod.snd = CartesianMonoidalCategory.snd S S := by simp [eProd]; rfl
      rw [hs]
      exact congrArg (fun m => m.hom.app X (x, y)) (Functor.Monoidal.μ_snd f.L S S)
  exact
    { toFun := id
      invFun := id
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun x y => by
        change P.map (MonObj.mul (X := S)) ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
          P.map (Stacks.CategoryTheory.Sheaf.ringMulHom Rring)
            (Stacks.CategoryTheory.Functor.prodObjMk (P := P) x y)
        rw [← hMul]
        erw [P.map_comp_apply, hProdPt]
        rfl
      map_add' := fun x y => by
        change P.map (AddMonObj.add (X := S)) ((Functor.LaxMonoidal.μ f.L S S).hom.app X (x, y)) =
          P.map (Stacks.CategoryTheory.Sheaf.ringAddHom Rring)
            (Stacks.CategoryTheory.Functor.prodObjMk (P := P) x y)
        rw [← hAdd]
        erw [P.map_comp_apply, hProdPt]
        rfl }

/-- Natural isomorphism between the project's `ringedInverseImage f` and StacksFrontier's
`(geometricMorphismToMorphismOfTopoi f).inverseImageRing`. -/
private noncomputable def ringedInverseImageIsoInverseImageRing
    {C D : Type u} [Category.{u} C] [Category.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) :
    Sheaf.ringedInverseImage f ≅ (geometricMorphismToMorphismOfTopoi f).inverseImageRing :=
  NatIso.ofComponents (fun O =>
    { hom := ⟨{ app := fun X =>
                  @CommRingCat.ofHom
                    (((Sheaf.ringedInverseImage f).obj O).obj.obj X)
                    (((geometricMorphismToMorphismOfTopoi f).inverseImageRing.obj O).obj.obj X)
                    _ _
                    (ringedInverseImage_sections_eq_inverseImageRing f O X).toRingHom
                naturality := fun {X Y} g => by
                  ext x
                  rfl }⟩
      inv := ⟨{ app := fun X =>
                  @CommRingCat.ofHom
                    (((geometricMorphismToMorphismOfTopoi f).inverseImageRing.obj O).obj.obj X)
                    (((Sheaf.ringedInverseImage f).obj O).obj.obj X)
                    _ _
                    (ringedInverseImage_sections_eq_inverseImageRing f O X).symm.toRingHom
                naturality := fun {X Y} g => by
                  ext x
                  rfl }⟩
      hom_inv_id := by
        apply Sheaf.hom_ext
        ext X x
        rfl
      inv_hom_id := by
        apply Sheaf.hom_ext
        ext X x
        rfl })
    (fun {O₁ O₂} α => by
      apply Sheaf.hom_ext
      ext X x
      exact (congrArg (fun m => m.hom.app X x)
        ((geometricMorphismToMorphismOfTopoi f).inverseImageRing_map_forget α)).symm)

/-- Transport `IsCotangentAcyclicAt` along an isomorphism of arrows in `Sheaf K CommRingCat`. -/
private theorem isCotangentAcyclicAt_of_iso
    {D : Type u} [SmallCategory D] {K : GrothendieckTopology D}
    {R₀ R R₀' R' : Sheaf K CommRingCat.{u}}
    {g : R₀ ⟶ R} {g' : R₀' ⟶ R'}
    (e₀ : R₀ ≅ R₀') (e₁ : R ≅ R') (hsq : e₀.hom ≫ g' = g ≫ e₁.hom)
    (Φ : K.Point.{u})
    (h : Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u} g Φ) :
    Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u} g' Φ := by
  obtain ⟨A₀, A, hA₀, hA, hAlg, f₀, f₁, hcomm, hacyc⟩ := h
  let iso₀ := ((Φ.presheafFiber (A := CommRingCat.{u})).mapIso
    ((sheafToPresheaf K CommRingCat.{u}).mapIso e₀)).commRingCatIsoToRingEquiv
  let iso₁ := ((Φ.presheafFiber (A := CommRingCat.{u})).mapIso
    ((sheafToPresheaf K CommRingCat.{u}).mapIso e₁)).commRingCatIsoToRingEquiv
  refine ⟨A₀, A, hA₀, hA, hAlg, iso₀.symm.trans f₀, iso₁.symm.trans f₁, ?_, hacyc⟩
  intro x
  have h1 : (Φ.presheafFiber (A := CommRingCat.{u})).map g.hom (iso₀.symm x) =
      iso₁.symm ((Φ.presheafFiber (A := CommRingCat.{u})).map g'.hom x) := by
    have hsq' : e₀.inv ≫ g = g' ≫ e₁.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have := ConcreteCategory.congr_hom
      ((Φ.presheafFiber (A := CommRingCat.{u})).map_comp e₀.inv.hom g.hom |>.symm.trans
        ((congrArg (fun m => (Φ.presheafFiber (A := CommRingCat.{u})).map m.hom) hsq').trans
          ((Φ.presheafFiber (A := CommRingCat.{u})).map_comp g'.hom e₁.inv.hom))) x
    exact this
  change f₁ (iso₁.symm ((Φ.presheafFiber (A := CommRingCat.{u})).map g'.hom x)) =
    algebraMap A₀ A (f₀ (iso₀.symm x))
  rw [← h1]
  exact hcomm (iso₀.symm x)

/-- If `L_{R/R₀}` is acyclic on `(C, J)` and `f : GeometricMorphism J K`, then
`(ringedInverseImage f).map g` is cotangent-acyclic at every point `Φ` of `(D, K)`. -/
public theorem isCotangentAcyclicAt_ringedInverseImage_of_acyclic
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K)
    {R₀ R : Sheaf J CommRingCat.{u}} (g : R₀ ⟶ R)
    (hg : (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J g).Acyclic)
    (Φ : K.Point.{u}) :
    Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u}
      ((Sheaf.ringedInverseImage f).map g) Φ := by
  let fTop := geometricMorphismToMorphismOfTopoi f
  have : PreservesFiniteLimits fTop.inverseImage := f.preservesFiniteLimits
  let p : Stacks.PointOfTopos.{u} J :=
    fTop.compPoint (Stacks.CategoryTheory.GrothendieckTopology.Point.pointOfTopos Φ)
  let Ψ : J.Point.{u} := p.sitePoint
  let e : Ψ.sheafFiber (A := Type u) ≅ fTop.inverseImage ⋙ Φ.sheafFiber (A := Type u) :=
    p.sheafFiberIsoInverseImage
  have hΨ : Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u} g Ψ :=
    isCotangentAcyclicAt_of_acyclic_cotangentComplex J g hg Ψ
  have hfTop : Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u}
      (fTop.inverseImageRing.map g) Φ := by
    obtain ⟨A₀, A, hA₀, hA, hAlg, e₀, e₁, hcomm, hacyc⟩ := hΨ
    let stalkIso (X : Sheaf J CommRingCat.{u}) :
        (Ψ.presheafFiber (A := CommRingCat.{u})).obj X.obj ≃+*
          (Φ.presheafFiber (A := CommRingCat.{u})).obj (fTop.inverseImageRing.obj X).obj :=
      (Stacks.commRingPresheafFiberIso Ψ X.obj).symm.ringCatIsoToRingEquiv.trans
        ((Stacks.Sheaves.StalkInverseImage.stalkRingEquiv fTop
            (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X) Φ Ψ e).trans
          (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj X).obj).ringCatIsoToRingEquiv)
    refine ⟨A₀, A, hA₀, hA, hAlg, (stalkIso R₀).symm.trans e₀, (stalkIso R).symm.trans e₁, ?_, hacyc⟩
    intro y
    have hnat : ∀ x, stalkIso R ((Ψ.presheafFiber (A := CommRingCat.{u})).map g.hom x) =
        (Φ.presheafFiber (A := CommRingCat.{u})).map (fTop.inverseImageRing.map g).hom (stalkIso R₀ x) := by
      intro x
      obtain ⟨z, hz⟩ := (Stacks.Sheaves.StalkTransport.bijective_ringStalkComparison Ψ
        (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R₀)).2
        ((Stacks.commRingPresheafFiberIso Ψ R₀.obj).symm.ringCatIsoToRingEquiv x)
      have hx : x = (Stacks.commRingPresheafFiberIso Ψ R₀.obj).ringCatIsoToRingEquiv
          (Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
            (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} R₀) z) := by
        rw [hz]
        exact (RingEquiv.apply_symm_apply _ x).symm
      rw [hx]
      have hL1 := Stacks.Sheaves.StalkTransport.commRingFiber_map_ringStalkComparison Ψ g z
      have hR1 := Stacks.Sheaves.StalkTransport.commRingFiber_map_ringStalkComparison Φ
        (fTop.inverseImageRing.map g) (e.hom.app _ z)
      have hNatE := congrArg (fun η => η z)
        (e.hom.naturality ((sheafCompose J (forget CommRingCat.{u})).map g))
      have hForget := fTop.inverseImageRing_map_forget g
      have hStalkApp : ∀ (X : Sheaf J CommRingCat.{u})
          (w : (Ψ.presheafFiber (A := RingCat.{u})).obj
            (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X).obj),
          stalkIso X ((Stacks.commRingPresheafFiberIso Ψ X.obj).ringCatIsoToRingEquiv w) =
          (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj X).obj).ringCatIsoToRingEquiv
            (Stacks.Sheaves.StalkInverseImage.stalkRingMap fTop
              (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X) Φ Ψ e w) := by
        intro X w
        change (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj X).obj).ringCatIsoToRingEquiv
            (Stacks.Sheaves.StalkInverseImage.stalkRingMap fTop
              (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} X) Φ Ψ e
              ((Stacks.commRingPresheafFiberIso Ψ X.obj).inv
                ((Stacks.commRingPresheafFiberIso Ψ X.obj).hom w))) = _
        congr 2
        exact ConcreteCategory.congr_hom (Stacks.commRingPresheafFiberIso Ψ X.obj).hom_inv_id w
      erw [hL1, hStalkApp R, hStalkApp R₀]
      erw [Stacks.Sheaves.StalkInverseImage.stalkRingMap_ringStalkComparison,
        Stacks.Sheaves.StalkInverseImage.stalkRingMap_ringStalkComparison]
      erw [hR1]
      congr 2
      rw [hForget]
      exact hNatE
    have hy := congrArg (stalkIso R).symm (hnat ((stalkIso R₀).symm y))
    rw [RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply] at hy
    change e₁ ((stalkIso R).symm
        ((Φ.presheafFiber (A := CommRingCat.{u})).map (fTop.inverseImageRing.map g).hom y)) =
      algebraMap A₀ A (e₀ ((stalkIso R₀).symm y))
    rw [← hy]
    exact hcomm ((stalkIso R₀).symm y)
  let eIso := ringedInverseImageIsoInverseImageRing f
  exact isCotangentAcyclicAt_of_iso (eIso.app R₀).symm (eIso.app R).symm (by simp) Φ hfTop

/-- The inverse image of a constant sheaf of commutative rings along a geometric morphism is
isomorphic to the constant sheaf of commutative rings on the target site, assuming the target
site has a conservative family of points. -/
private theorem isIso_constantRingedToposHom_fSharpInverseImage
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (Λ : CommRingCat.{u})
    {P : ObjectProperty K.Point.{u}} (hP : P.IsConservativeFamilyOfPoints) :
    IsIso (Stacks.MorphismOfTopoi.constantRingedToposHom Λ (geometricMorphismToMorphismOfTopoi f)).fSharpInverseImage := by
  let fTop := geometricMorphismToMorphismOfTopoi f
  have : PreservesFiniteLimits fTop.inverseImage := f.preservesFiniteLimits
  let cHom := (Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop).fSharpInverseImage
  have hForgetIso : IsIso ((sheafCompose K (forget CommRingCat.{u})).map cHom) := by
    have : ∀ Φ : P.FullSubcategory,
        IsIso ((Φ.obj.sheafFiber (A := Type u)).map ((sheafCompose K (forget CommRingCat.{u})).map cHom)) := by
      rintro ⟨Φ, hΦ⟩
      let p : Stacks.PointOfTopos.{u} J :=
        fTop.compPoint (Stacks.CategoryTheory.GrothendieckTopology.Point.pointOfTopos Φ)
      let Ψ : J.Point.{u} := p.sitePoint
      let e : Ψ.sheafFiber (A := Type u) ≅ fTop.inverseImage ⋙ Φ.sheafFiber (A := Type u) :=
        p.sheafFiberIsoInverseImage
      let ΛJ : Sheaf J CommRingCat.{u} := (Stacks.AlgebraicGeometry.RingedSite.constant J Λ).O
      let ΛK : Sheaf K CommRingCat.{u} := (Stacks.AlgebraicGeometry.RingedSite.constant K Λ).O
      let stalkEquiv :
          (Ψ.sheafFiber (A := CommRingCat.{u})).obj ΛJ ≃+*
            (Φ.sheafFiber (A := CommRingCat.{u})).obj (fTop.inverseImageRing.obj ΛJ) :=
        (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).symm.ringCatIsoToRingEquiv.trans
          ((Stacks.Sheaves.StalkInverseImage.stalkRingEquiv fTop
              (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ) Φ Ψ e).trans
            (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj ΛJ).obj).ringCatIsoToRingEquiv)
      let stalkIso :
          (Ψ.sheafFiber (A := CommRingCat.{u})).obj ΛJ ≅
            (Φ.sheafFiber (A := CommRingCat.{u})).obj (fTop.inverseImageRing.obj ΛJ) :=
        stalkEquiv.toCommRingCatIso
      have hComp : (Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv ≫
          stalkIso.hom ≫ (Φ.sheafFiber (A := CommRingCat.{u})).map cHom ≫
          (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom = 𝟙 Λ := by
        ext a
        obtain ⟨eΨ⟩ := Ψ.isCofiltered.nonempty
        obtain ⟨eΦ⟩ := Φ.isCofiltered.nonempty
        let X := eΨ.1
        let x := eΨ.2
        let Y := eΦ.1
        let y := eΦ.2
        have hΨinv : (Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a =
            Ψ.toPresheafFiber X x ΛJ.obj (((toSheafify J ((Functor.const Cᵒᵖ).obj Λ)).app (op X)).hom a) := by
          rw [Ψ.sheafFiberConstantSheafIso_inv (A := CommRingCat.{u}) Λ X x]
          rfl
        have hΦinv : (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a =
            Φ.toPresheafFiber Y y ΛK.obj (((toSheafify K ((Functor.const Dᵒᵖ).obj Λ)).app (op Y)).hom a) := by
          rw [Φ.sheafFiberConstantSheafIso_inv (A := CommRingCat.{u}) Λ Y y]
          rfl
        let ptX : (Stacks.CategoryTheory.Sheaf.sectionsFunctor J (op X)).obj (⊤_ (Sheaf J (Type u))) :=
          default
        let ptY : (Stacks.CategoryTheory.Sheaf.sectionsFunctor K (op Y)).obj (⊤_ (Sheaf K (Type u))) :=
          default
        have hPtΨ : (Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a =
            (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).ringCatIsoToRingEquiv
              (Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ)
                ((Ψ.sheafFiber (A := Type u)).map
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                  (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX))) := by
          rw [hΨinv, ← Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom_apply]
          have h1 : (Ψ.sheafFiber (A := Type u)).map
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX) =
              Ψ.toPresheafFiber X x ((sheafCompose J (forget CommRingCat.{u})).obj ΛJ).obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a) := by
            exact ConcreteCategory.congr_hom
              (Ψ.toPresheafFiber_naturality
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a).hom X x) ptX
          rw [h1]
          have h2 : Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ)
                (Ψ.toPresheafFiber X x ((sheafCompose J (forget CommRingCat.{u})).obj ΛJ).obj
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a)) =
              Ψ.toPresheafFiber X x (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ).obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a) :=
            ConcreteCategory.congr_hom
              (Ψ.toPresheafFiber_presheafFiberCompIso_hom_app (forget RingCat.{u}) X x
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ).obj)
              (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a)
          have h3 : (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).ringCatIsoToRingEquiv
                (Ψ.toPresheafFiber X x (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ).obj
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a)) =
              Ψ.toPresheafFiber X x ΛJ.obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a) :=
            ConcreteCategory.congr_hom
              (Ψ.toPresheafFiber_presheafFiberCompIso_hom_app (forget₂ CommRingCat.{u} RingCat.{u}) X x
                ΛJ.obj)
              (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom J Λ (op X) a)
          exact ((congrArg (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).ringCatIsoToRingEquiv h2).trans h3).symm
        have hPtΦ : (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a =
            (Stacks.commRingPresheafFiberIso Φ ΛK.obj).ringCatIsoToRingEquiv
              (Stacks.Sheaves.StalkTransport.ringStalkComparison Φ
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛK)
                ((Φ.sheafFiber (A := Type u)).map
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a)
                  (Φ.toPresheafFiber Y y (⊤_ (Sheaf K (Type u))).obj ptY))) := by
          rw [hΦinv, ← Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom_apply]
          have h1 : (Φ.sheafFiber (A := Type u)).map
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a)
                (Φ.toPresheafFiber Y y (⊤_ (Sheaf K (Type u))).obj ptY) =
              Φ.toPresheafFiber Y y ((sheafCompose K (forget CommRingCat.{u})).obj ΛK).obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a) := by
            exact ConcreteCategory.congr_hom
              (Φ.toPresheafFiber_naturality
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a).hom Y y) ptY
          rw [h1]
          have h2 : Stacks.Sheaves.StalkTransport.ringStalkComparison Φ
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛK)
                (Φ.toPresheafFiber Y y ((sheafCompose K (forget CommRingCat.{u})).obj ΛK).obj
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a)) =
              Φ.toPresheafFiber Y y (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛK).obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a) :=
            ConcreteCategory.congr_hom
              (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (forget RingCat.{u}) Y y
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛK).obj)
              (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a)
          have h3 : (Stacks.commRingPresheafFiberIso Φ ΛK.obj).ringCatIsoToRingEquiv
                (Φ.toPresheafFiber Y y (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛK).obj
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a)) =
              Φ.toPresheafFiber Y y ΛK.obj
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a) :=
            ConcreteCategory.congr_hom
              (Φ.toPresheafFiber_presheafFiberCompIso_hom_app (forget₂ CommRingCat.{u} RingCat.{u}) Y y
                ΛK.obj)
              (Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom K Λ (op Y) a)
          exact ((congrArg (Stacks.commRingPresheafFiberIso Φ ΛK.obj).ringCatIsoToRingEquiv h2).trans h3).symm
        have hStep : ((Φ.sheafFiber (A := CommRingCat.{u})).map cHom)
            (stalkIso.hom ((Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a)) =
            (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a := by
          rw [hPtΨ, hPtΦ]
          have hS1 : stalkIso.hom ((Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).ringCatIsoToRingEquiv
              (Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ)
                ((Ψ.sheafFiber (A := Type u)).map
                  (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                  (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)))) =
              (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj ΛJ).obj).ringCatIsoToRingEquiv
                (Stacks.Sheaves.StalkTransport.ringStalkComparison Φ
                  (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} (fTop.inverseImageRing.obj ΛJ))
                  (e.hom.app _ ((Ψ.sheafFiber (A := Type u)).map
                    (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                    (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)))) := by
            dsimp only [stalkIso, stalkEquiv]
            change (Stacks.commRingPresheafFiberIso Φ (fTop.inverseImageRing.obj ΛJ).obj).ringCatIsoToRingEquiv
                (Stacks.Sheaves.StalkInverseImage.stalkRingMap fTop
                  (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ) Φ Ψ e
                  ((Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).inv
                    ((Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).hom _))) = _
            have hId : (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).inv
                ((Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).hom
                  (Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
                    (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ)
                    ((Ψ.sheafFiber (A := Type u)).map
                      (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                      (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)))) =
                Stacks.Sheaves.StalkTransport.ringStalkComparison Ψ
                  (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ)
                  ((Ψ.sheafFiber (A := Type u)).map
                    (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                    (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)) :=
              ConcreteCategory.congr_hom (Stacks.commRingPresheafFiberIso Ψ ΛJ.obj).hom_inv_id _
            erw [hId]
            rw [Stacks.Sheaves.StalkInverseImage.stalkRingMap_ringStalkComparison]
            rfl
          rw [hS1]
          have hComm := Stacks.Sheaves.StalkTransport.commRingFiber_map_ringStalkComparison Φ cHom
            (e.hom.app (Stacks.CategoryTheory.Sheaf.ringSheaf
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ))
              ((Ψ.sheafFiber (A := Type u)).map
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)))
          erw [hComm]
          congr 2
          have hNatE : e.hom.app (Stacks.CategoryTheory.Sheaf.ringSheaf
                (Stacks.SheafOfModules.Tensor.ringSheaf.{u, u, u} ΛJ))
              ((Ψ.sheafFiber (A := Type u)).map
                (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a)
                (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)) =
              (Φ.sheafFiber (A := Type u)).map
                (fTop.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a))
                (e.hom.app (⊤_ (Sheaf J (Type u)))
                  (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)) :=
            ConcreteCategory.congr_hom
              (e.hom.naturality (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a))
              (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)
          rw [hNatE]
          have hLaw := congrArg (fun m => (Φ.sheafFiber (A := Type u)).map m
              (e.hom.app (⊤_ (Sheaf J (Type u)))
                (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)))
            (Stacks.MorphismOfTopoi.map_constantSectionHom_comp_fSharpInverseImageRing Λ fTop a)
          have hTermEq : (Φ.sheafFiber (A := Type u)).map fTop.inverseImageTerminalIso.hom
              (e.hom.app (⊤_ (Sheaf J (Type u)))
                (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)) =
              Φ.toPresheafFiber Y y (⊤_ (Sheaf K (Type u))).obj ptY := by
            have : Subsingleton ((Φ.sheafFiber (A := Type u)).obj (⊤_ (Sheaf K (Type u)))) := by
              have : PreservesFiniteLimits (Φ.sheafFiber (A := Type u)) :=
                Stacks.CategoryTheory.GrothendieckTopology.Point.sheafFiber_leftExact Φ
              exact ((Limits.PreservesTerminal.iso (Φ.sheafFiber (A := Type u)) ≪≫
                Limits.Types.terminalIso).toEquiv).subsingleton
            exact Subsingleton.elim _ _
          have hL : (Φ.sheafFiber (A := Type u)).map ((sheafCompose K (forget CommRingCat.{u})).map cHom)
              ((Φ.sheafFiber (A := Type u)).map
                (fTop.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a))
                (e.hom.app (⊤_ (Sheaf J (Type u)))
                  (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX))) =
              (Φ.sheafFiber (A := Type u)).map
                (fTop.inverseImage.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom J Λ a) ≫
                  (sheafCompose K (forget RingCat.{u})).map
                    (Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop).fSharpInverseImageRing)
                (e.hom.app (⊤_ (Sheaf J (Type u)))
                  (Ψ.toPresheafFiber X x (⊤_ (Sheaf J (Type u))).obj ptX)) := by
            have hEqRing : (sheafCompose K (forget CommRingCat.{u})).map cHom =
                (sheafCompose K (forget RingCat.{u})).map
                  (Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop).fSharpInverseImageRing := by
              apply (fTop.adj.homEquiv _ _).injective
              have hA : fTop.adj.homEquiv _ _ ((sheafCompose K (forget CommRingCat.{u})).map cHom) =
                  (sheafCompose J (forget CommRingCat.{u})).map
                    (Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop).fSharp := by
                erw [← fTop.ringAdjunction_homEquiv_forget]
                exact congrArg (sheafCompose J (forget CommRingCat.{u})).map
                  ((fTop.ringAdjunction.homEquiv _ _).apply_symm_apply _)
              have hB := Stacks.AlgebraicGeometry.RingedToposHom.fSharpInverseImageRing_adjunct
                (Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop)
              exact hA.trans hB
            erw [(Φ.sheafFiber (A := Type u)).map_comp, hEqRing]
            rfl
          rw [hL, hLaw, (Φ.sheafFiber (A := Type u)).map_comp]
          exact congrArg ((Φ.sheafFiber (A := Type u)).map
            (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a)) hTermEq
        change (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom
          (((Φ.sheafFiber (A := CommRingCat.{u})).map cHom)
            (stalkIso.hom ((Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv a))) = a
        rw [hStep]
        exact Iso.inv_hom_id_apply (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ) a
      have hIsoCR : IsIso ((Φ.sheafFiber (A := CommRingCat.{u})).map cHom) := by
        have h1 : IsIso ((Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv ≫
            stalkIso.hom ≫ (Φ.sheafFiber (A := CommRingCat.{u})).map cHom ≫
            (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom) := by
          rw [hComp]; infer_instance
        have h2 : IsIso (stalkIso.hom ≫ (Φ.sheafFiber (A := CommRingCat.{u})).map cHom ≫
            (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom) :=
          @IsIso.of_isIso_comp_left _ _ _ _ _
            (Ψ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).inv _ inferInstance h1
        have h3 : IsIso ((Φ.sheafFiber (A := CommRingCat.{u})).map cHom ≫
            (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom) :=
          @IsIso.of_isIso_comp_left _ _ _ _ _ stalkIso.hom _ inferInstance h2
        exact @IsIso.of_isIso_comp_right _ _ _ _ _ _
          (Φ.sheafFiberConstantSheafIso (A := CommRingCat.{u}) Λ).hom inferInstance h3
      have : IsIso ((Φ.presheafFiber (A := CommRingCat.{u})).map ((sheafToPresheaf K CommRingCat.{u}).map cHom)) :=
        hIsoCR
      exact (NatIso.isIso_map_iff (Functor.isoWhiskerLeft (sheafToPresheaf K CommRingCat.{u})
        (Φ.presheafFiberCompIso (forget CommRingCat.{u}))) cHom).2
        (Functor.map_isIso (forget CommRingCat.{u}) _)
    exact hP.jointlyReflectIsomorphisms_type.isIso _
  have hAppIso : ∀ U : Dᵒᵖ, IsIso (cHom.hom.app U) := fun U => by
    have hU : IsIso ((forget CommRingCat.{u}).map (cHom.hom.app U)) :=
      ((evaluation Dᵒᵖ (Type u)).obj U).map_isIso
        ((sheafToPresheaf K (Type u)).map ((sheafCompose K (forget CommRingCat.{u})).map cHom))
    exact isIso_of_reflects_iso (cHom.hom.app U) (forget CommRingCat.{u})
  have : IsIso ((sheafToPresheaf K CommRingCat.{u}).map cHom) := NatIso.isIso_of_isIso_app cHom.hom
  exact isIso_of_reflects_iso cHom (sheafToPresheaf K CommRingCat.{u})

/-- Isomorphism `(ringedInverseImage f).obj Λ_J ≅ Λ_K` for a constant sheaf of commutative rings. -/
public noncomputable def constantRingPullbackIso
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (Λ : CommRingCat.{u})
    {P : ObjectProperty K.Point.{u}} (hP : P.IsConservativeFamilyOfPoints) :
    (Sheaf.ringedInverseImage f).obj
        ((presheafToSheaf J CommRingCat.{u}).obj ((Functor.const Cᵒᵖ).obj Λ)) ≅
      (presheafToSheaf K CommRingCat.{u}).obj ((Functor.const Dᵒᵖ).obj Λ) :=
  (ringedInverseImageIsoInverseImageRing f).app _ ≪≫
    @asIso _ _ _ _
      (Stacks.MorphismOfTopoi.constantRingedToposHom Λ (geometricMorphismToMorphismOfTopoi f)).fSharpInverseImage
      (isIso_constantRingedToposHom_fSharpInverseImage f Λ hP)

/-- The adjoint transpose of `(constantRingPullbackIso f Λ hP).hom ≫ ψ`, evaluated on a constant
section `a ∈ Λ` over `T`, equals `f.R` applied to the global section `a̲ ≫ ψ` evaluated at the
unique section of the terminal sheaf. -/
public theorem constantRingPullbackIso_transpose_forget
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (f : GeometricMorphism J K) (Λ : CommRingCat.{u})
    {P : ObjectProperty K.Point.{u}} (hP : P.IsConservativeFamilyOfPoints)
    {O : Sheaf K CommRingCat.{u}}
    (ψ : (presheafToSheaf K CommRingCat.{u}).obj ((Functor.const Dᵒᵖ).obj Λ) ⟶ O)
    (T : Cᵒᵖ) (a : Λ) (t : (f.R.obj (⊤_ (Sheaf K (Type u)))).obj.obj T) :
    ((sheafCompose J (forget CommRingCat.{u})).map
      ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv _ _
        ((constantRingPullbackIso f Λ hP).hom ≫ ψ))).hom.app T
      (((toSheafify J ((Functor.const Cᵒᵖ).obj Λ)).app T).hom a) =
    (f.R.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a ≫
      (sheafCompose K (forget CommRingCat.{u})).map ψ)).hom.app T t := by
  let fTop := geometricMorphismToMorphismOfTopoi f
  let hHom := Stacks.MorphismOfTopoi.constantRingedToposHom Λ fTop
  rw [Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_homEquiv_forget, Functor.map_comp]
  erw [Adjunction.homEquiv_naturality_right]
  have h1 : f.adj.homEquiv _ _ ((sheafCompose K (forget CommRingCat.{u})).map
      (constantRingPullbackIso f Λ hP).hom) =
      (sheafCompose J (forget CommRingCat.{u})).map hHom.fSharp := by
    have hEq : (sheafCompose K (forget CommRingCat.{u})).map (constantRingPullbackIso f Λ hP).hom =
        (sheafCompose K (forget CommRingCat.{u})).map hHom.fSharpInverseImage := by
      apply Sheaf.hom_ext
      ext X x
      dsimp only [constantRingPullbackIso, ringedInverseImageIsoInverseImageRing, asIso,
        Iso.trans_hom, NatIso.ofComponents_hom_app]
      rfl
    rw [hEq]
    erw [← fTop.ringAdjunction_homEquiv_forget]
    exact congrArg (sheafCompose J (forget CommRingCat.{u})).map
      ((fTop.ringAdjunction.homEquiv _ _).apply_symm_apply hHom.fSharp)
  erw [h1]
  have h2 := Stacks.MorphismOfTopoi.fSharp_app_constantSectionRingHom Λ fTop T a
  rw [Stacks.AlgebraicGeometry.RingedSite.constantSectionRingHom_apply] at h2
  change ((f.R.map ((sheafCompose K (forget CommRingCat.{u})).map ψ)).hom.app T)
      (((hHom.fSharp.hom.app T).hom (((toSheafify J ((Functor.const Cᵒᵖ).obj Λ)).app T).hom a))) = _
  let _ : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  have ht : (default : (fTop.pushforward ⋙ Stacks.CategoryTheory.Sheaf.sectionsFunctor J T).obj
      (⊤_ (Sheaf K (Type u)))) = t := Subsingleton.elim _ _
  erw [h2]
  have hmap : (f.R.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a ≫
      (sheafCompose K (forget CommRingCat.{u})).map ψ)).hom.app T t =
    (f.R.map ((sheafCompose K (forget CommRingCat.{u})).map ψ)).hom.app T
      ((f.R.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a)).hom.app T t) := by
    erw [f.R.map_comp]
    rfl
  rw [hmap]
  exact congrArg ((f.R.map ((sheafCompose K (forget CommRingCat.{u})).map ψ)).hom.app T)
    (congrArg ((f.R.map (Stacks.AlgebraicGeometry.RingedSite.constantSectionHom K Λ a)).hom.app T) ht)

end GeometricMorphismTransfer

section ConservativePointsAndTower

/-- Images of a conservative family of points along a dense subsite functor form a conservative
family of points of the ambient site. -/
public theorem isConservativeFamilyOfPoints_denseSubsite
    {C : Type (u + 1)} [Category.{u} C] {D : Type (u + 1)} [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (F : C ⥤ D) [F.IsDenseSubsite J K]
    {I : Type*} (φ : I → J.Point.{u + 1})
    (hφ : (ObjectProperty.ofObj φ).IsConservativeFamilyOfPoints) :
    (ObjectProperty.ofObj (fun i => (φ i).map F K)).IsConservativeFamilyOfPoints := by
  refine ⟨⟨fun {G₁ G₂} f hf => ?_⟩⟩
  let E := Stacks.sheafEquivOfIsDenseSubsite J K F (Type (u + 1))
  let g := E.inverse.map f
  have : ∀ Φ : (ObjectProperty.ofObj φ).FullSubcategory,
      IsIso ((Φ.obj.sheafFiber (A := Type (u + 1))).map g) := by
    rintro ⟨Φ, ⟨i⟩⟩
    exact (NatIso.isIso_map_iff (Functor.isoWhiskerLeft (sheafToPresheaf K (Type (u + 1)))
      ((φ i).presheafFiberMapIso F K (Type (u + 1)))) f).1
        (hf ⟨(φ i).map F K, ObjectProperty.ofObj_apply _ i⟩)
  have : IsIso g := hφ.jointlyReflectIsomorphisms_type.isIso g
  exact isIso_of_reflects_iso f E.inverse

/-- If `g : A ⟶ B` is cotangent-acyclic on a conservative family of points of `(C, J)`, then
vanishing of `H^i(L_{D/A})` implies vanishing of `H^i(L_{D/B})`. -/
public theorem isZero_homology_cotangentComplex_of_tower_acyclic
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    {A B D : Sheaf J CommRingCat.{u}} (g : A ⟶ B) (h : B ⟶ D)
    {P : ObjectProperty J.Point.{u}}
    (hP : P.IsConservativeFamilyOfPoints)
    (hacyc : ∀ Φ, P Φ → Stacks.CategoryTheory.Sheaf.IsCotangentAcyclicAt.{u, u, u} g Φ)
    (i : ℤ)
    (hgh : IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J (g ≫ h)).homology i)) :
    IsZero ((Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J h).homology i) := by
  have := Stacks.CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat.{u, u, u} J
  have := Stacks.CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat.{u, u, u} J
  let := HasDerivedCategory.standard (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J D)
  have hzBase : IsZero (DerivedCategory.Q.obj
      (Stacks.CategoryTheory.Sheaf.baseChangedCotangentComplex.{u, u, u} J g h)) :=
    Stacks.CategoryTheory.Sheaf.isZero_Q_obj_baseChangedCotangentComplex_of_isCotangentAcyclicAt
      g hP hacyc h
  obtain ⟨δ, hT⟩ := Stacks.CategoryTheory.Sheaf.exists_distTriang_towerCotangent.{u, u, u} J g h
  have : IsIso (DerivedCategory.Q.map
      (Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u, u, u} J g h)) :=
    (Pretriangulated.Triangle.isZero₁_iff_isIso₂ _ hT).1 hzBase
  let eDer := (DerivedCategory.homologyFunctor (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J D) i).mapIso
    (asIso (DerivedCategory.Q.map
      (Stacks.CategoryTheory.Sheaf.towerCotangentChangeOfBase.{u, u, u} J g h)))
  let eHom := ((DerivedCategory.homologyFunctorFactors
      (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J D) i).app
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J (g ≫ h))).symm ≪≫
    eDer ≪≫
    (DerivedCategory.homologyFunctorFactors
      (Stacks.CategoryTheory.Sheaf.targetModules.{u, u, u} J D) i).app
      (Stacks.CategoryTheory.Sheaf.cotangentComplex.{u, u, u} J h)
  exact hgh.of_iso eHom.symm

end ConservativePointsAndTower

end HodgeAtoms.Stack
