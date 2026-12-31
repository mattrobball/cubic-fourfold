module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.face_ring_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.sectionPairRingEvaluation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import StacksFrontier.AlgebraicGeometry.Simplicial.ComponentRingedTopos.QuasicoherentCartesian
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeExtensions
import StacksFrontier.AlgebraicGeometry.Stacks.Quasicoherent.FlatBaseChangeSheafProperty
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import StacksFrontier.CategoryTheory.Sites.Localization.SlicePostContinuous
import StacksFrontier.CategoryTheory.Sites.SlicePost.IntoSlice

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

local notation "Level" X:arg => StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)
local notation "Chart" X:arg => AlgebraicSpaceEtaleObject (Level X)
local notation "Ring" X:arg => structureSheafCommRing (Level X)
local notation "Incl" D:arg n:arg => SimplicialSpaceEtaleSite.degreeInclusion D n
local notation "SpaceMap" f:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom f : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)
local notation "EtMap" X:arg Y:arg f:arg =>
  inducedEtaleRingedToposMorphism (SpaceMap f)
    (algebraicSpace_isDeligneMumford Y) (algebraicSpace_isDeligneMumford X)


set_option backward.isDefEq.respectTransparency false in
/-- The concrete section condition in `simplicialFaceCartesian` determines the
morphism: two morphisms from the module pullback satisfying it are equal. -/
@[blueprint "face_cartesian_hom_eq_of_condition"]
private theorem faceCartesianHom_eq_of_condition {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {M : SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
    let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
    ∀ {a b : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ⟶ Mk},
      (let t := modulePullbackMateOnTypes g Mn Mk a
      let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
      let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
      ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
        (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : M.val.obj (op ((Incl D n).obj W)),
        let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
        ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
          (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x) →
      (let t := modulePullbackMateOnTypes g Mn Mk b
      let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
      let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
      ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
        (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : M.val.obj (op ((Incl D n).obj W)),
        let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
        ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
          (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x) →
      a = b := by
  intro g Mn Mk a b h₁ h₂
  dsimp only at h₁ h₂
  have key : ∀ (W : Chart (D.obj n)) (y : Mn.val.obj (op W)),
      (modulePullbackMateOnTypes g Mn Mk a).hom.app (op W) y =
        (modulePullbackMateOnTypes g Mn Mk b).hom.app (op W) y := by
    intro W y
    apply evaluateDirectImageSection_ext g.geometric
    intro U p
    set σ := sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W with hσdef
    haveI : IsIso σ := relativeCechSquareAugmentation_sectionPairs_isIso _ _ _ _
    have hsurj : Function.Surjective (σ.hom.app (op U)) :=
      (Function.bijective_iff_has_inverse.mpr ⟨(inv σ).hom.app (op U), fun x => by
        have h := congrArg (fun m => m.hom.app (op U) x) (IsIso.hom_inv_id σ)
        simpa using h, fun x => by
        have h := congrArg (fun m => m.hom.app (op U) x) (IsIso.inv_hom_id σ)
        simpa using h⟩).surjective
    obtain ⟨q, hq⟩ := hsurj p
    obtain ⟨f, hf1, hf2⟩ : ∃ f : (Incl D k).obj U ⟶ (Incl D n).obj W,
        f.hom.right = φ ∧ f.hom.left = q.1 := by
      refine ⟨ObjectProperty.homMk ⟨q.1, φ, ?_⟩, rfl, rfl⟩
      apply InducedCategory.hom_ext
      ext A x
      exact Discrete.eq_of_hom ((q.2.hom.as.app (.mk A)).toNatTrans.app ⟨⟨x⟩⟩)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : M.val.obj (op ((Incl D n).obj W)),
        ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).inv.val.app
          (op W) x₀ = y := by
      refine ⟨((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).hom.val.app
        (op W) y, ?_⟩
      have h := congrArg (fun m => m.val.app (op W) y)
        ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M).hom_inv_id
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.comp_apply] at h
      exact h
    have h1 := h₁ W U f hf1 q hf2 x₀
    have h2 := h₂ W U f hf1 q hf2 x₀
    rw [hx₀] at h1 h2
    have hinj : Function.Injective
        (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M).hom.val.app
          (op U)) := by
      intro s t hst
      have hs := congrArg (fun m => m.val.app (op U) s)
        ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M).hom_inv_id
      have ht := congrArg (fun m => m.val.app (op U) t)
        ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M).hom_inv_id
      simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app,
        ModuleCat.comp_apply] at hs ht
      exact hs.symm.trans ((congrArg
        (((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M).inv.val.app
          (op U)) hst).trans ht)
    have h3 := hinj (h1.trans h2.symm)
    rw [← hσdef] at h3
    rwa [hq] at h3
  refine Equiv.injective ((modulePullbackDirectImageAdjunction _ _ g).homEquiv _ _) ?_
  refine Functor.Faithful.map_injective (F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj n))) ⋙
    sheafCompose (etaleTopology (Level (D.obj n))) (forget AddCommGrpCat.{u + 1})) ?_
  ext W y
  have hinj : Function.Injective
      (((eqToIso (moduleDirectImage_comp_underlying g)).hom.app Mk).hom.app W) :=
    (Function.bijective_iff_has_inverse.mpr
      ⟨((eqToIso (moduleDirectImage_comp_underlying g)).inv.app Mk).hom.app W, fun x => by
        have h := congrArg (fun m => m.hom.app W x)
          (Iso.hom_inv_id ((eqToIso (moduleDirectImage_comp_underlying g)).app Mk))
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        exact h, fun x => by
        have h := congrArg (fun m => m.hom.app W x)
          (Iso.inv_hom_id ((eqToIso (moduleDirectImage_comp_underlying g)).app Mk))
        simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
        exact h⟩).injective
  apply hinj
  have h1 := congrFun (congrArg (fun m => m.hom.app W)
    (modulePullbackMateOnTypes_apply g Mn Mk a)) y
  have h2 := congrFun (congrArg (fun m => m.hom.app W)
    (modulePullbackMateOnTypes_apply g Mn Mk b)) y
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at h1 h2
  exact h1.symm.trans ((key W.unop y).trans h2)

set_option backward.isDefEq.respectTransparency false in
/-- Cartesianness along a face with exact (finite-limit preserving) module
pullback is closed under kernels, cokernels and extensions: if `M` and `N` are
cartesian along `φ` and the module pullback along the small étale ringed
morphism of `D(φ)` preserves finite limits, then the kernel and cokernel of any
map `M ⟶ N` are cartesian along `φ`, and the middle term of a short exact
sequence with cartesian ends is cartesian along `φ`. -/
@[blueprint "face_cartesian_closure"]
theorem face_cartesian_closure {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    [PreservesFiniteLimits (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ)))] :
    (∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} (f : M ⟶ N)
      (kk : KernelFork f), IsLimit kk →
      simplicialFaceCartesian φ M → simplicialFaceCartesian φ N →
      simplicialFaceCartesian φ kk.pt) ∧
    (∀ {M N : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))} (f : M ⟶ N)
      (cc : CokernelCofork f), IsColimit cc →
      simplicialFaceCartesian φ M → simplicialFaceCartesian φ N →
      simplicialFaceCartesian φ cc.pt) ∧
    (∀ (S : ShortComplex (SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))),
      S.ShortExact → simplicialFaceCartesian φ S.X₁ → simplicialFaceCartesian φ S.X₃ →
      simplicialFaceCartesian φ S.X₂) := by
  letI : PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
    exactFunctor.preservesFiniteLimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
  letI : PreservesFiniteColimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
    exactFunctor.preservesFiniteColimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D n)
  letI : PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D k) :=
    exactFunctor.preservesFiniteLimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D k)
  letI : PreservesFiniteColimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D k) :=
    exactFunctor.preservesFiniteColimits
      (SimplicialSpaceEtaleSite.degreeModuleRestriction_exactFunctor D k)
  letI adjG : (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
        (EtMap (D.obj k) (D.obj n) (D.map φ))) ⊣
      moduleDirectImage (EtMap (D.obj k) (D.obj n) (D.map φ)) :=
    modulePullbackDirectImageAdjunction (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ))
  letI : (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ))).IsLeftAdjoint := adjG.isLeftAdjoint
  letI : (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ))).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  letI : (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ))).Additive :=
    Functor.additive_of_preserves_binary_products _
  letI : PreservesColimits (modulePullback (Ring (D.obj n)) (Ring (D.obj k))
      (EtMap (D.obj k) (D.obj n) (D.map φ))) :=
    adjG.leftAdjoint_preservesColimits
  obtain ⟨τ, hτ⟩ := simplicialModule_faceMap (D := D) φ (faceCartesianRingCompat (D := D) φ)
  have hchar : ∀ M : SheafOfModules.{u + 1}
        (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
      simplicialFaceCartesian φ M ↔ IsIso (τ.app M) := by
    intro M
    constructor
    · intro hM
      rw [simplicialFaceCartesian_iff] at hM
      obtain ⟨e, he⟩ := hM
      have heq : e.hom = τ.app M := by
        have h := faceCartesianHom_eq_of_condition (D := D) φ (a := e.hom) (b := τ.app M) he (hτ M)
        simpa using h
      rw [← heq]
      infer_instance
    · intro hIso
      haveI := hIso
      rw [simplicialFaceCartesian_iff]
      refine ⟨asIso (τ.app M), ?_⟩
      simpa using hτ M
  refine ⟨?_, ?_, ?_⟩
  · intro M N f kk hkk hM hN
    haveI : IsIso (τ.app M) := (hchar M).mp hM
    haveI : IsIso (τ.app N) := (hchar N).mp hN
    apply (hchar kk.pt).mpr
    have hG : IsLimit (((SimplicialSpaceEtaleSite.degreeModuleRestriction D n) ⋙
        modulePullback (Ring (D.obj n)) (Ring (D.obj k))
          (EtMap (D.obj k) (D.obj n) (D.map φ))).mapCone kk) :=
      (kk.isLimitMapConeEquiv _).symm (KernelFork.mapIsLimit kk hkk _)
    have hH : IsLimit ((SimplicialSpaceEtaleSite.degreeModuleRestriction D k).mapCone kk) :=
      (kk.isLimitMapConeEquiv _).symm (KernelFork.mapIsLimit kk hkk _)
    exact Stacks.CategoryTheory.NatTrans.isIso_app_of_isLimit_mapCone τ hG hH (fun j => by
      cases j with
      | zero => simpa using (hchar M).mp hM
      | one => simpa using (hchar N).mp hN)
  · intro M N f cc hcc hM hN
    haveI : IsIso (τ.app M) := (hchar M).mp hM
    haveI : IsIso (τ.app N) := (hchar N).mp hN
    apply (hchar cc.pt).mpr
    have hG : IsColimit (((SimplicialSpaceEtaleSite.degreeModuleRestriction D n) ⋙
        modulePullback (Ring (D.obj n)) (Ring (D.obj k))
          (EtMap (D.obj k) (D.obj n) (D.map φ))).mapCocone cc) :=
      (cc.isColimitMapCoconeEquiv _).symm (CokernelCofork.mapIsColimit cc hcc _)
    have hH : IsColimit ((SimplicialSpaceEtaleSite.degreeModuleRestriction D k).mapCocone cc) :=
      (cc.isColimitMapCoconeEquiv _).symm (CokernelCofork.mapIsColimit cc hcc _)
    exact Stacks.CategoryTheory.isIso_app_of_isColimit τ hG hH (fun k => by
      cases k with
      | zero => simpa using (hchar M).mp hM
      | one => simpa using (hchar N).mp hN)
  · intro S hS h1 h3
    haveI : IsIso (τ.app S.X₁) := (hchar S.X₁).mp h1
    haveI : IsIso (τ.app S.X₃) := (hchar S.X₃).mp h3
    apply (hchar S.X₂).mpr
    exact Stacks.CategoryTheory.ShortComplex.isIso_app_of_shortExact _ _ τ hS
      inferInstance inferInstance

set_option backward.isDefEq.respectTransparency false in
/-- Along a face `φ`, the canonical face map `τ` obtained by transposing
restriction along section pairs: for every total-site module `M`, the mate on
types of `τ.app M`, evaluated at a section pair, sends a section over a
degree-`n` chart to its restriction along every total-site arrow over `φ`
represented by that section pair, under the canonical degree identifications;
and `M` is cartesian along `φ` if and only if `τ.app M` is an isomorphism. -/
@[blueprint "face_cartesian_closure.faceMap_isIso_iff_simplicialFaceCartesian"]
theorem faceMap_isIso_iff_simplicialFaceCartesian {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n) :
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let G := modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g
    ∃ τ : SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ G ⟶
        SimplicialSpaceEtaleSite.degreeModuleRestriction D k,
      (∀ M : SheafOfModules.{u + 1}
          (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
        let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
        let t := modulePullbackMateOnTypes g Mn Mk (τ.app M)
        let en := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app M
        let ek := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app M
        ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
          (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
          (q : ((sectionPairFunctor (SpaceMap (D.map φ))
            (algebraicSpace_isDeligneMumford (D.obj n))
            (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
          (_ : f.hom.left = q.1),
        let p := (sectionPairsToEtaleInverseImage
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
        ∀ x : M.val.obj (op ((Incl D n).obj W)),
          let F := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
            sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
          ek.hom.val.app (op U) (evaluateDirectImageSection (F := F.obj Mk) g.geometric p
            (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x) ∧
      ∀ M : SheafOfModules.{u + 1}
          (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        simplicialFaceCartesian φ M ↔ IsIso (τ.app M) := by
  obtain ⟨τ, hτ⟩ := simplicialModule_faceMap (D := D) φ (faceCartesianRingCompat (D := D) φ)
  refine ⟨τ, ?_, fun M => ?_⟩
  · exact hτ
  · constructor
    · intro hM
      rw [simplicialFaceCartesian_iff] at hM
      obtain ⟨e, he⟩ := hM
      have heq : e.hom = τ.app M := by
        have h := faceCartesianHom_eq_of_condition (D := D) φ (a := e.hom) (b := τ.app M) he (hτ M)
        simpa using h
      rw [← heq]
      infer_instance
    · intro hIso
      haveI := hIso
      rw [simplicialFaceCartesian_iff]
      refine ⟨asIso (τ.app M), ?_⟩
      simpa using hτ M

end HodgeAtoms.Stack
