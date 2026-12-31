module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_complex_public.cotangentCochainComplexOfSheafMap.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExactCocontinuous
import TauCeti.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_module_face_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicial_cotangent_face_differentials
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_pullback_single_comparison_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction.ringed_topos_pullback_cochain_comparison.api
import StacksFrontier.AlgebraicGeometry.Perfect.Approximation.OpenSubscheme

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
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

open AlgebraicTopology
open CategoryTheory.Limits

/-- Invertibility after applying a functor is invariant under isomorphisms of arrows. -/
private theorem faceIsoSquare {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (a : X ≅ X') (b : Y ≅ Y')
    (h : f ≫ b.hom = a.hom ≫ g) (hg : IsIso (F.map g)) : IsIso (F.map f) := by
  have hc : IsIso (F.map f ≫ F.map b.hom) := by
    rw [← F.map_comp, h, F.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (F.map b.hom)

set_option backward.isDefEq.respectTransparency false in
/-- For exact functors, a comparison inverted on the localized alternating complex
is also invertible on each of its cohomology objects. -/
private theorem faceIsoHomology
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    {F G : C ⥤ D} [F.Additive] [G.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (τ : F ⟶ G) (T : SimplicialObject C) (i : ℤ)
    (h : IsIso ((alternatingFaceMapComplex D ⋙ ComplexShape.embeddingDownNat.extendFunctor D ⋙
      DerivedCategory.Q).map (Functor.whiskerLeft T τ))) :
    IsIso (τ.app ((DerivedCategory.homologyFunctor C i).obj
      (DerivedCategory.Q.obj (((alternatingFaceMapComplex C).obj T).extend
        ComplexShape.embeddingDownNat)))) := by
  let L := (alternatingFaceMapComplex C).obj T
  let e := ComplexShape.embeddingDownNat
  let K := L.extend e
  let a := (alternatingFaceMapComplexCompMapHomologicalComplexIso F).app T
  let b := (alternatingFaceMapComplexCompMapHomologicalComplexIso G).app T
  have ha : (τ.mapHomologicalComplex (.down ℕ)).app L ≫ b.hom =
      a.hom ≫ (alternatingFaceMapComplex D).map (Functor.whiskerLeft T τ) := by
    ext n
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      a, b, Iso.app_hom, alternatingFaceMapComplexCompMapHomologicalComplexIso_hom_app_f,
      alternatingFaceMapComplex_map_f, Functor.whiskerLeft_app]
    exact (Category.comp_id (τ.app (L.X n))).trans (Category.id_comp _).symm
  -- Transport the square through extension by zero, then through localization.
  have hl := faceIsoSquare (e.extendFunctor D ⋙ DerivedCategory.Q) _ _ a b ha h
  have hk := faceIsoSquare DerivedCategory.Q _ _
    (HomologicalComplex.mapExtendCanonicalIso F L e)
    (HomologicalComplex.mapExtendCanonicalIso G L e)
    (HomologicalComplex.mapExtendCanonicalIso_natTrans F L e τ) hl
  have hd : IsIso (τ.mapDerivedCategory.app (DerivedCategory.Q.obj K)) := by
    rw [NatTrans.mapDerivedCategory_app_Q_obj]
    have : IsIso (DerivedCategory.Q.map ((τ.mapHomologicalComplex (.up ℤ)).app K)) := hk
    infer_instance
  let X := DerivedCategory.Q.obj K
  have hc : IsIso ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F i).hom.app X ≫
      τ.app ((DerivedCategory.homologyFunctor C i).obj X)) := by
    rw [← Stacks.CategoryTheory.NatTrans.mapDerivedCategory_homology]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((Stacks.CategoryTheory.Functor.mapDerivedCategoryHomologyIso F i).hom.app X) _

universe w

set_option backward.isDefEq.respectTransparency false in
/-- For exact module pullback, the derived comparison detects invertibility
of the localized alternating face map. -/
private theorem faceIsoLocalized
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {J' : GrothendieckTopology D}
    {A B : Sheaf J CommRingCat.{w}} {A' B' : Sheaf J' CommRingCat.{w}}
    (sn : A ⟶ B) (sk : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map sn ≫ g.structureMap = a ≫ sk)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B'))]
    (hlim : PreservesFiniteLimits (modulePullback B B' g))
    (hcolim : PreservesFiniteColimits (modulePullback B B' g))
    (hiso : IsIso (ringedToposCotangentMap sn sk g a comm)) :
    let G := modulePullback B B' g
    let N := cotangentSimplicialModuleOfSheafMap.{w} sn
    let K := cotangentSimplicialModuleOfSheafMap.{w} sk
    let adj := modulePullbackDirectImageAdjunction B B' g
    let l : N ⋙ G ⟶ K := ((adj.whiskerRight _).homEquiv N K).symm
      (ringedToposCotangentSimplicialMap_exists sn sk g a comm).choose
    IsIso ((alternatingFaceMapComplex (SheafOfModules.{w} (ringCatSheaf B')) ⋙
      ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q).map l) := by
  intro G N K adj l
  have : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose
  let L := cotangentCochainComplexOfSheafMap.{w} sn
  let R := G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh
  let W := HomotopyCategory.quasiIso (SheafOfModules.{w} (ringCatSheaf B))
    (ComplexShape.up ℤ)
  let : R.HasLeftDerivedFunctor W :=
    (modulePullback_preserves_kflat_and_quasi_iso B B' g).choose_spec.2
  let x := (ringedToposTotalLeftPullback B B' g).map
    ((DerivedCategory.quotientCompQhIso _).inv.app L)
  let y := (R.totalLeftDerivedCounit DerivedCategory.Qh W).app
    ((HomotopyCategory.quotient _ _).obj L)
  let z := (DerivedCategory.quotientCompQhIso _).hom.app
    ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)
  let w₀ := DerivedCategory.Qh.map
    ((G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).hom.app L) ≫ z
  have hx : IsIso x := by dsimp [x]; infer_instance
  have hz : IsIso z := by dsimp [z]; infer_instance
  have hw : IsIso w₀ := by dsimp [w₀]; infer_instance
  -- Exact pullback makes the derived counit invertible at this complex.
  have hc : IsIso (x ≫ y ≫ w₀) := by
    have h := relativeCechPullbackSingleComparisonIso B B' g hlim hcolim L
    rw [ringedToposPullbackCochainComparison_app] at h
    exact h
  have hyw : IsIso (y ≫ w₀) := IsIso.of_isIso_comp_left x _
  have hy : IsIso y := IsIso.of_isIso_comp_right y w₀
  let E := (alternatingFaceMapComplexCompMapHomologicalComplexIso G).app N
  let e := HomologicalComplex.mapExtendCanonicalIso G
    ((alternatingFaceMapComplex _).obj N) ComplexShape.embeddingDownNat
  let U := ComplexShape.embeddingDownNat.extendFunctor
    (SheafOfModules.{w} (ringCatSheaf B'))
  let m := (alternatingFaceMapComplex _).map l
  have hxyz : IsIso (x ≫ y ≫ z ≫ DerivedCategory.Q.map (e.hom ≫ U.map (E.hom ≫ m))) := by
    rw [ringedToposCotangentMap_def] at hiso
    exact hiso
  rw [isIso_comp_left_iff x, isIso_comp_left_iff y, isIso_comp_left_iff z,
    Functor.map_comp, isIso_comp_left_iff, U.map_comp, Functor.map_comp,
    isIso_comp_left_iff] at hxyz
  exact hxyz

set_option backward.isDefEq.respectTransparency false in
/-- For a single face, matching the two ring maps on chart arrows identifies
the transition of cotangent homology with the map induced by the square. -/
@[blueprint "simplicial_cotangent_face_transition"]
theorem simplicialCotangent_faceTransition
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {C : Type (u + 1)} [SmallCategory C] {J : GrothendieckTopology C}
    {R : Sheaf J CommRingCat.{u + 1}}
    (r : RingedToposMorphism R (SimplicialSpaceEtaleSite.structureSheaf D))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring (D.obj n))))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (Ring (D.obj k))))]
    {An : Sheaf (etaleTopology (Level (D.obj n))) CommRingCat.{u + 1}}
    {Ak : Sheaf (etaleTopology (Level (D.obj k))) CommRingCat.{u + 1}}
    (sn : An ⟶ Ring (D.obj n)) (sk : Ak ⟶ Ring (D.obj k)) (i : ℤ) :
    let A := (ringedInverseImage r.geometric).obj R
    let s := r.structureMap
    let g := EtMap (D.obj k) (D.obj n) (D.map φ)
    let G := modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g
    ∀ (a : (ringedInverseImage g.geometric).obj An ⟶ Ak)
      (comm : (ringedInverseImage g.geometric).map sn ≫ g.structureMap = a ≫ sk)
      (αn : (Incl D n).op ⋙ A.obj ≅ An.obj) (αk : (Incl D k).op ⋙ A.obj ≅ Ak.obj),
      (Functor.whiskerLeft (Incl D n).op s.hom ≫
        (simplicialDegreeStructureSheafIso (X := D) n).inv = αn.hom ≫ sn.hom) →
      (Functor.whiskerLeft (Incl D k).op s.hom ≫
        (simplicialDegreeStructureSheafIso (X := D) k).inv = αk.hom ≫ sk.hom) →
      (∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
        (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : A.obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric a p (αn.hom.app (op W) x) =
          αk.hom.app (op U) (A.obj.map f.op x)) →
      (∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
        (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
        (q : ((sectionPairFunctor (SpaceMap (D.map φ))
          (algebraicSpace_isDeligneMumford (D.obj n))
          (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
        (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : globalFunctions W.V.obj,
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((toSheafify (etaleTopology (Level (D.obj n)))
            (structurePresheaf (Level (D.obj n)))).app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op
              ((toSheafify (SimplicialSpaceEtaleSite.topology D)
                (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
                  commRingUniverseLift.{0, u + 1})).app (op ((Incl D n).obj W)) (ULift.up x)))) →
      Limits.PreservesFiniteLimits G → Limits.PreservesFiniteColimits G →
      IsIso (ringedToposCotangentMap sn sk g a comm) →
      let M := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
        (ringedToposCotangentComplex.{u + 1} r)
      let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
      let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
      ∃ e : (modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g).obj Mn ≅ Mk,
        let t := modulePullbackMateOnTypes g Mn Mk e.hom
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
            (t.hom.app (op W) (en.inv.val.app (op W) x))) = M.val.map f.op x := by
  intro A s g G a comm αn αk hsn hsk ha hb hlim hcolim hiso
  -- Pass from the given formula on global functions to all structure sheaf sections.
  have hbAll : ∀ (W : Chart (D.obj n)) (U : Chart (D.obj k))
      (f : (Incl D k).obj U ⟶ (Incl D n).obj W) (_ : f.hom.right = φ)
      (q : ((sectionPairFunctor (SpaceMap (D.map φ))
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k))).obj W).obj.obj (op U))
      (_ : f.hom.left = q.1),
      let p := (sectionPairsToEtaleInverseImage
        (algebraicSpace_isDeligneMumford (D.obj n))
        (algebraicSpace_isDeligneMumford (D.obj k)) (SpaceMap (D.map φ)) W).hom.app (op U) q
      ∀ x : (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x) := by
    intro W U f hf q hq
    dsimp only
    intro x
    let e := isoSheafify (SimplicialSpaceEtaleSite.topology D)
      (simplicialSpaceEtaleSite_structurePresheaf_isSheaf D)
    let y := e.inv.app (op ((Incl D n).obj W)) x
    have hy : (toSheafify (SimplicialSpaceEtaleSite.topology D)
        (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
          commRingUniverseLift.{0, u + 1})).app (op ((Incl D n).obj W)) y = x := by
      change e.hom.app (op ((Incl D n).obj W)) (e.inv.app (op ((Incl D n).obj W)) x) = x
      exact Iso.inv_hom_id_app_apply e _ x
    rw [← hy]
    have he : (simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W)
        ((toSheafify (SimplicialSpaceEtaleSite.topology D)
          (SimplicialSpaceEtaleSite.structurePresheaf D ⋙
            commRingUniverseLift.{0, u + 1})).app (op ((Incl D n).obj W)) y) =
        (toSheafify (etaleTopology (Level (D.obj n)))
          (structurePresheaf (Level (D.obj n)))).app (op W) y.down := by
      exact simplicialDegreeStructureSheafIso_inv_toSheafify D n W y.down
    rw [he]
    exact hb W U f hf q hq y.down
  let : Limits.PreservesFiniteLimits G := hlim
  let : Limits.PreservesFiniteColimits G := hcolim
  let : G.Additive := (modulePullback_preserves_kflat_and_quasi_iso
    (Ring (D.obj n)) (Ring (D.obj k)) g).choose

  -- Use the same transformation on the resolution and on its homology.
  obtain ⟨τ, hτ⟩ := simplicialModule_faceMap (D := D) φ hbAll
  have hexact : ∀ j, CategoryTheory.exactFunctor _ _
      (SimplicialSpaceEtaleSite.degreeModuleRestriction D j) := by
    intro j
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq]
    have hcont : (Incl D j).IsContinuous (etaleTopology (Level (D.obj j)))
        (SimplicialSpaceEtaleSite.topology D) :=
      ⟨fun H => (isSheaf_iff_isSheaf_of_type _ _).1
        (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf D j H)⟩
    have hcocont := degreeInclusion_isCocontinuous D j
    exact Stacks.SheafOfModules.exactFunctor_pushforward_of_isCocontinuous.{u + 1, u + 1,
      u + 1, u + 1, u + 1, u + 1} (Incl D j) _
  let P := SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ G
  let Q := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
  have : PreservesFiniteLimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
    (hexact n).preservesFiniteLimits
  have : PreservesFiniteColimits (SimplicialSpaceEtaleSite.degreeModuleRestriction D n) :=
    (hexact n).preservesFiniteColimits
  have : PreservesFiniteLimits P := by unfold P; infer_instance
  have : PreservesFiniteColimits P := by unfold P; infer_instance
  have : PreservesFiniteLimits Q := (hexact k).preservesFiniteLimits
  have : PreservesFiniteColimits Q := (hexact k).preservesFiniteColimits
  have : P.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : Q.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_terminal_object
  have : P.Additive := Functor.additive_of_preserves_binary_products P
  have : Q.Additive := Functor.additive_of_preserves_binary_products Q
  let T := cotangentSimplicialModuleOfSheafMap.{u + 1} s
  let N := cotangentSimplicialModuleOfSheafMap.{u + 1} sn
  let K := cotangentSimplicialModuleOfSheafMap.{u + 1} sk
  let adj := modulePullbackDirectImageAdjunction (Ring (D.obj n)) (Ring (D.obj k)) g
  let l : N ⋙ G ⟶ K := ((adj.whiskerRight _).homEquiv N K).symm
    (ringedToposCotangentSimplicialMap_exists sn sk g a comm).choose
  let H := alternatingFaceMapComplex (SheafOfModules.{u + 1} (ringCatSheaf (Ring (D.obj k)))) ⋙
    ComplexShape.embeddingDownNat.extendFunctor _ ⋙ DerivedCategory.Q
  have hl : IsIso (H.map l) := faceIsoLocalized sn sk g a comm hlim hcolim hiso
  -- Compare the restriction of the total resolution to the levelwise square.
  let t₀ : T ⋙ P ⟶ T ⋙ Q := Functor.whiskerLeft T (G := P) (H := Q) τ
  obtain ⟨en, ek, hface⟩ := simplicialCotangent_faceDifferentials (D := D) φ s sn sk a comm
    αn αk hsn hsk ha hbAll t₀ (fun j => hτ (T.obj j))
  have hw : IsIso (H.map t₀) := by
    refine faceIsoSquare H t₀ l en ek ?_ hl
    exact NatTrans.ext (funext hface)
  let M := (HomologicalComplexUpToQuasiIso.homologyFunctor _ (ComplexShape.up ℤ) i).obj
    (ringedToposCotangentComplex.{u + 1} r)
  have hm : IsIso (τ.app M) := faceIsoHomology (F := P) (G := Q) τ T i hw
  exact ⟨asIso (τ.app M), hτ M⟩

end HodgeAtoms.Stack
