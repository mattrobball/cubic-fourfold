module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.simplicialCotangentChartRestrictionIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquarePointPaste
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.augmentation_locality_restriction_source.presheafCotangentWhiskerIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_chart_total.degreeInclusionCocontinuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map_public.cotangentSheafGenerator.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_cech_square_public.relativeCechSquareGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.presheaf_polynomial_stage_equiv_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicialDifferentialPolynomialLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicialDifferentialDegreeGenerators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.simplicialDifferentialGeneratorTest
import StacksFrontier.CategoryTheory.Sites.Modules.RestrictionSheafTensor
import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceTensor
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingedPoint
import StacksFrontier.Algebra.Category.ModuleCat.Presheaf.PullbackModel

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

set_option backward.isDefEq.respectTransparency false in
/-- Degree restriction of the simplicial module of differentials respects face maps. -/
@[blueprint "simplicial_cotangent_face_differentials"]
theorem simplicialCotangent_faceDifferentials
    {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} {k n : SemiSimplexCategoryᵒᵖ} (φ : k ⟶ n)
    {A : Sheaf (SimplicialSpaceEtaleSite.topology D) CommRingCat.{u + 1}}
    (s : A ⟶ SimplicialSpaceEtaleSite.structureSheaf D)
    {An : Sheaf (etaleTopology (Level (D.obj n))) CommRingCat.{u + 1}}
    {Ak : Sheaf (etaleTopology (Level (D.obj k))) CommRingCat.{u + 1}}
    (sn : An ⟶ Ring (D.obj n)) (sk : Ak ⟶ Ring (D.obj k)) :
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
      ∀ x : (SimplicialSpaceEtaleSite.structureSheaf D).obj.obj (op ((Incl D n).obj W)),
        cotangentPulledBackRingSections g.geometric g.structureMap p
          ((simplicialDegreeStructureSheafIso (X := D) n).inv.app (op W) x) =
          (simplicialDegreeStructureSheafIso (X := D) k).inv.app (op U)
            ((SimplicialSpaceEtaleSite.structureSheaf D).obj.map f.op x)) →
      let T := cotangentSimplicialModuleOfSheafMap.{u + 1} s
      let P := SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ G
      let Q := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
      ∀ (t₀ : T ⋙ P ⟶ T ⋙ Q),
      (∀ j : SimplexCategoryᵒᵖ,
        let M : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)) :=
          T.obj j
        let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj M
        let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj M
        let t := modulePullbackMateOnTypes g Mn Mk (t₀.app j)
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
      let N := cotangentSimplicialModuleOfSheafMap.{u + 1} sn
      let K := cotangentSimplicialModuleOfSheafMap.{u + 1} sk
      let adj := modulePullbackDirectImageAdjunction (Ring (D.obj n)) (Ring (D.obj k)) g
      let l : N ⋙ G ⟶ K := ((adj.whiskerRight _).homEquiv N K).symm
        (ringedToposCotangentSimplicialMap_exists sn sk g a comm).choose
      ∃ (en : T ⋙ P ≅ N ⋙ G) (ek : T ⋙ Q ≅ K),
        ∀ j, t₀.app j ≫ ek.hom.app j = en.hom.app j ≫ l.app j := by
  dsimp only
  intro a comm αn αk hsn hsk hA hB t₀ ht₀
  let g := EtMap (D.obj k) (D.obj n) (D.map φ)
  let G := modulePullback (Ring (D.obj n)) (Ring (D.obj k)) g
  let T := cotangentSimplicialModuleOfSheafMap.{u + 1} s
  let P := SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ G
  let Q := SimplicialSpaceEtaleSite.degreeModuleRestriction D k
  let N := cotangentSimplicialModuleOfSheafMap.{u + 1} sn
  let K := cotangentSimplicialModuleOfSheafMap.{u + 1} sk
  obtain ⟨en₀, hen⟩ := simplicialDifferentialDegreeGenerators n s sn αn hsn
  obtain ⟨ek, hek⟩ := simplicialDifferentialDegreeGenerators k s sk αk hsk
  let en : T ⋙ P ≅ N ⋙ G := (Functor.associator T _ G).symm ≪≫ Functor.isoWhiskerRight en₀ G
  let adj := modulePullbackDirectImageAdjunction (Ring (D.obj n)) (Ring (D.obj k)) g
  let l : N ⋙ G ⟶ K := ((adj.whiskerRight _).homEquiv N K).symm
    (ringedToposCotangentSimplicialMap_exists sn sk g a comm).choose
  let L : N ⋙ G ⟶ K := en.inv ≫ t₀ ≫ ek.hom
  have h₃ : ∀ j, L.app j = G.map (en₀.inv.app j) ≫ t₀.app j ≫ ek.hom.app j := by
    intro j
    dsimp only [L, en, Iso.trans_inv, NatTrans.comp_app, Iso.symm_inv,
      Functor.isoWhiskerRight_inv, Functor.whiskerRight_app, Functor.associator_hom_app]
    rw [Category.comp_id]
  have hL : L = l :=
    simplicialDifferentialGeneratorTest sn sk g a comm L
      (fun j => (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj (T.obj j))
      (fun j => (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj (T.obj j))
      (fun j => en₀.inv.app j) (fun j => ek.hom.app j) (fun j => t₀.app j) h₃
      (by
        intro m W U p x j a₀ b₀
        let Fk := SheafOfModules.toSheaf (ringCatSheaf (Ring (D.obj k))) ⋙
          sheafCompose (etaleTopology (Level (D.obj k))) (forget AddCommGrpCat.{u + 1})
        let Mn := (SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj (T.obj j)
        let Mk := (SimplicialSpaceEtaleSite.degreeModuleRestriction D k).obj (T.obj j)
        let V := op ((Incl D n).obj W)
        let V' := op ((Incl D k).obj U)
        let B := SimplicialSpaceEtaleSite.structureSheaf D
        let βn := simplicialDegreeStructureSheafIso (X := D) n
        let βk := simplicialDegreeStructureSheafIso (X := D) k
        let u := SpaceMap (D.map φ)
        let hn := algebraicSpace_isDeligneMumford (D.obj n)
        let hk := algebraicSpace_isDeligneMumford (D.obj k)
        let d := sectionPairsToEtaleInverseImage hn hk u W
        have : IsIso d := relativeCechSquareAugmentation_sectionPairs_isIso hn hk u W
        let q := (inv d).hom.app (op U) p
        have hp : d.hom.app (op U) q = p :=
          congrArg (fun b => b.hom.app (op U) p) (IsIso.inv_hom_id d)
        obtain ⟨f, hf, hq⟩ : ∃ f : (Incl D k).obj U ⟶ (Incl D n).obj W,
            f.hom.right = φ ∧ f.hom.left = q.1 := by
          refine ⟨ObjectProperty.homMk ⟨q.1, φ, ?_⟩, rfl, rfl⟩
          apply InducedCategory.hom_ext
          ext A x
          exact Discrete.eq_of_hom ((q.2.hom.as.app (.mk A)).toNatTrans.app ⟨⟨x⟩⟩)
        have h₁ : ∀ z, a₀ (αn.hom.app (op W) z) =
            αk.hom.app (op U) (A.obj.map f.op z) := by
          intro z
          exact (congrArg (fun v => cotangentPulledBackRingSections g.geometric a v
            (αn.hom.app (op W) z)) hp.symm).trans (hA W U f hf q hq z)
        have h₂ : ∀ z, b₀ (βn.inv.app (op W) z) =
            βk.inv.app (op U) (B.obj.map f.op z) := by
          intro z
          exact (congrArg (fun v => cotangentPulledBackRingSections g.geometric g.structureMap v
            (βn.inv.app (op W) z)) hp.symm).trans (hB W U f hf q hq z)
        let BW := @CommAlgCat.of (An.obj.obj (op W)) _ ((Ring (D.obj n)).obj.obj (op W)) _
          (sn.hom.app (op W)).hom.toAlgebra
        let BU := @CommAlgCat.of (Ak.obj.obj (op U)) _ ((Ring (D.obj k)).obj.obj (op U)) _
          (sk.hom.app (op U)).hom.toAlgebra
        let eW := PresheafPolynomial.stageEquiv sn.hom (op W) (m + 1)
        let eU := PresheafPolynomial.stageEquiv sk.hom (op U) (m + 1)
        obtain ⟨z, hz, hz'⟩ := simplicialDifferentialChartLift s sn sk αn αk m W U f a₀ b₀ x h₁ h₂
        let z' := ((presheafCotangentAugmentedStages s.hom).obj j).left.right.map f.op z
        let x' := eU.symm (TauCeti.PolynomialResolution.map (B := BW) (C := BU) a₀ b₀ (m+1) (eW x))
        let rn := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app (T.obj j)
        let rk := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D k)).app (T.obj j)
        let w := cotangentSheafGenerator s m ((Incl D n).obj W) z
        let w' := cotangentSheafGenerator s m ((Incl D k).obj U) z'
        have hnz : (en₀.hom.app j).val.app (op W) (rn.inv.val.app (op W) w) =
            cotangentSheafGenerator sn m W x := by
          exact (hen m W z).trans (congrArg (cotangentSheafGenerator sn m W) hz)
        have hkz : (ek.hom.app j).val.app (op U) (rk.inv.val.app (op U) w') =
            cotangentSheafGenerator sk m U x' := by
          exact (hek m U z').trans (congrArg (cotangentSheafGenerator sk m U) hz')
        have hw : (T.obj j).val.map f.op w = w' := by
          let Z := (presheafCotangentAugmentedStages s.hom).obj j
          let I := PresheafOfModules.sheafificationAdjunction.{u + 1}
            (R := ringCatSheaf B) (𝟙 (ringCatSheaf B).obj)
          let v := I.unit.app (PresheafCotangent.augmentedModule Z)
          refine Eq.trans (congrArg ((T.obj j).val.map f.op)
            (cotangentSheafGenerator_eq s m ((Incl D n).obj W) z)) ?_
          refine Eq.trans ?_ (cotangentSheafGenerator_eq s m ((Incl D k).obj U) z').symm
          refine Eq.trans ?_ (congrArg (v.app V') (PresheafCotangent.generator_map Z f.op z).symm)
          exact (PresheafOfModules.naturality_apply v f.op (PresheafCotangent.generator Z V z)).symm
        let t := modulePullbackMateOnTypes g Mn Mk (t₀.app j)
        let r := rn.inv.val.app (op W) w
        let v := t.hom.app (op W) r
        have ht : rk.hom.val.app (op U)
            (evaluateDirectImageSection (F := Fk.obj Mk) g.geometric p v) = w' := by
          refine Eq.trans (congrArg (fun p' => rk.hom.val.app (op U)
            (evaluateDirectImageSection (F := Fk.obj Mk) g.geometric p' v)) hp.symm) ?_
          exact (ht₀ j W U f hf q hq w).trans hw
        have hv : evaluateDirectImageSection (F := Fk.obj Mk) g.geometric p v =
            rk.inv.val.app (op U) w' := by
          refine Eq.trans ?_ (congrArg (rk.inv.val.app (op U)) ht)
          exact congrArg (fun l => l.val.app (op U)
            (evaluateDirectImageSection (F := Fk.obj Mk) g.geometric p v)) rk.hom_inv_id.symm
        have hr : (en₀.inv.app j).val.app (op W) (cotangentSheafGenerator sn m W x) = r := by
          refine Eq.trans (congrArg ((en₀.inv.app j).val.app (op W)) hnz.symm) ?_
          exact congrArg (fun l => l.val.app (op W) r) (en₀.app j).hom_inv_id
        have hval := congrArg (fun z => evaluateDirectImageSection (F := Fk.obj Mk) g.geometric p
          (t.hom.app (op W) z)) hr
        have hdone := (congrArg ((ek.hom.app j).val.app (op U))
          (hval.trans hv)).trans hkz
        exact hdone
      )
  refine ⟨en, ek, fun j => ?_⟩
  have h : t₀ ≫ ek.hom = en.hom ≫ l := by
    rw [← hL]
    exact (Iso.hom_inv_id_assoc en (t₀ ≫ ek.hom)).symm
  exact NatTrans.congr_app h j

end HodgeAtoms.Stack
