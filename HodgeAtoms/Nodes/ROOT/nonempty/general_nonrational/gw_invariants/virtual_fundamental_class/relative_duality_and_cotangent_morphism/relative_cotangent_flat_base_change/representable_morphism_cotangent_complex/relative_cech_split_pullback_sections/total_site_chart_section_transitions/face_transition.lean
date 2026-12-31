module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.total_site_chart_section_transitions.pair_pull
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.face_cartesian_closure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_restriction_section_equiv
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.chart_function_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

set_option autoImplicit false

universe u

variable {D : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}

/-- Sections of a module on the total site at a degree chart are the sections of its degree
restriction at that chart. -/
noncomputable def degreeSec (n : SemiSimplexCategoryᵒᵖ)
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor) :
    ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))) ≃
      ↥(((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K).val.obj (op W)) :=
  (sectionEquivOfIso (op W)
    ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K)).symm

theorem degreeSec_naturality (n : SemiSimplexCategoryᵒᵖ)
    {K K' : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D))}
    (α : K ⟶ K') (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))) :
    degreeSec n K' W (α.val.app (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)) x) =
      ((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).map α).val.app (op W)
        (degreeSec n K W x) := by
  apply (sectionEquivOfIso (op W)
    ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K')).injective
  rw [sectionEquivOfIso_map]
  exact (Equiv.apply_symm_apply _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)).symm

/-- The bijection between sections at a degree chart and sections of the degree restriction is
additive. -/
theorem degreeSec_add (n : SemiSimplexCategoryᵒᵖ)
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (x y : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))) :
    degreeSec n K W (x + y) = degreeSec n K W x + degreeSec n K W y := by
  let i := (eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K
  have h : ∀ a b, sectionEquivOfIso (op W) i (a + b) =
      sectionEquivOfIso (op W) i a + sectionEquivOfIso (op W) i b := fun a b => by
    rw [sectionEquivOfIso_apply, sectionEquivOfIso_apply, sectionEquivOfIso_apply]
    exact map_add (i.hom.val.app (op W)).hom a b
  refine (Equiv.symm_apply_eq _).2 (Eq.symm ((h _ _).trans ?_))
  exact congrArg₂ (· + ·) (Equiv.apply_symm_apply _ _) (Equiv.apply_symm_apply _ _)

private theorem stack_mate_eval {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))
    (a : (Sheaf.modulePullback.{u + 1} _ _ (inducedEtaleRingedToposMorphism g hX hX')).obj N ⟶ P)
    (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (q : (sectionPairPresheaf g W hX hX').obj (op U)) (y : ↥(N.val.obj (op W))) :
    evaluateDirectImageSection
      (F := (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X'.toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj P)
      (inducedEtaleRingedToposMorphism g hX hX').geometric
      ((sectionPairsToEtaleInverseImage hX hX' g W).hom.app (op U) q)
      ((modulePullbackMateOnTypes (inducedEtaleRingedToposMorphism g hX hX') N P a).hom.app
        (op W) y) =
    a.val.app (op U) (etaleSectionPullbackPub g hX hX' N W U q y) := by
  refine (congrArg (evaluateDirectImageSection _ _) (Sheaf.modulePullbackMateOnTypes_section
    (inducedEtaleRingedToposMorphism g hX hX') N P a (op W) y)).trans ?_
  refine (evaluateDirectImageSection_map _ _ _ _).trans ?_
  exact congrArg (a.val.app (op U)) ((etaleSectionPullbackPub_eq_pointValue g hX hX' N W U q
    y).trans (modulePullbackPointValue_eq _ N _ y)).symm

private theorem mate_eval {A B : AlgSpace.{u}} (f : A ⟶ B)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (spRing B)))
    (P : SheafOfModules.{u + 1} (ringCatSheaf (spRing A))) (a : (spModPb f).obj N ⟶ P)
    {W : AlgebraicSpaceEtaleObject (ofAlgSpace B).toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject (ofAlgSpace A).toSchPseudofunctor}
    (q : SpacePair f W U) (y : ↥(N.val.obj (op W))) :
    evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf (spRing A)) ⋙
        sheafCompose (etaleTopology (ofAlgSpace A).toSchPseudofunctor)
          (forget AddCommGrpCat.{u + 1})).obj P) (spRinged f).geometric
      ((sectionPairsToEtaleInverseImage (X := ofAlgSpace B) (X' := ofAlgSpace A)
        (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A)
        (Pseudofunctor.ofPresheafMap f.hom) W).hom.app (op U) q)
      ((modulePullbackMateOnTypes (spRinged f) N P a).hom.app (op W) y) =
    a.val.app (op U) (pairPull f N q y) :=
  (stack_mate_eval (X := ofAlgSpace B) (X' := ofAlgSpace A) (Pseudofunctor.ofPresheafMap f.hom)
    (algebraicSpace_isDeligneMumford B) (algebraicSpace_isDeligneMumford A) N P a W U q y).trans
    (congrArg (a.val.app (op U)) (pairPull_eq f N q y).symm)

private theorem eq_degreeSec (n : SemiSimplexCategoryᵒᵖ)
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W))))
    (z : ↥(((SimplicialSpaceEtaleSite.degreeModuleRestriction D n).obj K).val.obj (op W)))
    (h : ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K).hom.val.app
      (op W) z = x) : z = degreeSec n K W x := by
  exact (Equiv.eq_symm_apply _).2 ((sectionEquivOfIso_apply _ _ z).trans h)

private theorem sectionEquivOfIso_symm_apply {C : Type (u + 1)} [Category.{u + 1} C]
    {J : GrothendieckTopology C} {R : Sheaf J CommRingCat.{u + 1}} (Q : Cᵒᵖ)
    {X Y : SheafOfModules.{u + 1} (ringCatSheaf R)} (i : X ≅ Y) (y : ↥(Y.val.obj Q)) :
    (sectionEquivOfIso Q i).symm y = i.inv.val.app Q y := by
  rw [Equiv.symm_apply_eq, sectionEquivOfIso_apply]
  exact (ConcreteCategory.congr_hom (congrArg (fun g => g.val.app Q) i.inv_hom_id) y).symm

private theorem degreeSec_eq (n : SemiSimplexCategoryᵒᵖ)
    (K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
    (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
    (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))) :
    ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K).inv.val.app
      (op W) x = degreeSec n K W x :=
  (sectionEquivOfIso_symm_apply (op W)
    ((eqToIso (SimplicialSpaceEtaleSite.degreeModuleRestriction_eq D n)).app K) x).symm

/-- Along a map of degrees there is a natural map from the pullback of one degree restriction to
the other, given on pulled-back sections by restriction on the total site; it is an isomorphism
on modules cartesian along the map. -/
theorem exists_faceTransition {m n : SemiSimplexCategoryᵒᵖ} (φ : m ⟶ n) :
    ∃ τ : SimplicialSpaceEtaleSite.degreeModuleRestriction D n ⋙ spModPb (D.map φ) ⟶
        SimplicialSpaceEtaleSite.degreeModuleRestriction D m,
      (∀ (K : SheafOfModules.{u + 1}
            (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)))
          (W : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj n)).toSchPseudofunctor)
          (U : AlgebraicSpaceEtaleObject (ofAlgSpace (D.obj m)).toSchPseudofunctor)
          (r : (SimplicialSpaceEtaleSite.degreeInclusion D m).obj U ⟶
            (SimplicialSpaceEtaleSite.degreeInclusion D n).obj W) (_ : r.hom.right = φ)
          (q : SpacePair (D.map φ) W U) (_ : r.hom.left = q.1)
          (x : ↥(K.val.obj (op ((SimplicialSpaceEtaleSite.degreeInclusion D n).obj W)))),
        (τ.app K).val.app (op U) (pairPull (D.map φ) _ q (degreeSec n K W x)) =
          degreeSec m K U (K.val.map r.op x)) ∧
      ∀ K : SheafOfModules.{u + 1} (ringCatSheaf (SimplicialSpaceEtaleSite.structureSheaf D)),
        simplicialFaceCartesian φ K → IsIso (τ.app K) := by
  obtain ⟨τ, hτ, hi⟩ := faceMap_isIso_iff_simplicialFaceCartesian (D := D) φ
  refine ⟨τ, ?_, fun K h => (hi K).1 h⟩
  intro K W U r hr q hq x
  have h := hτ K W U r hr q hq x
  refine eq_degreeSec m K U _ _ (Eq.trans (congrArg _ ?_) h)
  rw [← degreeSec_eq]
  exact (mate_eval (D.map φ) _ _ (τ.app K) q _).symm

end HodgeAtoms.Stack
