module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.partition.expansion.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_localization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coarse_fixed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cleared_fiber.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_public.complexPoint_continuousSMul
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.common_lifts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.capped_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_functional
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.represented_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.isogeny_action.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_ratio
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stage_law
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordinary_classes
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.transferred_cycle
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cover_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.projective_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.mapped_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.test_maps
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.contracted_stage_point
import HodgeAtoms.Nodes.Concepts.borel_stage_unfold.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.«def».chow.trivial_action_mixed_stage_projection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.coarse_lift.api
import HodgeAtoms.Nodes.change.stable_map_fixed_evaluation_preimage.obj.api
import HodgeAtoms.Nodes.change.stable_map_slice_marked_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.complex_algebraic_space_realization.api
import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation_mark.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_total
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_morphism.action_at_point.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.trivial_cells
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.atlas
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_transport.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_change_group
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_cocone_raw.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api.strong_transformation.api
import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom.«def».api
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.fiber_core_public.mk.api

public noncomputable section
open CategoryTheory
open MonoidalCategory CartesianMonoidalCategory

open CategoryTheory AlgebraicGeometry AlgebraicTopology.Singular TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory TensorProduct Classical
open Opposite

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "Laur" => LaurentPolynomial ℂ

set_option quotPrecheck false in
local notation "qMap" W:max => stackActionQuotientForget T (W).stack (W).action


open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open Stack.TorsorCoconeDescent

theorem markedValuesFFSection
    (w : Pseudofunctor.CoGrothendieck (quotientSlice (T).X (Over.mk (𝟙 S))))
    (hw : w.base = Over.mk (𝟙 S)) :
    Nonempty (Over.mk (𝟙 S) ⟶ ((torsorTotalSpace T).obj w).X) := by
  obtain ⟨u, q⟩ := w
  change u = Over.mk (𝟙 S) at hw
  subst u
  change Nonempty (Over.mk (𝟙 S) ⟶ q.E)
  have hπ := (inferInstance : IsFppfGTorsor (G := (T).X) q.π)
  have := hπ.locallyOfFinitePresentation
  have : LocallyOfFiniteType q.π.left := inferInstance
  obtain ⟨x, -⟩ := hπ.isSurjective.surj (IsLocalRing.closedPoint ℂ)
  have : Nonempty q.E.left := ⟨x⟩
  have jac : JacobsonSpace (S : Scheme.{0}) := by
    change JacobsonSpace (PrimeSpectrum ℂ)
    infer_instance
  have : JacobsonSpace q.E.left := LocallyOfFiniteType.jacobsonSpace
    (Y := S) q.π.left
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints
    (Set.univ_nonempty (α := q.E.left)) isOpen_univ.isLocallyClosed
  have hw' : q.π.left = q.E.hom := by simpa using q.π.w
  exact ⟨Over.homMk (pointOfClosedPoint q.π.left y hy)
    (by rw [← hw']; exact pointOfClosedPoint_comp q.π.left y hy)⟩

theorem markedValuesFFVertical (Z : FppfSliceStack S)
    (x y : Z.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (f : (⟨op (Over.mk (𝟙 S)), x⟩ : Z.val.Grothendieck) ⟶
      ⟨op (Over.mk (𝟙 S)), y⟩) : Nonempty (y ≅ x) := by
  have hb : f.base = 𝟙 (op (Over.mk (𝟙 S))) := by
    apply Quiver.Hom.unop_inj
    apply Over.OverMorphism.ext
    simpa using f.base.unop.w
  have : IsGroupoid (Z.val.obj ⟨op (Over.mk (𝟙 S))⟩) := Z.property.1 _
  have h : x ⟶ y :=
    (Z.val.mapId ⟨op (Over.mk (𝟙 S))⟩).inv.toNatTrans.app x ≫
      eqToHom (by rw [hb]; rfl) ≫ f.fiber
  exact ⟨(asIso h).symm⟩

theorem markedValuesFFProjection {U : Scheme.{0}} (G : Grp (Over U))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Istack : FppfSliceStack U)
    (B₁ B₂ : CoherentGroupPresheafAction (yonedaGrp.obj G) Istack.val) (hB : B₁ = B₂)
    (d : (stackActionQuotientSlicePresentation G Istack B₁).1 ⟶ Istack.val)
    (p : (stackActionQuotient G Istack B₂).X.toSchPseudofunctor.obj ⟨op U⟩)
    (c : (stackActionQuotientSlicePresentation G Istack B₁).1.obj ⟨op (Over.mk (𝟙 U))⟩)
    (g : StackOver.Hom (stackActionQuotient G Istack B₂)
      (StackOver.ofSlice Istack.val Istack.property.1 Istack.property.2))
    (hc : cast (congrArg (fun B =>
        ↥((stackActionQuotient G Istack B).X.toSchPseudofunctor.obj ⟨op U⟩)) hB.symm) p =
      SliceExtension.mk (𝟙 U) c) :
    let P := stackActionQuotientSlicePresentation G Istack B₁
    let h := stackActionQuotient_isStack G Istack B₁ P.1 P.2.val P.2.property
    let f := StackOver.ofSliceMap h.1 Istack.property.1 h.2 Istack.property.2 d
    g = (congrArg (fun B => StackOver.Hom (stackActionQuotient G Istack B)
      (StackOver.ofSlice Istack.val Istack.property.1 Istack.property.2)) hB).mp f →
    (g.left.app
        ⟨op U⟩).toFunctor.obj p =
      SliceExtension.mk (𝟙 U) ((d.app ⟨op (Over.mk (𝟙 U))⟩).toFunctor.obj c) := by
  subst B₂
  change p = SliceExtension.mk (𝟙 U) c at hc
  subst p
  intro P h f hg
  subst g
  exact StackOver.ofSliceMap_app_obj h.1 Istack.property.1 h.2 Istack.property.2 d U
    (SliceExtension.mk (𝟙 U) c)

theorem markedValuesFFQuotient {U : Scheme.{0}} (G : Grp (Over U))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Istack : FppfSliceStack U)
    (d : (stackActionQuotientSlicePresentation G Istack
      ((trivialCoherentAction (yonedaGrp.obj G) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 G)))).1 ⟶ Istack.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 G) Istack Istack
      (trivialCoherentAction (yonedaGrp.obj G) Istack.val) (𝟙 _) d)
    (pFF : (stackActionQuotient G Istack
      (trivialCoherentAction (yonedaGrp.obj G) Istack.val)).X.toSchPseudofunctor.obj ⟨op U⟩)
    (hB : (trivialCoherentAction (yonedaGrp.obj G) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 G)) =
      trivialCoherentAction (yonedaGrp.obj G) Istack.val) :
    let Pr := stackActionQuotientSlicePresentation G Istack
      ((trivialCoherentAction (yonedaGrp.obj G) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 G)));
    ∀ (castP0 : Pr.1.obj ⟨op (Over.mk (𝟙 U))⟩)
      (pFFr : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension Pr.1).obj ⟨op U⟩)
      (_hcastpFF : cast (congrArg (fun B =>
          ↥((stackActionQuotient G Istack B).X.toSchPseudofunctor.obj ⟨op U⟩)) hB.symm) pFF =
        pFFr)
      (_hpFFr : pFFr = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
        (𝟙 U) castP0),
    ((trivialActionQuotientProjection G Istack d hd).left.app
          ⟨op U⟩).toFunctor.obj pFF =
        HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk (𝟙 U)
          ((d.app ⟨op (Over.mk (𝟙 U))⟩).toFunctor.obj castP0) := by
      intro Pr castP0 pFFr hcastpFF hpFFr
      exact markedValuesFFProjection G Istack _ _
        (trivialCoherentAction_restrictGroup (yonedaGrp.map (𝟙 G)) Istack.val) d pFF castP0
        (trivialActionQuotientProjection G Istack d hd) (hcastpFF.trans hpFFr) rfl

theorem markedValuesFFMixed {U : Scheme.{0}} {X Y Z : StackOver U}
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z) (h : StackOver.Hom X Z)
    (e : h.left = f.left ≫ g.left) (x : X.X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : Y.X.toSchPseudofunctor.obj ⟨op U⟩) (z : Z.X.toSchPseudofunctor.obj ⟨op U⟩)
    (hy : y = (f.left.app ⟨op U⟩).toFunctor.obj x)
    (hz : z = (h.left.app ⟨op U⟩).toFunctor.obj x) :
    z = (g.left.app ⟨op U⟩).toFunctor.obj y := by
  rw [hz, hy, e]
  rfl

theorem markedValuesFFPoint (Istack : FppfSliceStack S)
    (d : (stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)))).1 ⟶ Istack.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) Istack Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val) (𝟙 _) d)
    {v dI : ℤ} (aF : EdidinGrahamStablePair (K := ℂ) 1 v dI)
    (mF : (aF.mixed (stackActionQuotientForget T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val))).X.toSchPseudofunctor.obj ⟨op S⟩)
    (tF : (StackOver.ofSlice Istack.val Istack.property.1
      Istack.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
    (tF' : Istack.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (htFeq : tF = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk (𝟙 S) tF')
    (pFF : (stackActionQuotient T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val)).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hB : (trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)) =
      trivialCoherentAction (yonedaGrp.obj T) Istack.val)
    (hpFF : pFF = ((aF.toQuotient (stackActionQuotientForget T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val))).left.app ⟨op S⟩).toFunctor.obj mF)
    (hρF : tF = ((trivialActionMixedProjection 1 Istack hd aF).left.app ⟨op S⟩).toFunctor.obj mF) :
    let Pr := stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)));
    ∀ (castP0 : Pr.1.obj ⟨op (Over.mk (𝟙 S))⟩)
      (pFFr : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension Pr.1).obj ⟨op S⟩)
      (_hcastpFF : cast (congrArg (fun B =>
          ↥((stackActionQuotient T Istack B).X.toSchPseudofunctor.obj ⟨op S⟩)) hB.symm) pFF =
        pFFr)
      (_hpFFr : pFFr = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
        (𝟙 S) castP0),
    (d.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj castP0 = tF' := by
    intro Pr castP0 pFFr hcastpFF hpFFr
    have h1 := markedValuesFFMixed (U := S)
      (X := aF.mixed (stackActionQuotientForget T Istack
        (trivialCoherentAction (yonedaGrp.obj T) Istack.val)))
      (Y := stackActionQuotient T Istack (trivialCoherentAction (yonedaGrp.obj T) Istack.val))
      (Z := StackOver.ofSlice Istack.val Istack.property.1 Istack.property.2)
      (aF.toQuotient (stackActionQuotientForget T Istack
        (trivialCoherentAction (yonedaGrp.obj T) Istack.val)))
      (trivialActionQuotientProjection T Istack d hd) (trivialActionMixedProjection 1 Istack hd aF)
      (trivialActionMixedProjection_left 1 Istack hd aF) mF pFF tF hpFF hρF
    have h2 := markedValuesFFQuotient T Istack d hd pFF hB castP0 pFFr hcastpFF hpFFr
    exact SliceExtension.mk_injective (h2.symm.trans (h1.symm.trans htFeq))

theorem markedValuesFFLabel (Istack : FppfSliceStack S)
    (d : (stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)))).1 ⟶ Istack.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) Istack Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val) (𝟙 _) d)
    :
    let Pr := stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup (yonedaGrp.map (𝟙 T)))
    ∀ (castP0 : Pr.1.obj ⟨op (Over.mk (𝟙 S))⟩),
    let t : Pr.1.CoGrothendieck := ⟨Over.mk (𝟙 S), castP0⟩
    let w := Pr.2.val.functor.obj t
    ∃ σ : Over.mk (𝟙 S) ⟶ ((torsorTotalSpace T).obj w.base).X,
      Nonempty (coherentEquivariantMap_at T
        ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup (yonedaGrp.map (𝟙 T)))
        ((torsorTotalSpace T).obj w.base) (Over.mk (𝟙 S)) σ w.fiber ≅
        (d.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj castP0) := by
  intro Pr castP0 t w
  obtain ⟨σ⟩ := markedValuesFFSection w.base (Functor.congr_obj Pr.2.property t)
  refine ⟨σ, ?_⟩
  let A := trivialCoherentAction (yonedaGrp.obj T) Istack.val
  let B := A.restrictGroup (yonedaGrp.map (𝟙 T))
  let b := (yonedaGrp.obj T).singleObjSection.toFunctor.obj (op (Over.mk (𝟙 S)))
  let l : SchemeActionLabels T ((torsorTotalSpace T).obj w.base) := ⟨b, ⟨⟨σ⟩⟩⟩
  let x := coherentEquivariantMap_at T B ((torsorTotalSpace T).obj w.base) (Over.mk (𝟙 S)) σ w.fiber
  have e : (w.fiber.val.obj l).base = b := Functor.congr_obj w.fiber.property l
  have hcast : ∀ {C D : Cat.{0,1}} (h : C = D) (z : C),
      HEq ((eqToHom h).toFunctor.obj z) z := by
    rintro C D rfl z
    rfl
  have hE : (⟨b, x⟩ : B.action.Grothendieck) = w.fiber.val.obj l :=
    Pseudofunctor.Grothendieck.ext e.symm (hcast _ _)
  obtain ⟨χ, -, -⟩ := contact_cocone_raw (𝟙 T) Istack Istack A (𝟙 _) d hd
  apply markedValuesFFVertical Istack
  have a := χ t l x hE
  dsimp only [Functor.comp_obj] at a
  rw [coconeForgetLabels_obj, CoherentGroupPresheafAction.restrictGroupHom_eq_whiskerLeft] at a
  exact a

/-- The FF section transport for `bigJFixed_marked_values`: the cast presentation
point maps to the trivial-action fibre point, and a section of the torsor total
space evaluates to that point. -/
theorem markedValuesFF (Istack : FppfSliceStack S)
    (d : (stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)))).1 ⟶ Istack.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) Istack Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val) (𝟙 _) d)
    {v dI : ℤ} (aF : EdidinGrahamStablePair (K := ℂ) 1 v dI)
    (mF : (aF.mixed (stackActionQuotientForget T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val))).X.toSchPseudofunctor.obj ⟨op S⟩)
    (tF : (StackOver.ofSlice Istack.val Istack.property.1
      Istack.property.2).X.toSchPseudofunctor.obj ⟨op S⟩)
    (tF' : Istack.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (htFeq : tF = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk (𝟙 S) tF')
    (pFF : (stackActionQuotient T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val)).X.toSchPseudofunctor.obj ⟨op S⟩)
    (hB : (trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)) =
      trivialCoherentAction (yonedaGrp.obj T) Istack.val)
    (hpFF : pFF = ((aF.toQuotient (stackActionQuotientForget T Istack
      (trivialCoherentAction (yonedaGrp.obj T) Istack.val))).left.app ⟨op S⟩).toFunctor.obj mF)
    (hρF : tF = ((trivialActionMixedProjection 1 Istack hd aF).left.app ⟨op S⟩).toFunctor.obj mF) :
    let Pr := stackActionQuotientSlicePresentation T Istack
      ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
        (yonedaGrp.map (𝟙 T)));
    ∀ (castP0 : Pr.1.obj ⟨op (Over.mk (𝟙 S))⟩)
      (pFFr : (HodgeAtoms.Nodes.def.stack_layer.slice_extension.sliceExtension Pr.1).obj ⟨op S⟩)
      (_hcastpFF : cast (congrArg (fun B =>
          ↥((stackActionQuotient T Istack B).X.toSchPseudofunctor.obj ⟨op S⟩)) hB.symm) pFF =
        pFFr)
      (_hpFFr : pFFr = HodgeAtoms.Nodes.def.stack_layer.slice_extension.SliceExtension.mk
        (𝟙 S) castP0),
    (d.app ⟨op (Over.mk (𝟙 S))⟩).toFunctor.obj castP0 = tF' ∧
    ∃ sFF : Over.mk (𝟙 S) ⟶ ((torsorTotalSpace T).obj
        ((sliceExtensionTotalComparison Pr.1 ⋙ Pr.2.val.functor).obj ⟨S, pFFr⟩).base).X,
      Nonempty (coherentEquivariantMap_at T
        ((trivialCoherentAction (yonedaGrp.obj T) Istack.val).restrictGroup
          (yonedaGrp.map (𝟙 T)))
        ((torsorTotalSpace T).obj
          ((sliceExtensionTotalComparison Pr.1 ⋙ Pr.2.val.functor).obj ⟨S, pFFr⟩).base)
        (Over.mk (𝟙 S)) sFF
        ((sliceExtensionTotalComparison Pr.1 ⋙ Pr.2.val.functor).obj ⟨S, pFFr⟩).fiber ≅ tF') := by
    intro Pr castP0 pFFr hcastpFF hpFFr
    have h := markedValuesFFPoint Istack d hd aF mF tF tF' htFeq pFF hB hpFF hρF
      castP0 pFFr hcastpFF hpFFr
    refine ⟨h, ?_⟩
    rw [← h, hpFFr]
    exact markedValuesFFLabel Istack d hd castP0

end HodgeAtoms
