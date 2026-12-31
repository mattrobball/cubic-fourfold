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
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_total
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.marked_values_ff
import HodgeAtoms.Nodes.Concepts.is_natural_mixed_stable_map.evaluation_aligned
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientSliceMap.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_underlying

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local irreducible] stackActionQuotientSlicePresentation
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

section
variable {U : Scheme.{0}} (G : Grp (Over U))
  [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
  (X : FppfSliceStack U) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)

theorem markedValuesMk (F : LocallyDiscrete (Over U)ᵒᵖ ⥤ᵖ Cat.{0,1})
    (x : (sliceExtension F).obj ⟨op U⟩) (h : SliceExtension.g x = 𝟙 U) :
    ∃ y, x = SliceExtension.mk (F := F) (𝟙 U) y := by
  rw [← h]
  exact ⟨_, (SliceExtension.mk_eta x).symm⟩

def markedValuesLiftTotal (w : StackActionQuotientTotal G A)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) : Prop :=
  ∃ s : Over.mk (𝟙 U) ⟶ ((torsorTotalSpace G).obj w.base).X,
    Nonempty (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base)
      (Over.mk (𝟙 U)) s w.fiber ≅ y)

def markedValuesLift (p : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) : Prop :=
  let P := stackActionQuotientSlicePresentation G X A
  markedValuesLiftTotal G X A ((sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor).obj ⟨U,p⟩) y

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
theorem markedValuesLiftAlong (w z : StackActionQuotientTotal G A) (f : w ⟶ z)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLiftTotal G X A w y) :
    markedValuesLiftTotal G X A z y := by
  obtain ⟨s, ⟨e⟩⟩ := h
  let t := s ≫ ((torsorTotalSpace G).map f.base).hom
  obtain ⟨i⟩ := coherentEquivariantMap_at_aligned G A
    ((torsorTotalSpace G).map f.base) w.fiber z.fiber f.fiber (𝟙 (Over.mk (𝟙 U)))
    s t (Category.id_comp t).symm (X.property.1 _)
  let a := coherentEquivariantMap_at G A ((torsorTotalSpace G).obj z.base) (Over.mk (𝟙 U)) t z.fiber
  have : IsGroupoid (X.val.obj ⟨op (Over.mk (𝟙 U))⟩) := X.property.1 _
  exact ⟨t, ⟨asIso ((X.val.mapId ⟨op (Over.mk (𝟙 U))⟩).inv.toNatTrans.app a ≫ i.inv ≫ e.hom)⟩⟩

theorem markedValuesLiftIso (p q : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩)
    (f : p ⟶ q) (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLift G X A p y) :
    markedValuesLift G X A q y := by
  let P := stackActionQuotientSlicePresentation G X A
  let W := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  exact markedValuesLiftAlong G X A (W.obj ⟨U,p⟩) (W.obj ⟨U,q⟩)
    (W.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension P.1) U).map f)) y h

theorem markedValuesLiftCast (B : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (e : A = B) (p : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (hp : SliceExtension.g p = 𝟙 U)
    (h : ∀ (c : (stackActionQuotientSlicePresentation G X B).1.obj ⟨op (Over.mk (𝟙 U))⟩),
      cast (congrArg (fun D => ↥((stackActionQuotient G X D).X.toSchPseudofunctor.obj ⟨op U⟩)) e) p =
        SliceExtension.mk (𝟙 U) c → markedValuesLift G X B (SliceExtension.mk (𝟙 U) c) y) :
    markedValuesLift G X A p y := by
  subst B
  obtain ⟨c,hc⟩ := markedValuesMk _ p hp
  exact hc.symm ▸ h c hc

theorem markedValuesLiftMap (Z : FppfSliceStack U)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj G) Z.val)
    (α : A.action ⟶ B.action)
    (p : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩)
    (y' : A.action.obj ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op (Over.mk (𝟙 U)))⟩)
    (hy : HEq y y') (z : Z.val.obj ⟨op (Over.mk (𝟙 U))⟩)
    (hz : HEq z ((α.app ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj
      (op (Over.mk (𝟙 U)))⟩).toFunctor.obj y'))
    (h : markedValuesLift G X A p y) :
    markedValuesLift G Z B (((stackActionQuotientMap G X Z A B α).left.app
      ⟨op U⟩).toFunctor.obj p) z := by
  let P := stackActionQuotientSlicePresentation G X A
  let Q := stackActionQuotientSlicePresentation G Z B
  let w := P.2.val.functor.obj p.1
  obtain ⟨e, -⟩ := stackActionQuotientSliceMap_comparison G X Z A B α
  have hp := stackActionQuotient_isStack G X A P.1 P.2.val P.2.property
  have hq := stackActionQuotient_isStack G Z B Q.1 Q.2.val Q.2.property
  have he := StackOver.ofSliceMap_app_obj hp.1 hq.1 hp.2 hq.2
    (stackActionQuotientSliceMap G X Z A B α) U p
  unfold stackActionQuotientMap
  rw [he]
  refine markedValuesLiftAlong G Z B ((stackActionQuotientTotalMap G α).obj w) _
    (e.inv.app p.1) z ?_
  obtain ⟨s, ⟨i⟩⟩ := h
  refine ⟨s, ?_⟩
  let a : X.val ⟶ Z.val := A.restrict ▸ B.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  exact ⟨eqToIso (coherentEquivariantMap_at_totalMap G α w _ s) ≪≫
    (a.app ⟨op (Over.mk (𝟙 U))⟩).toFunctor.mapIso i ≪≫
    eqToIso (coherentAction_restrict_obj G A B α _ y y' hy z hz)⟩

theorem markedValuesLiftAt (p : (stackActionQuotient G X A).X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLift G X A p y) :
    let P := stackActionQuotientSlicePresentation G X A
    let w := (sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor).obj ⟨U,p⟩
    ∃ s : Over.mk (𝟙 U) ⟶ ((torsorTotalSpace G).obj w.base).X,
      Nonempty (coherentEquivariantMap_at G A ((torsorTotalSpace G).obj w.base)
        (Over.mk (𝟙 U)) s w.fiber ≅ y) := h

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
theorem markedValuesChangeAt (R : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (w : StackActionQuotientTotal G R) (z : StackActionQuotientTotal G A)
    (m : ((torsorTotalSpace G).obj w.base).X ⟶ ((torsorTotalSpace G).obj z.base).X)
    (he : ∀ (s : Over.mk (𝟙 U) ⟶ ((torsorTotalSpace G).obj w.base).X),
      Nonempty (coherentEquivariantMap_at G R ((torsorTotalSpace G).obj w.base)
        (Over.mk (𝟙 U)) s w.fiber ≅ coherentEquivariantMap_at G A
        ((torsorTotalSpace G).obj z.base) (Over.mk (𝟙 U)) (s ≫ m) z.fiber))
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLiftTotal G X R w y) :
    markedValuesLiftTotal G X A z y := by
  obtain ⟨s, ⟨i⟩⟩ := h
  exact ⟨s ≫ m, ⟨(he s).some.symm ≪≫ i⟩⟩

omit [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom] in
theorem markedValuesChangeGiven (ρ : G ⟶ G)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    {E : Type*} [Category E] (F : E ⥤ StackActionQuotientTotal G R)
    (W : E ⥤ StackActionQuotientTotal G A)
    (hc : HasTorsorComparison ρ (X := X) R A F W)
    (x : E) (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLiftTotal G X R (F.obj x) y) :
    markedValuesLiftTotal G X A (W.obj x) y :=
  hc.maps.elim fun m hm => markedValuesChangeAt G X A R (F.obj x) (W.obj x) (m x)
    (hm.2.2.2 x (Over.mk (𝟙 U))) y h

theorem markedValuesLiftChange (ρ : G ⟶ G)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (R : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hR : R = A.restrictGroup (yonedaGrp.map ρ))
    (δ : StackOver.Hom (stackActionQuotient G X R) (stackActionQuotient G X A))
    (hδ : HEq δ (stackActionQuotientChangeGroupMap G ρ X A c))
    (p : (stackActionQuotient G X R).X.toSchPseudofunctor.obj ⟨op U⟩)
    (y : X.val.obj ⟨op (Over.mk (𝟙 U))⟩) (h : markedValuesLift G X R p y) :
    markedValuesLift G X A ((δ.left.app ⟨op U⟩).toFunctor.obj p) y := by
  let P := stackActionQuotientSlicePresentation G X R
  let Q := stackActionQuotientSlicePresentation G X A
  let WH := sliceExtensionTotalComparison P.1 ⋙ P.2.val.functor
  let WG := sliceExtensionTotalComparison Q.1 ⋙ Q.2.val.functor
  exact markedValuesChangeGiven G X A ρ R WH (Pseudofunctor.CoGrothendieck.map δ.left ⋙ WG)
    (changeGroupMap_presentations ρ X A c hc R hR δ hδ WH rfl WG rfl) ⟨U,p⟩ y h

end

theorem markedValuesLiftTrivial (F : FppfSliceStack S)
    (d : (stackActionQuotientSlicePresentation T F
      ((trivialCoherentAction (yonedaGrp.obj T) F.val).restrictGroup
        (yonedaGrp.map (𝟙 T)))).1 ⟶ F.val)
    (hd : IsTorsorQuotientCoconeEvaluation (𝟙 T) F F
      (trivialCoherentAction (yonedaGrp.obj T) F.val) (𝟙 _) d)
    {v k : ℤ} (a : EdidinGrahamStablePair (K := ℂ) 1 v k)
    (m : (a.mixed (stackActionQuotientForget T F
      (trivialCoherentAction (yonedaGrp.obj T) F.val))).X.toSchPseudofunctor.obj ⟨op S⟩)
    (y : F.val.obj ⟨op (Over.mk (𝟙 S))⟩)
    (hy : ((trivialActionMixedProjection 1 F hd a).left.app ⟨op S⟩).toFunctor.obj m =
      SliceExtension.mk (𝟙 S) y)
    (hm : (a.mixed (stackActionQuotientForget T F
      (trivialCoherentAction (yonedaGrp.obj T) F.val))).str m = 𝟙 S) :
    markedValuesLift T F (trivialCoherentAction (yonedaGrp.obj T) F.val)
      (((a.toQuotient (stackActionQuotientForget T F
        (trivialCoherentAction (yonedaGrp.obj T) F.val))).left.app ⟨op S⟩).toFunctor.obj m) y := by
  let A := trivialCoherentAction (yonedaGrp.obj T) F.val
  let q := a.toQuotient (stackActionQuotientForget T F A)
  let p := (q.left.app ⟨op S⟩).toFunctor.obj m
  have e : A.restrictGroup (yonedaGrp.map (𝟙 T)) = A := trivialCoherentAction_restrictGroup _ _
  refine markedValuesLiftCast T F A _ e.symm p y ((StackOver.Hom.str_app q S m).trans hm) ?_
  intro c hc
  exact (markedValuesFF F d hd a m _ y hy p e rfl rfl c _ hc rfl).2

end HodgeAtoms
