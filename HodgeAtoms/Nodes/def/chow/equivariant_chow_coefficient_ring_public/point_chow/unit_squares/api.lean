module

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
public import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_smooth
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import HodgeAtoms.Nodes.«def».stack_layer.total_square_transport
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_is_equivalence
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural
import all HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- A single marked target functor gives locally lifting Cartesian squares
for all equivariant maps to a given action. -/
theorem exists_markedUnitSquares {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (Y : FppfSliceStack S)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) :
    ∃ Φ' : Y.val.CoGrothendieck ⥤ StackActionQuotientTotal G D,
      (∀ z : Y.val.CoGrothendieck,
        ∃ k : SchemeActionLabels G ((torsorTotalSpace G).obj (Φ'.obj z).base),
          Nonempty ((Φ'.obj z).fiber.val.obj k ≅ (actionSectionFunctor D Y.property.1).obj (op z)) ∧
          IsIso (k.fiber.down.as ≫ (Φ'.obj z).base.fiber.π)) ∧
      ∀ (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
        (f : A.action ⟶ D.action),
    ∃ (k : StackInGroupoids.Hom (StackOver.ofSlice X.val X.property.1 X.property.2).X
        (stackActionQuotient G X A).X)
      (t : StackInGroupoids.Hom (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X
        (stackActionQuotient G Y D).X),
      IsTwoCartesian k (coherentActionUnderlyingMap G X A Y D f).left
        (stackActionQuotientMap G X Y A D f).left t ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map t ⋙
        (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
          (stackActionQuotientSlicePresentation G Y D).2.val.functor) ≅
        sliceExtensionTotalComparison Y.val ⋙ Φ') ∧
      ∀ (T : Scheme.{u}) (b : (stackActionQuotient G Y D).X.toSchPseudofunctor.obj ⟨op T⟩),
        ∃ (W : Scheme.{u}) (g : W ⟶ T), Flat g ∧ LocallyOfFinitePresentation g ∧ Surjective g ∧
          ∃ y : (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor.obj
              ⟨op W⟩,
            Nonempty ((t.app ⟨op W⟩).toFunctor.obj y ≅
              ((stackActionQuotient G Y D).X.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj
                b) := by

  obtain ⟨L', i', hi', hL', full', ess'⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation D Y.property.1)
      (fun _ => coherentEquivariantMapFibreGroupoid G D Y.property.1 _)
  refine ⟨L'.functor, ?_, ?_⟩
  · intro z
    let s₀ := trivialTorsorPointedFamily G
    rw [StrictLiftData.functor_obj]
    refine ⟨unitLabel (s₀.sec z.base),
      ⟨eqToIso (s₀.evaluation_ev_obj D Y.property.1 z.base (L'.pt z)).symm ≪≫ i' z⟩, ?_⟩
    exact (congrArg IsIso (s₀.sec_π z.base)).mpr inferInstance
  intro X A α
  obtain ⟨L, i, hi, hL, full, ess⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A X.property.1)
      (fun _ => coherentEquivariantMapFibreGroupoid G A X.property.1 _)
  obtain ⟨e, he⟩ := actionSectionFunctor_naturality A D X.property.1 Y.property.1 α
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  let m := Pseudofunctor.CoGrothendieck.map f'
  have hN : ∃ N : L.functor ⋙ stackActionQuotientTotalMap G α ≅ m ⋙ L'.functor,
      ∀ z, ∃ h, (N.hom.app z).base = eqToHom h := by
    let φ : coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G D :=
      { app := fun Q => (coherentEquivariantMapsPostcomp G α Q.unop).toCatHom
        naturality := fun {Q Q'} a => by
          apply Cat.Hom.ext
          apply eq_of_comp_fiberInclusion
          rfl }
    have hφ : coherentEquivariantMapsFunctorMap G α = φ :=
      coherentEquivariantMapsFunctorMap_def G α
    let κ := Functor.whiskerLeft (torsorTotalSpace G).op φ
    unfold stackActionQuotientTotalMap
    rw [hφ]
    let V := (trivialTorsorPointedFamily G).evaluation A X.property.1
    let V' := (trivialTorsorPointedFamily G).evaluation D Y.property.1
    obtain ⟨ξ, hξ⟩ := exists_lift_compatible V V'
      κ (Pseudofunctor.Grothendieck.map α)
      (Pseudofunctor.Grothendieck.map_comp_forget α)
      (fun d x => (trivialTorsorPointedFamily G).evaluation_obj_postcomp X.property.1 Y.property.1 α d x)
      (fun d _ _ ξ => (trivialTorsorPointedFamily G).evaluation_map_postcomp X.property.1 Y.property.1 α d ξ _ _)
      (fun g x h₂ => (trivialTorsorPointedFamily G).evaluation_θ_postcomp X.property.1 Y.property.1 α g x _ h₂)
      (fun d _ _ ξ => vertical_of_isHomLift _ _
        ((trivialTorsorPointedFamily G).evaluation_ev_lift D Y.property.1 d ξ))
      m (Pseudofunctor.CoGrothendieck.forget Y.val) (actionSectionFunctor A X.property.1)
      (actionSectionFunctor D Y.property.1) e (fun z => vertical_of_isHomLift _ _ (he z)) L L' i
      (fun z => vertical_of_isHomLift _ _ (hi z)) i'
      (fun z => vertical_inv _ _ (vertical_of_isHomLift _ _ (hi' z))) hL hL'
    exact StrictLiftData.exists_mapIso (β := Pseudofunctor.CoGrothendieck.forget Y.val ⋙ trivialTorsorFunctor G) κ m L L'
      (fun _ => coherentEquivariantMapFibreGroupoid G D Y.property.1 _) ξ (fun f e₀ => hξ f e₀)
  obtain ⟨N, hNbase⟩ := hN
  obtain ⟨a, t, _, et, hsq, _, _⟩ :=
    stackActionQuotientMap_isTwoCartesian_of_unitFunctors G X Y A D α L.functor L'.functor
      L.functor_forget L'.functor_forget N hNbase full ess full'
  refine ⟨a, t, hsq, ⟨et⟩, fun T b => ?_⟩
  have := sliceExtensionTotalComparison_isEquivalence Y.val
  have := sliceExtensionTotalComparison_isEquivalence (stackActionQuotientSlicePresentation G Y D).1
  have : (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective :
      MorphismProperty Scheme.{u}).RespectsIso := inferInstance
  obtain ⟨W, g, ⟨⟨h₁, h₂⟩, h₃⟩, hy⟩ := exists_local_lift_of_cover
    (stackActionQuotientProjection G D) _ _
    (fun T => (stackActionQuotient G Y D).X.isGroupoid _) t
    (sliceExtensionTotalComparison Y.val) _
    ((congrArg (sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G Y D).1 ⋙
      · ⋙ Over.forget S) (stackActionQuotientSlicePresentation G Y D).2.property).trans
        (totalComparison_forget _))
    L'.functor et (@Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) (fun y => by
      obtain ⟨E, π, hflat, hlfp, hsurj, h⟩ := exists_trivializing_cover G Y D y
      refine ⟨E, π, ⟨⟨hflat, hlfp⟩, hsurj⟩, fun y' n l hl => ?_⟩
      obtain ⟨ζ⟩ := h y' n l hl
      obtain ⟨z, -, k, -⟩ := ess' y' _ ζ
      exact ⟨z, ⟨k⟩⟩) T b
  exact ⟨W, g, h₁, h₂, h₃, hy⟩

end HodgeAtoms.Stack
