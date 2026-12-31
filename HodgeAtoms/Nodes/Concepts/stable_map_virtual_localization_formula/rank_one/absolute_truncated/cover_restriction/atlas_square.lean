module

public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_atlas_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.stackActionQuotientTotalMap
import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor.api
import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_postcomp_public.coherentEquivariantMapsFunctorMap.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_unit
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torsor_dm

/-!
# The square of the quotient maps of an equivariant map
-/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The lifting data marking the quotient atlas: its points evaluate to the points of the stack, and
its total functor is the total functor of the atlas. -/
private theorem exists_marked_atlas_lift {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∃ (N : StrictLiftData ((torsorTotalSpace G).op ⋙ coherentEquivariantMapsFunctor G A)
        (Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G))
      (mk0 : ∀ z : X.val.CoGrothendieck,
        (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).obj (N.pt z) ≅
          (actionSectionFunctor A X.property.1).obj (op z)),
      (∀ z, ∃ h, (Pseudofunctor.Grothendieck.forget A.action).map (mk0 z).hom = eqToHom h) ∧
      (∀ {z z' : X.val.CoGrothendieck} (f : z ⟶ z'),
        ((mk0 z').hom ≫ (actionSectionFunctor A X.property.1).map f.op ≫ (mk0 z).inv) ≫
          (((trivialTorsorPointedFamily G).evaluation A X.property.1).ev z.base).map (N.hom f) =
        ((trivialTorsorPointedFamily G).evaluation A X.property.1).θ f.base (N.pt z')) ∧
      Nonempty (Pseudofunctor.CoGrothendieck.map
          (stackActionQuotient_unit_marked_exists G X A).choose ⋙
        (stackActionQuotientSlicePresentation G X A).2.val.functor ≅ N.functor) := by
  obtain ⟨_, N, mk, hvert, hrel, θ, -⟩ :=
    (stackActionQuotient_unit_marked_exists G X A).choose_spec
  let s := trivialTorsorPointedFamily G
  let T := actionSectionFunctor A X.property.1
  let V := s.evaluation A X.property.1
  let mark : ∀ z : X.val.CoGrothendieck, (V.ev z.base).obj (N.pt z) ≅ T.obj (op z) :=
    fun z => eqToIso (s.evaluation_ev_obj A X.property.1 z.base (N.pt z)) ≪≫ mk z
  refine ⟨N, mark, ?_, ?_, ⟨θ⟩⟩
  · intro z
    let p := Pseudofunctor.Grothendieck.forget A.action
    have ht := Functor.congr_obj (actionSectionFunctor_forget A X.property.1) (op z)
    have he := s.evaluation_ev_obj A X.property.1 z.base (N.pt z)
    obtain ⟨h, hh⟩ := hvert z
    have hm : p.map (mk z).hom = eqToHom h := hh
    refine ⟨(congrArg p.obj he).trans h, ?_⟩
    change p.map ((eqToIso he).hom ≫ (mk z).hom) = _
    rw [p.map_comp, hm, eqToIso.hom, eqToHom_map, eqToHom_trans]
  · intro z z' f
    let y := (trivialTorsorFunctor G).obj z'.base
    have : @IsFppfGTorsor S G.X y.base ((torsorTotalSpace G).obj y).X _
        ((torsorTotalSpace G).obj y).mod y.fiber.π := y.fiber.isTorsor
    let ini := torsorSectionIsInitialLabelledPoint G ((torsorTotalSpace G).obj y)
      y.fiber.π (s.sec z'.base) (s.sec_π z'.base)
    let m := ini.to ((schemeActionLabelsMap G ((torsorTotalSpace G).map
      ((trivialTorsorFunctor G).map f.base))).obj (unitLabel (s.sec z.base)))
    refine Eq.trans (congrArg (fun w => ((mark z').hom ≫ T.map f.op ≫ (mark z).inv) ≫ w)
      (s.evaluation_map_eq X.property.1 z.base (N.hom f))) ?_
    refine Eq.trans ?_ (s.evaluation_θ_eq X.property.1 f.base (N.pt z') m).symm
    exact marked_relation_reverse _ _ _ _ _ _ _ _ _ (hrel f m)

/-- For a `G`-equivariant map `f : X ⟶ Y` of stacks with `G`-action, the quotient map `X ⟶ [X/G]` is the
base change of the quotient map `Y ⟶ [Y/G]` along the map `[X/G] ⟶ [Y/G]` induced by `f`. -/
theorem stackActionQuotientAtlasMap_isTwoCartesian {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action) :
    IsTwoCartesian (stackActionQuotientAtlasMap G X A).left
      (coherentActionUnderlyingMap G X A Y D f).left
      (stackActionQuotientMap G X Y A D f).left
      (stackActionQuotientAtlasMap G Y D).left := by
  obtain ⟨L, i, hi, hL, ⟨θ⟩⟩ := exists_marked_atlas_lift G X A
  obtain ⟨L', i', hi', hL', ⟨θ'⟩⟩ := exists_marked_atlas_lift G Y D
  have hF := X.property.1
  have hF' := Y.property.1
  obtain ⟨full, ess⟩ := StrictEvaluation.strictLiftData_cartesian_of
    (unitFunctor_sectionEvaluation A hF) (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
    L i (fun z => by
      obtain ⟨h, e⟩ := hi z
      refine IsHomLift.of_fac' _ _ (i z).hom
        ((congrArg (Pseudofunctor.Grothendieck.forget A.action).obj rfl).trans
          (h.trans (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z))))
        (Functor.congr_obj (actionSectionFunctor_forget A hF) (op z)) ?_
      rw [e]
      simp) hL
  obtain ⟨full', -⟩ := StrictEvaluation.strictLiftData_cartesian_of
    (unitFunctor_sectionEvaluation D hF') (fun _ => coherentEquivariantMapFibreGroupoid G D hF' _)
    L' i' (fun z => by
      obtain ⟨h, e⟩ := hi' z
      refine IsHomLift.of_fac' _ _ (i' z).hom
        (h.trans (Functor.congr_obj (actionSectionFunctor_forget D hF') (op z)))
        (Functor.congr_obj (actionSectionFunctor_forget D hF') (op z)) ?_
      rw [e]
      simp) hL'
  obtain ⟨e, he⟩ := actionSectionFunctor_naturality A D hF hF' f
  let f' : X.val ⟶ Y.val := A.restrict ▸ D.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft f
  let m := Pseudofunctor.CoGrothendieck.map f'
  have hN : ∃ N : L.functor ⋙ stackActionQuotientTotalMap G f ≅ m ⋙ L'.functor,
      ∀ z, ∃ h, (N.hom.app z).base = eqToHom h := by
    let φ : coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G D :=
      { app := fun Q => (coherentEquivariantMapsPostcomp G f Q.unop).toCatHom
        naturality := fun {Q Q'} a => by
          apply Cat.Hom.ext
          apply eq_of_comp_fiberInclusion
          rfl }
    have hφ : coherentEquivariantMapsFunctorMap G f = φ :=
      coherentEquivariantMapsFunctorMap_def G f
    let κ := Functor.whiskerLeft (torsorTotalSpace G).op φ
    unfold stackActionQuotientTotalMap
    rw [hφ]
    let V := (trivialTorsorPointedFamily G).evaluation A hF
    let V' := (trivialTorsorPointedFamily G).evaluation D hF'
    obtain ⟨ξ, hξ⟩ := exists_lift_compatible V V'
      κ (Pseudofunctor.Grothendieck.map f)
      (Pseudofunctor.Grothendieck.map_comp_forget f)
      (fun d x => (trivialTorsorPointedFamily G).evaluation_obj_postcomp hF hF' f d x)
      (fun d _ _ ξ => (trivialTorsorPointedFamily G).evaluation_map_postcomp hF hF' f d ξ _ _)
      (fun g x h₂ => (trivialTorsorPointedFamily G).evaluation_θ_postcomp hF hF' f g x _ h₂)
      (fun d _ _ ξ => vertical_of_isHomLift _ _
        ((trivialTorsorPointedFamily G).evaluation_ev_lift D hF' d ξ))
      m (Pseudofunctor.CoGrothendieck.forget Y.val) (actionSectionFunctor A hF)
      (actionSectionFunctor D hF') e (fun z => vertical_of_isHomLift _ _ (he z)) L L' i
      hi i'
      (fun z => by
        obtain ⟨h, e⟩ := hi' z
        refine ⟨h.symm, ?_⟩
        apply (cancel_epi ((Pseudofunctor.Grothendieck.forget D.action).map (i' z).hom)).1
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, e, eqToHom_trans, eqToHom_refl])
      hL hL'
    exact StrictLiftData.exists_mapIso
      (β := Pseudofunctor.CoGrothendieck.forget Y.val ⋙ trivialTorsorFunctor G) κ m L L'
      (fun _ => coherentEquivariantMapFibreGroupoid G D hF' _) ξ (fun g e₀ => hξ g e₀)
  obtain ⟨N, hNbase⟩ := hN
  obtain ⟨-, ess'⟩ := StrictEvaluation.strictLiftData_cartesian_of
    (unitFunctor_sectionEvaluation D hF') (fun _ => coherentEquivariantMapFibreGroupoid G D hF' _)
    L' i' (fun z => by
      obtain ⟨h, e⟩ := hi' z
      refine IsHomLift.of_fac' _ _ (i' z).hom
        (h.trans (Functor.congr_obj (actionSectionFunctor_forget D hF') (op z)))
        (Functor.congr_obj (actionSectionFunctor_forget D hF') (op z)) ?_
      rw [e]
      simp) hL'
  obtain ⟨k, t, eK, et, sq, -, -⟩ := stackActionQuotientMap_isTwoCartesian_of_unitFunctors G X Y A D f
    L.functor L'.functor L.functor_forget L'.functor_forget N hNbase full ess full'
  obtain ⟨σ⟩ := stackActionQuotientAtlasMap_iso_of_total G X A k L.functor θ eK
  obtain ⟨τ⟩ := stackActionQuotientAtlasMap_iso_of_total G Y D t L'.functor θ' et
  exact isTwoCartesian_of_iso_top_bot σ τ sq

end HodgeAtoms.Stack
