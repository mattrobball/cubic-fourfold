module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.«def».stack_layer.trivial_torsor_functor
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.stackActionQuotientProjection
public import HodgeAtoms.Nodes.«def».stack_layer.strict_cogrothendieck_lift
public import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation
import HodgeAtoms.Nodes.«def».stack_layer.equivariant_unit_functor
import HodgeAtoms.Nodes.«def».stack_layer.section_evaluation_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.strong_trans_of_fibred_functor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_descent
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_section_functor
import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_cancel
import HodgeAtoms.Nodes.«def».stack_layer.pointed_torsor_family_evaluation.marked.api
import HodgeAtoms.Nodes.Concepts.coherent_equivariant_map_fibre_groupoid

public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_marked
import HodgeAtoms.Nodes.Concepts.torsor_section_is_initial_labelled_point

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

universe u

namespace HodgeAtoms.Stack

/-- Read a marked component equation as a comparison of evaluations before
transporting the source and target objects. -/
theorem marked_relation_reverse {C : Type*} [Category* C] {x x' p r y y' w v : C}
    (e₁ : x' = x) (i' : x ⟶ p) (t : p ⟶ r) (iv : r ⟶ y) (e₂ : y' = y)
    (a : y ⟶ w) (b : x ⟶ w) (h₂ : w = v) (h₃ : w = v)
    (h : i' ≫ t ≫ iv ≫ a = b) :
    ((eqToHom e₁ ≫ i') ≫ t ≫ (iv ≫ eqToHom e₂.symm)) ≫ eqToHom e₂ ≫ a ≫ eqToHom h₂ =
      eqToHom e₁ ≫ b ≫ eqToHom h₃ := by
  subst e₁ e₂ h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Category.assoc]
  exact h

/-- The chosen marked unit of the quotient has a Cartesian lift to the
category of torsors with equivariant maps, over the trivial torsor functor. -/
theorem markedUnit_cartesian {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    let P := stackActionQuotientSlicePresentation G X A
    let j := (stackActionQuotient_unit_marked_exists G X A).choose
  ∃ (Φ : X.val.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
      Pseudofunctor.CoGrothendieck.forget X.val ⋙ trivialTorsorFunctor G)
    (θ : Pseudofunctor.CoGrothendieck.map j ⋙ P.2.val.functor ≅ Φ),
    (∀ x, ∃ h, (stackActionQuotientProjection G A).map (θ.hom.app x) = eqToHom h) ∧
    (∀ {z z' : X.val.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
      n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
        eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
          ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
    ∀ (y : StackActionQuotientTotal G A) (U : Over S)
      (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
      ∃ (z : X.val.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
        k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
          (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom := by
  intro P j
  obtain ⟨_, N, mk, hvert, hrel, θ, hθ⟩ :=
    (stackActionQuotient_unit_marked_exists G X A).choose_spec
  let s := trivialTorsorPointedFamily G
  let T := actionSectionFunctor A X.property.1
  let V := s.evaluation A X.property.1
  let mark : ∀ z : X.val.CoGrothendieck, (V.ev z.base).obj (N.pt z) ≅ T.obj (op z) :=
    fun z => eqToIso (s.evaluation_ev_obj A X.property.1 z.base (N.pt z)) ≪≫ mk z
  refine ⟨N.functor, N.functor_forget, θ, hθ,
    StrictEvaluation.strictLiftData_cartesian_of (unitFunctor_sectionEvaluation A X.property.1)
      (fun _ => coherentEquivariantMapFibreGroupoid G A X.property.1 _) N mark ?_ ?_⟩
  · intro z
    let p := Pseudofunctor.Grothendieck.forget A.action
    have ht := Functor.congr_obj (actionSectionFunctor_forget A X.property.1) (op z)
    have he := s.evaluation_ev_obj A X.property.1 z.base (N.pt z)
    obtain ⟨h, hh⟩ := hvert z
    have hm : p.map (mk z).hom = eqToHom h := hh
    refine IsHomLift.of_fac' p _ (mark z).hom ((congrArg p.obj he).trans (h.trans ht)) ht ?_
    change p.map ((eqToIso he).hom ≫ (mk z).hom) = _
    rw [p.map_comp, hm, eqToIso.hom, eqToHom_map]
    simp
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

end HodgeAtoms.Stack
