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
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_natural

/-! # One unit functor of an action quotient serves all equivariant maps into the stack

The unit functor of the target of an equivariant map can be fixed before the map is given. -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

universe u

private theorem vertical_inv {E B : Type*} [Category* E] [Category* B] (p : E ⥤ B)
    {x y : E} (i : x ≅ y) (h : ∃ e, p.map i.hom = eqToHom e) : ∃ e, p.map i.inv = eqToHom e := by
  obtain ⟨e, h⟩ := h
  exact ⟨e.symm, congrArg Iso.inv (show p.mapIso i = eqToIso e from Iso.ext h)⟩

/-- For a stack `F'` with an action of `G` there is one functor from `F'` to its quotient, cartesian
over the trivial torsors, such that every equivariant map `F ⟶ F'` commutes with it and with a
functor from `F` to its quotient that is cartesian over the trivial torsors. -/
theorem exists_equivariantUnitFunctor_natural_of_target {S : Scheme.{u}} {G : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    {F' : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (A' : CoherentGroupPresheafAction (yonedaGrp.obj G) F')
    (hF' : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F'.obj ⟨U⟩)) :
    ∃ (Φ' : F'.CoGrothendieck ⥤ StackActionQuotientTotal G A')
      (hΦ' : Φ' ⋙ Pseudofunctor.CoGrothendieck.forget _ =
        Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G),
      (∀ {z z' : F'.CoGrothendieck} (n : Φ'.obj z ⟶ Φ'.obj z') (g : z.base ⟶ z'.base),
        n.base ≫ eqToHom (Functor.congr_obj hΦ' z') =
          eqToHom (Functor.congr_obj hΦ' z) ≫ (trivialTorsorFunctor G).map g →
            ∃! h : z ⟶ z', h.base = g ∧ Φ'.map h = n) ∧
      (∀ (y : StackActionQuotientTotal G A') (U : Over S)
        (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
        ∃ (z : F'.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ'.obj z),
          k.hom.base ≫ eqToHom (Functor.congr_obj hΦ' z) ≫
            (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom) ∧
      ∀ {F : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
        (A : CoherentGroupPresheafAction (yonedaGrp.obj G) F)
        (_ : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩)) (α : A.action ⟶ A'.action),
        ∃ (Φ : F.CoGrothendieck ⥤ StackActionQuotientTotal G A)
          (hΦ : Φ ⋙ Pseudofunctor.CoGrothendieck.forget _ =
            Pseudofunctor.CoGrothendieck.forget F ⋙ trivialTorsorFunctor G)
          (N : Φ ⋙ stackActionQuotientTotalMap G α ≅
            Pseudofunctor.CoGrothendieck.map (show F ⟶ F' from A.restrict ▸ A'.restrict ▸
              (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α) ⋙ Φ'),
          (∀ z, ∃ h, (N.hom.app z).base = eqToHom h) ∧
          (∀ {z z' : F.CoGrothendieck} (n : Φ.obj z ⟶ Φ.obj z') (g : z.base ⟶ z'.base),
            n.base ≫ eqToHom (Functor.congr_obj hΦ z') =
              eqToHom (Functor.congr_obj hΦ z) ≫ (trivialTorsorFunctor G).map g →
                ∃! h : z ⟶ z', h.base = g ∧ Φ.map h = n) ∧
          ∀ (y : StackActionQuotientTotal G A) (U : Over S)
            (ζ : y.base ≅ (trivialTorsorFunctor G).obj U),
            ∃ (z : F.CoGrothendieck) (hz : z.base = U) (k : y ≅ Φ.obj z),
              k.hom.base ≫ eqToHom (Functor.congr_obj hΦ z) ≫
                (trivialTorsorFunctor G).map (eqToHom hz) = ζ.hom := by
  obtain ⟨L', i', hi', hL', full', ess'⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A' hF')
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _)
  refine ⟨L'.functor, L'.functor_forget, full', ess', fun {F} A hF α => ?_⟩
  obtain ⟨L, i, hi, hL, full, ess⟩ :=
    StrictEvaluation.exists_strictLiftData_cartesian (unitFunctor_sectionEvaluation A hF)
      (fun _ => coherentEquivariantMapFibreGroupoid G A hF _)
  obtain ⟨e, he⟩ := actionSectionFunctor_naturality A A' hF hF' α
  let f' : F ⟶ F' := A.restrict ▸ A'.restrict ▸
    (yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft α
  let m := Pseudofunctor.CoGrothendieck.map f'
  have hN : ∃ N : L.functor ⋙ stackActionQuotientTotalMap G α ≅ m ⋙ L'.functor,
      ∀ z, ∃ h, (N.hom.app z).base = eqToHom h := by
    let φ : coherentEquivariantMapsFunctor G A ⟶ coherentEquivariantMapsFunctor G A' :=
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
    let V := (trivialTorsorPointedFamily G).evaluation A hF
    let V' := (trivialTorsorPointedFamily G).evaluation A' hF'
    obtain ⟨ξ, hξ⟩ := exists_lift_compatible V V'
      κ (Pseudofunctor.Grothendieck.map α)
      (Pseudofunctor.Grothendieck.map_comp_forget α)
      (fun d x => (trivialTorsorPointedFamily G).evaluation_obj_postcomp hF hF' α d x)
      (fun d _ _ ξ => (trivialTorsorPointedFamily G).evaluation_map_postcomp hF hF' α d ξ _ _)
      (fun g x h₂ => (trivialTorsorPointedFamily G).evaluation_θ_postcomp hF hF' α g x _ h₂)
      (fun d _ _ ξ => vertical_of_isHomLift _ _
        ((trivialTorsorPointedFamily G).evaluation_ev_lift A' hF' d ξ))
      m (Pseudofunctor.CoGrothendieck.forget F') (actionSectionFunctor A hF)
      (actionSectionFunctor A' hF') e (fun z => vertical_of_isHomLift _ _ (he z)) L L' i
      (fun z => vertical_of_isHomLift _ _ (hi z)) i'
      (fun z => vertical_inv _ _ (vertical_of_isHomLift _ _ (hi' z))) hL hL'
    exact StrictLiftData.exists_mapIso (β := Pseudofunctor.CoGrothendieck.forget F' ⋙ trivialTorsorFunctor G) κ m L L'
      (fun _ => coherentEquivariantMapFibreGroupoid G A' hF' _) ξ (fun f e₀ => hξ f e₀)
  obtain ⟨N, hNbase⟩ := hN
  exact ⟨L.functor, L.functor_forget, N, hNbase, full, ess⟩

end HodgeAtoms.Stack
