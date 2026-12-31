module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree.api.finitePointFiberDegree_eq_choice
import HodgeAtoms.Nodes.Stack.transport
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.factor_proper_separated.cancel_ff.spaceRep_cancel_of_fullyFaithful

public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.orders_back
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_chart_cycle_pushforward
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks.of_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.smooth_artin_base_cone_grading_public.ChartwiseTranslationQuotient.of_subcone_charts.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».chow.stack_coarse_generic_point_eq_of_iso

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Postcomposing both legs of a field fibre with a fibrewise fully
faithful map does not change the finite fibre degree. -/
theorem finitePointFiberDegree_cancel {F : Type u} [Field F] {S X Y : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom S X)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of F))) X)
    (g : StackInGroupoids.Hom X Y)
    (hg : ∀ b : Scheme.{u}ᵒᵖ, (g.app ⟨b⟩).toFunctor.FullyFaithful) :
    finitePointFiberDegree (p.vcomp g) (t.vcomp g) = finitePointFiberDegree p t := by
  classical
  by_cases h : ∃ (R : SpaceRep p t) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space),
      IsFinite (yoneda.preimage (e.hom ≫ R.toBase))
  · obtain ⟨R, T, e, he⟩ := h
    let R' : SpaceRep (p.vcomp g) (t.vcomp g) :=
      spaceRep_transport (Iso.refl _) (Iso.refl _) hg R
    rw [finitePointFiberDegree_eq_of_finiteSpaceRep p t R T e he,
      finitePointFiberDegree_eq_of_finiteSpaceRep _ _ R' T e he]
    rfl
  · have h' : ¬ ∃ (R : SpaceRep (p.vcomp g) (t.vcomp g)) (T : Scheme.{u})
        (e : yoneda.obj T ≅ R.space), IsFinite (yoneda.preimage (e.hom ≫ R.toBase)) := by
      rintro ⟨R, T, e, he⟩
      let P : BaseHomProperty.{u} := fun {A _} q =>
        ∃ α : yoneda.obj T ≅ A, HEq (α.hom ≫ q) (e.hom ≫ R.toBase)
      obtain ⟨R', α, hα⟩ := spaceRep_cancel_of_fullyFaithful (P := P) p g
        (fun V => ⟨(hg (op V)).full, (hg (op V)).faithful⟩) _ t R ⟨e, HEq.rfl⟩
      exact h ⟨R', T, α, by rw [eq_of_heq hα]; exact he⟩
    rw [finitePointFiberDegree_eq_choice, finitePointFiberDegree_eq_choice p t]
    simp [h, h']


open Order

/-- A field point lifting through a closed immersion computes the pushed
coefficient with the original fibre degrees on the source. -/
theorem regularSpecialization_pushCoefficient {K F : Type u} [Field K] [Field F]
    {X Y : StackOver (Spec (.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsClosedImmersion p.left)
    (hpr : IsProperMorphismDMStacks hX hY p)
    (d : ℤ) (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of F))) X.X) :
    let η := StackPoints.ofScheme (t.vcomp p.left) (IsLocalRing.closedPoint F)
    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) η = m ∧ (m : ℤ) = d) →
    rationalCyclePointCoefficient η ((rationalCycleBasisComparison Y hY d).choose
      (cyclePushforward hX hY p hpr d z)) =
      ∑ D ∈ z.support, (finitePointFiberDegree (D.val.W.inclusionOver X).left t : ℚ) * z D := by
  intro η hη
  have hfin : IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q : Z ⟶ yoneda.obj T) =>
        ∃ (U : Scheme.{u}) (e : yoneda.obj U ≅ Z), IsFinite (yoneda.preimage (e.hom ≫ q)))
      p.left := by
    refine ⟨X.X.isGroupoid, Y.X.isGroupoid, fun T t => ?_⟩
    obtain ⟨R, hR⟩ := hp.2.2 T t
    have hsq := hR.rep.isPullback (𝟙 (yoneda.obj T))
    have : IsIso (hR.rep.fst (𝟙 (yoneda.obj T))) := hsq.isIso_fst_of_isIso
    have hci : AlgebraicGeometry.IsClosedImmersion (hR.rep.snd (𝟙 (yoneda.obj T))) :=
      hR.property _ _ _ hsq
    refine ⟨R, _, asIso (hR.rep.fst (𝟙 (yoneda.obj T))), ?_⟩
    have h : (asIso (hR.rep.fst (𝟙 (yoneda.obj T)))).hom ≫ R.toBase =
        yoneda.map (hR.rep.snd (𝟙 (yoneda.obj T))) :=
      hsq.w.trans (Category.comp_id _)
    rw [h, yoneda.preimage_map]
    infer_instance

  refine (cyclePushforward_coefficient_finite hX hY p hpr d _
    (rationalCycleBasisComparison Y hY d).choose_spec hfin z F (t.vcomp p.left) hη).trans ?_
  refine Finset.sum_congr rfl fun D _ => ?_
  have ff : ∀ b : Scheme.{u}ᵒᵖ, (p.left.app ⟨b⟩).toFunctor.FullyFaithful := by
    intro b
    obtain ⟨h₁, h₂⟩ := isClosedImmersion_fibrewise_fullyFaithful p.left hp b.unop
    exact Functor.FullyFaithful.ofFullyFaithful _
  exact congrArg (fun m : ℕ => (m : ℚ) * z D)
    (finitePointFiberDegree_cancel (X := X.X) (Y := Y.X)
      (D.val.W.inclusionOver X).left t p.left ff)

/-- The coefficient of an embedded cycle at the image of a field point
equals its coefficient at that field point. -/
theorem regularSpecialization_embeddedCoefficient {K F : Type u} [Field K] [Field F]
    {X Y : StackOver (Spec (.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (p : StackOver.Hom X Y) (hp : IsClosedImmersion p.left)
    (hpr : IsProperMorphismDMStacks hX hY p)
    (d : ℤ) (z : rationalCycleGroupDMStack X hX.1 hX.2.1 hX.2.2 d)
    (t : StackInGroupoids.Hom (schemeStack (Spec (.of F))) X.X) :

    let ξ := StackPoints.ofScheme t (IsLocalRing.closedPoint F)
    let η := StackPoints.ofScheme (t.vcomp p.left) (IsLocalRing.closedPoint F)
    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints X.X)) ξ = m ∧ (m : ℤ) = d) →
    (∃ m : ℕ, @height _ (specializationPreorder (StackPoints Y.X)) η = m ∧ (m : ℤ) = d) →
    rationalCyclePointCoefficient η ((rationalCycleBasisComparison Y hY d).choose
      (cyclePushforward hX hY p hpr d z)) =
    rationalCyclePointCoefficient ξ ((rationalCycleBasisComparison X hX d).choose z) := by
  intro ξ η hξ hη
  refine (regularSpecialization_pushCoefficient hX hY p hp hpr d z t hη).trans ?_
  let e : StackOver.Hom X X := 𝟙 X.toOver
  have he : IsClosedImmersion e.left := isClosedImmersion_id X.X
  have hpr' := isProperMorphismDMStacks_of_isClosedImmersion hX hX e he
  have hid : StackPoints.ofScheme (t.vcomp e.left) (IsLocalRing.closedPoint F) = ξ := by
    exact (StackPoints.ofScheme_eq_ofObj (X := X.X) (t.vcomp e.left) _).trans
      (StackPoints.ofScheme_eq_ofObj t _).symm
  have eq := regularSpecialization_pushCoefficient hX hX e he hpr' d z t (by rw [hid]; exact hξ)
  have hcoeff := congrArg (fun l : _ →ₗ[ℚ] _ => rationalCyclePointCoefficient ξ
    ((rationalCycleBasisComparison X hX d).choose (l z)))
    ((properCyclePushforwardFunctoriality X hX d).1 hpr')
  exact eq.symm.trans ((congrArg (fun x => rationalCyclePointCoefficient x
    ((rationalCycleBasisComparison X hX d).choose (cyclePushforward hX hX e hpr' d z))) hid).trans hcoeff)

end HodgeAtoms.Stack
