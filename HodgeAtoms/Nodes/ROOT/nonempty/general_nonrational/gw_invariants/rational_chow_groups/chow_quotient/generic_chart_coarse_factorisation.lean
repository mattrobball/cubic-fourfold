module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The coarse point of a generic field-valued point of `Y` factors through
the dense open `A` of the selected coarse space: there is a scheme map
`φ : Spec F ⟶ A` sending the closed point to the generic point of `A`, and
`r` followed by the coarse map is modification-equivalent to `φ` followed
by the open immersion `j`. -/
@[blueprint "generic_chart_coarse_factorisation"]
theorem genericChart_coarse_factorisation {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (Y : IntegralClosedSubstack X) (A : Scheme.{u})
    (j : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen X Y).1.left.obj)
    (hj : (@IsOpenImmersion).presheaf j) (hdj : DenseRange (Points.map j))
    (hA : IsIntegral A)
    (F : Type u) [Field F]
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Y.W.toStack)
    (hgen : closure {StackPoints.ofScheme r (IsLocalRing.closedPoint F)} = Set.univ) :
    ∃ φ : Spec (CommRingCat.of F) ⟶ A,
      φ (IsLocalRing.closedPoint F) = genericPoint A ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (r.vcomp (selectedCoarseDenseAffineOpen X Y).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ j))) := by
  classical
  have : IsIntegral A := hA
  let c := selectedCoarseDenseAffineOpen X Y
  let x0 : Y.W.toStack.toSchPseudofunctor.obj
      (.mk (op (Spec (CommRingCat.of F)))) :=
    (r.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F)))
        from ⟨⟨𝟙 _⟩⟩)
  let a : yoneda.obj (Spec (CommRingCat.of F)) ⟶ c.1.left.obj :=
    yonedaEquiv.symm (pt c.1.left.obj
      ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj x0))
  have ha : ∀ t : Spec (CommRingCat.of F),
      IsGenericPoint (Points.map a (schemePoint _ t)) Set.univ := by
    intro t
    have ht_eq : t = IsLocalRing.closedPoint F := Subsingleton.elim _ _
    subst ht_eq
    have ht_gen : IsGenericPoint (StackPoints.ofObj x0 (IsLocalRing.closedPoint F))
        Set.univ :=
      hgen
    exact coarseSpace_point_generic_of_obj (Y.W.toStackOver X) c.2.2.2.2.1
      c.2.2.2.2.2.1 c.2.2.2.2.2.2.1 c.1.left c.2.1.left c.2.2.2.2.2.2.2.1 x0 _ ht_gen
  obtain ⟨φ, hfac, hφpt⟩ := presheafOpenImmersion_lift_generic j hj a ha
  refine ⟨φ, hφpt _, ?_⟩
  rw [hfac]
  let η := r.vcomp c.2.1.left
  let y0 := (((Pseudofunctor.ofPresheaf.{u + 1} c.1.left.obj).yonedaEvaluation
    (Spec (CommRingCat.of F))).obj η)
  have hpt_y0 : pt c.1.left.obj y0 =
      pt c.1.left.obj ((c.2.1.left.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj x0) :=
    rfl
  have ha_id : a.app (op (Spec (CommRingCat.of F))) (𝟙 _) = pt c.1.left.obj y0 := by
    rw [hpt_y0, ← yonedaEquiv_apply]
    exact Equiv.apply_symm_apply yonedaEquiv _
  have hEqPull : Pseudofunctor.yonedaPullbackObj (Pseudofunctor.ofPresheaf.{u + 1} c.1.left.obj)
        (Spec (CommRingCat.of F)) y0 = HodgeAtoms.Stack.ofPresheafHom a := by
    apply strongTrans_eq_of_pt
    intro T x
    let t := Pseudofunctor.ofPresheaf.objEquiv (op T) x
    have hL : pt c.1.left.obj
        (((Pseudofunctor.yonedaPullbackObj (Pseudofunctor.ofPresheaf.{u + 1} c.1.left.obj)
          (Spec (CommRingCat.of F)) y0).app (.mk (op T))).toFunctor.obj x)
        = c.1.left.obj.map t.op (pt c.1.left.obj y0) := by
      rw [Pseudofunctor.yonedaPullbackObj_app, Pseudofunctor.yonedaPullbackApp_toFunctor_obj]
      exact pt_map c.1.left.obj t y0
    have hR : pt c.1.left.obj
        (((HodgeAtoms.Stack.ofPresheafHom a).app (.mk (op T))).toFunctor.obj x)
        = c.1.left.obj.map t.op (pt c.1.left.obj y0) := by
      have h1 : pt c.1.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom a).app (.mk (op T))).toFunctor.obj x)
          = a.app (op T) t :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj a x
      have h2 : a.app (op T) t
          = c.1.left.obj.map t.op (a.app (op (Spec (CommRingCat.of F))) (𝟙 _)) := by
        have hnat := a.naturality_apply t.op (𝟙 (Spec (CommRingCat.of F)))
        simpa using hnat
      rw [h1, h2, ha_id]
    rw [hL, hR]
  have hmod : Pseudofunctor.StrongTrans.Modification η
      (Pseudofunctor.yonedaPullbackObj (Pseudofunctor.ofPresheaf.{u + 1} c.1.left.obj)
        (Spec (CommRingCat.of F)) y0) :=
    (Pseudofunctor.yonedaUnitIsoApp (Pseudofunctor.ofPresheaf.{u + 1} c.1.left.obj)
      (Spec (CommRingCat.of F)) η).hom.as
  rw [hEqPull] at hmod
  exact ⟨hmod⟩

end HodgeAtoms.Stack
