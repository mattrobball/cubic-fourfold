module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change_rep.compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import TauCeti.AlgebraicGeometry.Stack.OfSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
import Mathlib.CategoryTheory.Triangulated.Adjunction

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans




namespace HodgeAtoms.Stack

universe u

/-- The fibre over the base-changed point is represented by the pullback of
the representing scheme along the change of base. -/
@[blueprint "finite_point_fiber_degree_base_change_rep"]
theorem finitePointFiberDegree_baseChange_rep
    {F K : Type u} [Field F] [Field K]
    {S X : StackInGroupoids.{u}} (p : StackInGroupoids.Hom S X)
    (φ : Spec (CommRingCat.of K) ⟶ Spec (CommRingCat.of F))
    (r : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) X)
    (R : SpaceRep p r) (T : Scheme.{u}) (eT : yoneda.obj T ≅ R.space)
    (hg : IsFinite (yoneda.preimage (eT.hom ≫ R.toBase))) :
    ∃ (R' : SpaceRep p ((HodgeAtoms.schemeStackMap φ).vcomp r))
        (e' : yoneda.obj (CategoryTheory.Limits.pullback
          (yoneda.preimage (eT.hom ≫ R.toBase)) φ) ≅ R'.space),
      IsFinite (yoneda.preimage (e'.hom ≫ R'.toBase)) ∧
        yoneda.preimage (e'.hom ≫ R'.toBase) =
          CategoryTheory.Limits.pullback.snd
            (yoneda.preimage (eT.hom ≫ R.toBase)) φ := by
  classical
  let g : Scheme.Hom T (Spec (CommRingCat.of F)) :=
    yoneda.preimage (eT.hom ≫ R.toBase)
  let T' : Scheme.{u} := CategoryTheory.Limits.pullback g φ
  let fst' : T' ⟶ T := CategoryTheory.Limits.pullback.fst g φ
  let snd' : T' ⟶ Spec (CommRingCat.of K) := CategoryTheory.Limits.pullback.snd g φ
  have hpull : IsPullback fst' snd' g φ := by
    exact IsPullback.of_hasPullback g φ
  obtain ⟨e, ep, eq, -⟩ :=
    HodgeAtoms.Stack.schemeStackCartesianComparison g φ snd' fst' hpull
  let L := e.hom
  have hL :
      (∀ b : Scheme.{u}ᵒᵖ, ((L.app ⟨b⟩).toFunctor).IsEquivalence) ∧
        (∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
          ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)).app ⟨b⟩).toFunctor.obj
              ((L.app ⟨b⟩).toFunctor.obj x) =
            ((HodgeAtoms.schemeStackMap fst').app ⟨b⟩).toFunctor.obj x) ∧
        (∀ (b : Scheme.{u}ᵒᵖ) (x : (schemeStack T').toSchPseudofunctor.obj ⟨b⟩),
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
            (HodgeAtoms.schemeStackMap g) (HodgeAtoms.schemeStackMap φ)).app ⟨b⟩).toFunctor.obj
              ((L.app ⟨b⟩).toFunctor.obj x) =
        ((HodgeAtoms.schemeStackMap snd').app ⟨b⟩).toFunctor.obj x) := by
    refine ⟨?_, ?_, ?_⟩
    · intro b
      have η := Iso.mk (e.unit.hom.as.app ⟨b⟩) (e.unit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.unit.inv_hom_id)
      have ε := Iso.mk (e.counit.hom.as.app ⟨b⟩) (e.counit.inv.as.app ⟨b⟩)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.hom_inv_id)
        (congrArg (fun z => z.as.app ⟨b⟩) e.counit.inv_hom_id)
      apply Functor.IsEquivalence.mk' (e.inv.app ⟨b⟩).toFunctor
      · simpa using CategoryTheory.Cat.Hom.toNatIso η
      · simpa using CategoryTheory.Cat.Hom.toNatIso ε
    · intro b x
      apply pt_injective (P := yoneda.obj T)
      exact hom_eq (yoneda.obj T)
        ((ep.hom.as.app ⟨b⟩).toNatTrans.app x)
    · intro b x
      apply pt_injective (P := yoneda.obj (Spec (CommRingCat.of K)))
      exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
        ((eq.hom.as.app ⟨b⟩).toNatTrans.app x)
  have hg' : yoneda.map g = eT.hom ≫ R.toBase := by
    exact yoneda.map_preimage _
  let E := Classical.choose
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare p φ r R T eT g hg')
  have hE := Classical.choose_spec
    (HodgeAtoms.Stack.finitePointFiberDegreeBaseChangeRepCompare p φ r R T eT g hg')
  let R' : SpaceRep p ((HodgeAtoms.schemeStackMap φ).vcomp r) :=
    { space := yoneda.obj T'
      isAlgebraicSpace := TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.yoneda_obj T'
      equiv := fun b => (L.app ⟨b⟩).toFunctor ⋙ (E.app ⟨b⟩).toFunctor
      isEquivalence := by
        intro b
        let _ : ((L.app ⟨b⟩).toFunctor).IsEquivalence := hL.1 b
        let _ : ((E.app ⟨b⟩).toFunctor).IsEquivalence := hE.1 b
        let eL := Functor.asEquivalence ((L.app ⟨b⟩).toFunctor)
        let eE := Functor.asEquivalence ((E.app ⟨b⟩).toFunctor)
        change (eL.trans eE).functor.IsEquivalence
        infer_instance
      naturality := fun {b b'} u =>
        Cat.Hom.toNatIso ((L.vcomp E).naturality u.toLoc) }
  have hbase : yoneda.preimage ((Iso.refl _).hom ≫ R'.toBase) =
      CategoryTheory.Limits.pullback.snd g φ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    ext b x
    change R'.toBase.app b x = (yoneda.map snd').app b x
    rw [SpaceRep.toBase_app]
    let x₀ : (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T')).obj ⟨b⟩ :=
      ⟨⟨x⟩⟩
    have hEproj := hE.2 b ((L.app ⟨b⟩).toFunctor.obj x₀)
    have hLproj := hL.2.2 b x₀
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K))) b
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p
        ((HodgeAtoms.schemeStackMap φ).vcomp r)).app ⟨b⟩).toFunctor.obj
          ((E.app ⟨b⟩).toFunctor.obj ((L.app ⟨b⟩).toFunctor.obj x₀))) =
      (yoneda.map snd').app b x
    rw [hEproj, hLproj]
    change Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of K))) b
        (((Pseudofunctor.ofPresheafMap (P := yoneda.obj T')
          (Q := yoneda.obj (Spec (CommRingCat.of K))) (yoneda.map snd')).app ⟨b⟩).toFunctor.obj x₀) =
      (yoneda.map snd').app b x
    rw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    rfl
  refine ⟨R', Iso.refl _, ?_, hbase⟩
  rw [hbase]
  have hfinite : IsFinite g := hg
  letI : IsFinite g := hfinite
  infer_instance

end HodgeAtoms.Stack
