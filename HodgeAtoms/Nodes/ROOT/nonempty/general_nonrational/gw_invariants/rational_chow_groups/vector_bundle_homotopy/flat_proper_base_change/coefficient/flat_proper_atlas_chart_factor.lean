module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Pull back an étale chart `aU : U ⟶ W` along a dense open immersion
`jA : A ⟶ M_W` into the selected coarse space: the represented pullback is
an open neighbourhood `U'` of any point `u` over the generic point of `W`,
with a scheme map `φ : U' ⟶ A` sending the point above `u` to the generic
point of `A` and inducing the coarse map, and the coarse presheaf map of
`aU` is recorded at every scheme point. Step of
`flat_proper_atlas_fibre_generators_algebraic`. -/
@[blueprint "flat_proper_atlas_chart_factor"]
theorem flatProperAtlasChartFactor {K : Type u} [Field K]
    {S : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S)
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (U A : Scheme.{u})
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hdjA : DenseRange (Points.map jA))
    (hA : IsIntegral A)
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (u : U) (hu : closure {StackPoints.ofScheme aU u} = Set.univ) :
    ∃ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ A)
      (β : yoneda.obj U ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj),
      j u' = u ∧ φ u' = genericPoint A ∧ IsOpenImmersion j ∧
      yoneda.map φ ≫ jA = yoneda.map j ≫ β ∧
      (∀ {T : Scheme.{u}} (f : T ⟶ U),
        β.app (op T) f = pt (selectedCoarseDenseAffineOpen S W).1.left.obj
          (((selectedCoarseDenseAffineOpen S W).2.1.left.app (.mk (op T))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
              ((aU.app (.mk (op U))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))))) ∧
      Nonempty (Pseudofunctor.StrongTrans.Modification
        (((schemeStackMap j).vcomp aU).vcomp (selectedCoarseDenseAffineOpen S W).2.1.left)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ jA))) ∧
      CategoryTheory.IsPullback (yoneda.map φ) (yoneda.map j) jA β := by
  classical
  let c := selectedCoarseDenseAffineOpen S W
  let πW := c.2.1.left
  let w := (aU.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨β, hβ⟩ := Pseudofunctor.exists_eq_ofPresheafMap (aU.vcomp πW)
  -- The coarse presheaf map at a scheme point is the coarse point of the
  -- pulled-back chart object.
  have hkey : ∀ {T : Scheme.{u}} (f : T ⟶ U),
      β.app (op T) f = pt c.1.left.obj
        ((πW.app (.mk (op T))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) := by
    intro T f
    have hz : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) f.op.toLoc _).trans (Category.comp_id f)
    have hiso : ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≅
        ((aU.app (.mk (op T))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩)) :=
      ((Cat.Hom.toNatIso (aU.naturality f.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
        (aU.app (.mk (op T))).toFunctor.mapIso (eqToIso hz)
    have hpt1 : pt c.1.left.obj
        ((πW.app (.mk (op T))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) =
        pt c.1.left.obj
          ((πW.app (.mk (op T))).toFunctor.obj
            ((aU.app (.mk (op T))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩))) :=
      hom_eq c.1.left.obj ((πW.app (.mk (op T))).toFunctor.mapIso hiso).hom
    have hpt2 : pt c.1.left.obj
        ((πW.app (.mk (op T))).toFunctor.obj
          ((aU.app (.mk (op T))).toFunctor.obj
            (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩))) =
        β.app (op T) f := by
      have hm : Pseudofunctor.StrongTrans.Modification (aU.vcomp πW)
          (Pseudofunctor.ofPresheafMap β) :=
        hβ.symm ▸ Pseudofunctor.StrongTrans.Modification.id _
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := c.1.left.obj)
        ((hm.app (.mk (op T))).toNatTrans.app
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨f⟩⟩))
      refine h.trans ?_
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj β _
    exact (hpt1.trans hpt2).symm
  -- The coarse presheaf map is the one classified by the coarse point of `w`.
  have hβeq : β = yonedaEquiv.symm (pt c.1.left.obj ((πW.app (.mk (op U))).toFunctor.obj w)) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_apply, hkey (𝟙 U)]
    exact hom_eq c.1.left.obj ((πW.app (.mk (op U))).toFunctor.mapIso
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op U)))).app w)).hom
  -- The point `u` maps into the range of `A` in the coarse space, generically.
  have htgen : IsGenericPoint (StackPoints.ofObj w u) Set.univ := hu
  have hgenU : IsGenericPoint
      (Points.map (yonedaEquiv.symm (pt c.1.left.obj ((πW.app (.mk (op U))).toFunctor.obj w)))
        (schemePoint U u)) Set.univ :=
    coarseSpace_point_generic_of_obj (W.W.toStackOver S) hW.1 hW.2.1 hW.2.2
      c.1.left πW c.2.2.2.2.2.2.2.1 w u htgen
  have ha0 : ∀ s : Spec (U.residueField u), IsGenericPoint
      (Points.map (yoneda.map (U.fromSpecResidueField u) ≫ β) (schemePoint _ s)) Set.univ := by
    intro s
    have hs : s = IsLocalRing.closedPoint (U.residueField u) := Subsingleton.elim _ _
    subst hs
    have e1 : Points.map (yoneda.map (U.fromSpecResidueField u) ≫ β)
        (schemePoint (Spec (U.residueField u)) (IsLocalRing.closedPoint (U.residueField u))) =
        Points.map β (schemePoint U u) := by
      rw [pointsMap_comp]
      have e1b : Points.map (yoneda.map (U.fromSpecResidueField u))
          (schemePoint (Spec (U.residueField u))
            (IsLocalRing.closedPoint (U.residueField u))) = schemePoint U u :=
        (schemePoint_map _ _).trans
          (congrArg (schemePoint U) (Scheme.fromSpecResidueField_apply u _))
      exact congrArg (Points.map β) e1b
    rw [e1, hβeq]
    exact hgenU
  haveI : IsIntegral A := hA
  obtain ⟨ψA, hψAfac, hψApt⟩ := presheafOpenImmersion_lift_generic jA hjA
    (yoneda.map (U.fromSpecResidueField u) ≫ β) ha0
  let U' : Scheme.{u} := hjA.rep.pullback β
  let φ : U' ⟶ A := hjA.rep.fst' β
  let j : U' ⟶ U := hjA.rep.snd β
  have hr : IsOpenImmersion j := hjA.property_snd β
  have hrep : yoneda.map φ ≫ jA = yoneda.map j ≫ β := by
    simpa only [φ, hjA.rep.map_fst' β] using hjA.rep.w β
  let lam : Spec (U.residueField u) ⟶ U' :=
    hjA.rep.lift' ψA (U.fromSpecResidueField u) hψAfac
  let u' : U' := lam (IsLocalRing.closedPoint (U.residueField u))
  have hlam_fst : lam ≫ φ = ψA :=
    hjA.rep.lift'_fst ψA (U.fromSpecResidueField u) hψAfac
  have hlam_snd : lam ≫ j = U.fromSpecResidueField u :=
    hjA.rep.lift'_snd ψA (U.fromSpecResidueField u) hψAfac
  have hju : j u' = u := by
    have h2 := congrArg (fun (k : Spec (U.residueField u) ⟶ U) =>
      k (IsLocalRing.closedPoint (U.residueField u))) hlam_snd
    change j (lam (IsLocalRing.closedPoint (U.residueField u))) =
      (U.fromSpecResidueField u) (IsLocalRing.closedPoint (U.residueField u)) at h2
    exact h2.trans (Scheme.fromSpecResidueField_apply u _)
  have hφu' : φ u' = genericPoint A := by
    have h2 := congrArg (fun (k : Spec (U.residueField u) ⟶ A) =>
      k (IsLocalRing.closedPoint (U.residueField u))) hlam_fst
    change φ (lam (IsLocalRing.closedPoint (U.residueField u))) =
      ψA (IsLocalRing.closedPoint (U.residueField u)) at h2
    exact h2.trans (hψApt _)
  have hm : Pseudofunctor.StrongTrans.Modification (aU.vcomp πW)
      (Pseudofunctor.ofPresheafMap β) :=
    hβ.symm ▸ Pseudofunctor.StrongTrans.Modification.id _
  have hmod : Pseudofunctor.StrongTrans.Modification (((schemeStackMap j).vcomp aU).vcomp πW)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φ ≫ jA)) := by
    have step3 : Pseudofunctor.StrongTrans.Modification
        ((schemeStackMap j).vcomp (Pseudofunctor.ofPresheafMap β))
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map j ≫ β)) := by
      rw [HodgeAtoms.schemeStackMap_def]
      exact (Pseudofunctor.ofPresheafMapComp (yoneda.map j) β).inv.as
    rw [← hrep] at step3
    exact (Pseudofunctor.StrongTrans.associator (schemeStackMap j) aU πW).hom.as.vcomp
      ((Pseudofunctor.StrongTrans.whiskerLeft (schemeStackMap j) ⟨hm⟩).as.vcomp step3)
  exact ⟨U', j, u', φ, β, hju, hφu', hr, hrep, hkey, ⟨hmod⟩, hjA.rep.isPullback' β⟩

end HodgeAtoms.Stack
