module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.points_map_injective_open_immersion_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.scheme_point_injective
import StacksFrontier.AlgebraicGeometry.NodalContraction.DvrStalk

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Pull back the atlas along the coarse open immersion `V → M`. The coarse
image of the atlas object at `u` factors through the generic point of `V`, so
the represented pullback is an open neighbourhood of `u` in `U`, with a scheme
map to `V` sending the point above `u` to the generic point and inducing the
coarse map. This is step 1 of `exists_etaleCoarseChartMap_of_generic`: no
étaleness and no residue-field formula are claimed. -/
@[blueprint "stack_coarse_generic_chart_factor_of_generic"]
theorem coarseGenericChartFactor_of_generic
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X)
    (U : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (hEtale : IsRepresentableWith (HoldsViaSome @Etale) t)
    (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (hclosure : closure {ξ} = Set.range (StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left)))
    (u : U)
    (hu : StackPoints.ofScheme
      (t.vcomp (ClosedSubstack.inclusionOver X W.W).left) u = ξ) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let K := V.functionField
    let i := (ClosedSubstack.inclusionOver X W.W).left
    let w := (t.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
    ∀ (x : W.W.toStack.toSchPseudofunctor.obj
        (.mk (op (Spec (U.residueField u)))))
      (_ : Nonempty (x ≅
        (W.W.toStack.toSchPseudofunctor.map (U.fromSpecResidueField u).op.toLoc).toFunctor.obj w))
      (hx : ∀ s : Spec (U.residueField u),
        StackPoints.ofObj ((i.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) s = ξ)
      (g : Spec (U.residueField u) ⟶ Spec K),
      c.2.2.2.1.app (op (Spec (U.residueField u)))
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.obj x) →
      ∃ (U' : Scheme.{u}) (j : U' ⟶ U) (u' : U') (φ : U' ⟶ V),
        ∃ (hju : j u' = u) (hφu' : φ u' = genericPoint V),
          IsOpenImmersion j ∧
          c.2.2.2.1.app (op U') φ = pt c.1.left.obj
            ((c.2.1.left.app (.mk (op U'))).toFunctor.obj
              ((W.W.toStack.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj w)) := by
  classical
  dsimp only
  intro x hxiso hx g hg
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let K := V.functionField
  let i := (ClosedSubstack.inclusionOver X W.W).left
  let w := (t.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  obtain ⟨eiso⟩ := hxiso
  have he : (@IsOpenImmersion).presheaf c.2.2.2.1 :=
    c.2.2.2.2.2.2.2.2.2.1
  obtain ⟨β, hβ⟩ := Pseudofunctor.exists_eq_ofPresheafMap (t.vcomp c.2.1.left)
  have hrep : yoneda.map (he.rep.fst' β) ≫ c.2.2.2.1 =
      yoneda.map (he.rep.snd β) ≫ β := by
    simpa only [he.rep.map_fst' β] using he.rep.w β
  have hr : IsOpenImmersion (he.rep.snd β) := he.property_snd β
  -- The coarse presheaf map at a scheme point is the coarse point of the
  -- pulled-back atlas object.
  have hkey : ∀ {S : Scheme.{u}} (f : S ⟶ U),
      β.app (op S) f = pt c.1.left.obj
        ((c.2.1.left.app (.mk (op S))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) := by
    intro S f
    have hz : ((schemeStack U).toSchPseudofunctor.map f.op.toLoc).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
        (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
      exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
        (P := yoneda.obj U) f.op.toLoc _).trans (Category.comp_id f)
    have hiso : ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w) ≅
        ((t.app (.mk (op S))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩)) :=
      ((Cat.Hom.toNatIso (t.naturality f.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
        (t.app (.mk (op S))).toFunctor.mapIso (eqToIso hz)
    have hpt1 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((W.W.toStack.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w)) =
        pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) :=
      hom_eq c.1.left.obj ((c.2.1.left.app (.mk (op S))).toFunctor.mapIso hiso).hom
    have hpt2 : pt c.1.left.obj
          ((c.2.1.left.app (.mk (op S))).toFunctor.obj
            ((t.app (.mk (op S))).toFunctor.obj
              (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))) =
        β.app (op S) f := by
      have hm : Pseudofunctor.StrongTrans.Modification (t.vcomp c.2.1.left)
          (Pseudofunctor.ofPresheafMap β) :=
        hβ.symm ▸ Pseudofunctor.StrongTrans.Modification.id _
      have h := Pseudofunctor.ofPresheaf.eq_of_hom (P := c.1.left.obj)
        ((hm.app (.mk (op S))).toNatTrans.app
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨f⟩⟩))
      refine h.trans ?_
      exact Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj β _
    exact (hpt1.trans hpt2).symm
  have hchart : c.2.2.2.1.app (op (he.rep.pullback β)) (he.rep.fst' β) =
      pt c.1.left.obj
        ((c.2.1.left.app (.mk (op (he.rep.pullback β)))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map (he.rep.snd β).op.toLoc).toFunctor.obj w)) := by
    have h1 : c.2.2.2.1.app (op (he.rep.pullback β)) (he.rep.fst' β) =
        β.app (op (he.rep.pullback β)) (he.rep.snd β) := by
      simpa only [yonedaEquiv_comp, yonedaEquiv_yoneda_map] using congrArg yonedaEquiv hrep
    rw [h1]
    exact hkey (he.rep.snd β)
  -- The point `u` maps into the range of `V` in `M`.
  have hE : β.app (op (Spec (U.residueField u))) (U.fromSpecResidueField u) =
      c.2.2.2.1.app (op (Spec (U.residueField u)))
        (g ≫ V.fromSpecStalk (genericPoint V)) := by
    rw [hkey (U.fromSpecResidueField u), hg]
    exact (hom_eq c.1.left.obj
      ((c.2.1.left.app (.mk (op (Spec (U.residueField u))))).toFunctor.mapIso eiso).hom).symm
  have hschemePoint_map {X Y : Scheme.{u}} (v : X ⟶ Y) (z : X) :
      Points.map (yoneda.map v) (schemePoint X z) = schemePoint Y (v z) := by
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (X.residueField z),
      ⟨X.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have hs0 : (g ≫ V.fromSpecStalk (genericPoint V))
      (IsLocalRing.closedPoint (U.residueField u)) = genericPoint V := by
    have hsub : Subsingleton (Spec K) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum K))
    have hg1 : g (IsLocalRing.closedPoint (U.residueField u)) =
        IsLocalRing.closedPoint K := Subsingleton.elim _ _
    show V.fromSpecStalk (genericPoint V)
        (g (IsLocalRing.closedPoint (U.residueField u))) = genericPoint V
    rw [hg1]
    exact Scheme.fromSpecStalk_closedPoint
  have hpts : Points.map β (schemePoint U u) =
      Points.map c.2.2.2.1 (schemePoint V (genericPoint V)) := by
    have step1 : Points.map c.2.2.2.1 (schemePoint V (genericPoint V)) =
        Points.map (yoneda.map (g ≫ V.fromSpecStalk (genericPoint V)) ≫ c.2.2.2.1)
          (schemePoint (Spec (U.residueField u))
            (IsLocalRing.closedPoint (U.residueField u))) := by
      conv_lhs => rw [← hs0]
      rw [← hschemePoint_map (g ≫ V.fromSpecStalk (genericPoint V))
        (IsLocalRing.closedPoint (U.residueField u)), ← pointsMap_comp]
    rw [step1, schemePoint_eq U u,
      schemePoint_eq (Spec (U.residueField u))
        (IsLocalRing.closedPoint (U.residueField u)), Points.map_mk, Points.map_mk]
    simp only [NatTrans.comp_app, types_comp_apply, yoneda_map_app, Category.id_comp]
    apply (points_mk_eq_iff).2
    letI : Field ↥((Spec (U.residueField u)).residueField
        (IsLocalRing.closedPoint (U.residueField u))) :=
      IsLocalRing.ResidueField.field _
    refine ⟨Spec ((Spec (U.residueField u)).residueField
        (IsLocalRing.closedPoint (U.residueField u))),
      IsSpecOfField.ofSpec _ (Field.toIsField _),
      (Spec (U.residueField u)).fromSpecResidueField
        (IsLocalRing.closedPoint (U.residueField u)), 𝟙 _, ?_⟩
    dsimp only
    rw [hE]
    let hgδ : Spec (U.residueField u) ⟶ V :=
      g ≫ V.fromSpecStalk (genericPoint V)
    refine (c.2.2.2.1.naturality_apply _ hgδ).symm.trans ?_
    simp only [hgδ]
    have hstep : (yoneda.obj V).map
          ((Spec (U.residueField u)).fromSpecResidueField
            (IsLocalRing.closedPoint (U.residueField u))).op
          (g ≫ V.fromSpecStalk (genericPoint V)) =
        (Spec (U.residueField u)).fromSpecResidueField
          (IsLocalRing.closedPoint (U.residueField u)) ≫
          (g ≫ V.fromSpecStalk (genericPoint V)) := rfl
    refine (congrArg (fun h => (ConcreteCategory.hom (c.2.2.2.1.app
      (op (Spec ((Spec (U.residueField u)).residueField
        (IsLocalRing.closedPoint (U.residueField u))))))) h) hstep).trans ?_
    simp
  have huRange : u ∈ Set.range (he.rep.snd β) := by
    rw [← chartPreimage_eq_sndRange c.2.2.2.1 he.rep β]
    exact ⟨schemePoint V (genericPoint V), hpts.symm⟩
  obtain ⟨u', hu'⟩ := huRange
  have hφu' : he.rep.fst' β u' = genericPoint V := by
    apply schemePoint_injective V
    apply pointsMap_injective_of_presheaf_isOpenImmersion he
    calc Points.map c.2.2.2.1 (schemePoint V (he.rep.fst' β u'))
        = Points.map (yoneda.map (he.rep.fst' β) ≫ c.2.2.2.1)
            (schemePoint (he.rep.pullback β) u') := by
          rw [pointsMap_comp, hschemePoint_map]
      _ = Points.map (yoneda.map (he.rep.snd β) ≫ β)
            (schemePoint (he.rep.pullback β) u') := by rw [hrep]
      _ = Points.map β (schemePoint U (he.rep.snd β u')) := by
          rw [pointsMap_comp, hschemePoint_map]
      _ = Points.map β (schemePoint U u) := by rw [hu']
      _ = Points.map c.2.2.2.1 (schemePoint V (genericPoint V)) := hpts
  exact ⟨he.rep.pullback β, he.rep.snd β, u', he.rep.fst' β, hu', hφu', hr, hchart⟩

end HodgeAtoms.Stack
