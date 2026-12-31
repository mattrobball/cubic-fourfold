module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.ResidueField
public import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import HodgeAtoms.Nodes.«def».chow.presheaf_open_immersion_lift_generic
import HodgeAtoms.Nodes.«def».chow.coarse_space_point_generic_of_obj
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.AffineFactorization
import StacksFrontier.AlgebraicGeometry.Scheme.ResidueFieldMapFromSpec
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- The two evaluations of the function field of the target coarse chart at
a point of the fibre agree: through the source chart and the coarse chart
map `g`, and through the field point of the target. Both are residue-field
maps of scheme maps into the target chart open whose composites into the
coarse space are the coarse point of the same object of the target stack
over the residue field at the point, hence equal by monomorphicity of the
open immersion. Step of `flat_proper_atlas_fibre_generators_algebraic`. -/
@[blueprint "flat_proper_atlas_fibre_evaluations_agree"]
theorem flatProperAtlasFibreEvaluationsAgree {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hW : IsDeligneMumford (W.W.toStackOver S).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver S) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver S))
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (hgen : closure {StackPoints.ofScheme rV (IsLocalRing.closedPoint F)} = Set.univ)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource) (t : T)
    (A B : Scheme.{u}) [AlgebraicGeometry.IsIntegral A] [AlgebraicGeometry.IsIntegral B]
    (g : A ⟶ B) [IsDominant g]
    (f : (selectedCoarseDenseAffineOpen S W).1 ⟶ (selectedCoarseDenseAffineOpen X V).1)
    (jA : yoneda.obj A ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (jB : yoneda.obj B ⟶ (selectedCoarseDenseAffineOpen X V).1.left.obj)
    (hjA : (@IsOpenImmersion).presheaf jA) (hdjA : DenseRange (Points.map jA))
    (hjB : (@IsOpenImmersion).presheaf jB) (hdjB : DenseRange (Points.map jB))
    (hπf : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen S W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom f.left.hom))
      (q.left.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)))
    (hgcomm : yoneda.map g ≫ jB = jA ≫ f.left.hom)
    (U' : Scheme.{u}) (j : U' ⟶ U) [IsOpenImmersion j] (u' : U') (φ : U' ⟶ A)
    (hju : j u' = h t) (hφu' : φ u' = genericPoint A)
    (β : yoneda.obj U ⟶ (selectedCoarseDenseAffineOpen S W).1.left.obj)
    (hβφ : yoneda.map φ ≫ jA = yoneda.map j ≫ β)
    (hkeyβ : ∀ {T0 : Scheme.{u}} (f0 : T0 ⟶ U),
      β.app (op T0) f0 = pt (selectedCoarseDenseAffineOpen S W).1.left.obj
        (((selectedCoarseDenseAffineOpen S W).2.1.left.app (.mk (op T0))).toFunctor.obj
          ((W.W.toStack.toSchPseudofunctor.map f0.op.toLoc).toFunctor.obj
            ((aU.app (.mk (op U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))))
    (hpb : CategoryTheory.IsPullback (yoneda.map φ) (yoneda.map j) jA β)
    (φF : Spec (CommRingCat.of F) ⟶ B)
    (hφF : φF (IsLocalRing.closedPoint F) = genericPoint B)
    (hφFmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (rV.vcomp (selectedCoarseDenseAffineOpen X V).2.1.left)
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map φF ≫ jB))))
    (hgenT : closure {StackPoints.ofScheme aU (h t)} = Set.univ) :
    ∀ c : ↥B.functionField,
      (h.residueFieldMap t).hom
          ((((U.residueFieldCongr hju).hom.hom.comp
              (asIso (j.residueFieldMap u')).inv.hom).comp
            ((φ.residueFieldMap u').hom.comp ((A.residueFieldCongr hφu').inv.hom.comp
              (Stacks.AlgebraicGeometry.genericResidueEquiv A).toRingHom)))
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)) =
        ((yoneda.preimage (e.hom ≫ R.toBase)).residueFieldMap t).hom
          ((((Spec (CommRingCat.of F)).residueFieldCongr
                (show (yoneda.preimage (e.hom ≫ R.toBase)) t =
                  IsLocalRing.closedPoint F from Subsingleton.elim _ _)).inv.hom.comp
              ((φF.residueFieldMap (IsLocalRing.closedPoint F)).hom.comp
                ((B.residueFieldCongr hφF).inv.hom.comp
                  (Stacks.AlgebraicGeometry.genericResidueEquiv B).toRingHom))) c) := by
  classical
  let cW := selectedCoarseDenseAffineOpen S W
  let cV := selectedCoarseDenseAffineOpen X V
  let πW := cW.2.1.left
  let πV := cV.2.1.left
  let w := (aU.app (.mk (op U))).toFunctor.obj
    (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
  let second : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
  let mT : Spec (T.residueField t) ⟶ T := T.fromSpecResidueField t
  let mU : Spec (T.residueField t) ⟶ U := mT ≫ h
  let mF : Spec (T.residueField t) ⟶ Spec (CommRingCat.of F) := mT ≫ second
  have hβeq : β = yonedaEquiv.symm
      (pt cW.1.left.obj ((πW.app (.mk (op U))).toFunctor.obj w)) := by
    apply yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, yonedaEquiv_apply, hkeyβ (𝟙 U)]
    exact hom_eq cW.1.left.obj ((πW.app (.mk (op U))).toFunctor.mapIso
      ((Cat.Hom.toNatIso (W.W.toStack.toSchPseudofunctor.mapId (.mk (op U)))).app w)).hom
  have htgen : IsGenericPoint (StackPoints.ofObj w (h t)) Set.univ := hgenT
  have hgenMW : IsGenericPoint
      (Points.map (yonedaEquiv.symm (pt cW.1.left.obj ((πW.app (.mk (op U))).toFunctor.obj w)))
        (schemePoint U (h t))) Set.univ :=
    coarseSpace_point_generic_of_obj (W.W.toStackOver S) hW.1 hW.2.1 hW.2.2
      cW.1.left πW cW.2.2.2.2.2.2.2.1 w (h t) htgen
  have ha_ht : ∀ s : Spec (U.residueField (h t)), IsGenericPoint
      (Points.map (yoneda.map (U.fromSpecResidueField (h t)) ≫ β) (schemePoint _ s)) Set.univ := by
    intro s
    have hs : s = IsLocalRing.closedPoint (U.residueField (h t)) := Subsingleton.elim _ _
    subst hs
    have e1b : Points.map (yoneda.map (U.fromSpecResidueField (h t)))
        (schemePoint (Spec (U.residueField (h t)))
          (IsLocalRing.closedPoint (U.residueField (h t)))) = schemePoint U (h t) :=
      (schemePoint_map _ _).trans
        (congrArg (schemePoint U) (Scheme.fromSpecResidueField_apply _ _))
    have e1 : Points.map (yoneda.map (U.fromSpecResidueField (h t)) ≫ β)
        (schemePoint (Spec (U.residueField (h t)))
          (IsLocalRing.closedPoint (U.residueField (h t)))) =
        Points.map β (schemePoint U (h t)) := by
      rw [pointsMap_comp]
      exact congrArg (Points.map β) e1b
    rw [e1, hβeq]
    exact hgenMW
  obtain ⟨ψAht, hψAhtfac, hψAhtpt⟩ := presheafOpenImmersion_lift_generic jA hjA
    (yoneda.map (U.fromSpecResidueField (h t)) ≫ β) ha_ht
  have hmUpt : mU (IsLocalRing.closedPoint (T.residueField t)) = h t :=
    (Scheme.Hom.comp_apply mT h _).trans
      (congrArg h (Scheme.fromSpecResidueField_apply t _))
  have ha_ℓ : ∀ s : Spec (T.residueField t), IsGenericPoint
      (Points.map (yoneda.map mU ≫ β) (schemePoint _ s)) Set.univ := by
    intro s
    have hs : s = IsLocalRing.closedPoint (T.residueField t) := Subsingleton.elim _ _
    subst hs
    have e1 : Points.map (yoneda.map mU ≫ β)
        (schemePoint (Spec (T.residueField t)) (IsLocalRing.closedPoint (T.residueField t))) =
        Points.map β (schemePoint U (h t)) := by
      rw [pointsMap_comp]
      exact congrArg (Points.map β)
        ((schemePoint_map _ _).trans (congrArg (schemePoint U) hmUpt))
    rw [e1, hβeq]
    exact hgenMW
  obtain ⟨ψAℓ, hψAℓfac, hψAℓpt⟩ := presheafOpenImmersion_lift_generic jA hjA
    (yoneda.map mU ≫ β) ha_ℓ
  have hψAℓeq : ψAℓ = Spec.map (h.residueFieldMap t) ≫ ψAht := by
    haveI : Mono jA := MorphismProperty.presheaf_mono_of_le
      IsOpenImmersion.le_monomorphisms hjA
    apply yoneda.map_injective
    apply (cancel_mono jA).mp
    calc yoneda.map ψAℓ ≫ jA = yoneda.map mU ≫ β := hψAℓfac
      _ = yoneda.map (Spec.map (h.residueFieldMap t) ≫ ψAht) ≫ jA := by
          rw [yoneda.map_comp, yoneda.map_comp]
          simp only [Category.assoc]
          rw [hψAhtfac,
            ← Category.assoc (yoneda.map mT) (yoneda.map h) β,
            ← Category.assoc (yoneda.map (Spec.map (h.residueFieldMap t)))
              (yoneda.map (U.fromSpecResidueField (h t))) β,
            ← yoneda.map_comp, ← yoneda.map_comp]
          congr 1
          exact congrArg yoneda.map
            (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField h t).symm
  let lam : Spec (U.residueField (h t)) ⟶ U' :=
    yoneda.preimage (hpb.lift (yoneda.map ψAht) (yoneda.map (U.fromSpecResidueField (h t)))
      hψAhtfac)
  have hlamφ : lam ≫ φ = ψAht := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hpb.lift_fst _ _ _
  have hlamj : lam ≫ j = U.fromSpecResidueField (h t) := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_preimage]
    exact hpb.lift_snd _ _ _
  let u'' : U' := lam (IsLocalRing.closedPoint (U.residueField (h t)))
  have hju'' : j u'' = h t :=
    (Scheme.Hom.comp_apply lam j _).symm.trans
      ((congrArg (fun k => k (IsLocalRing.closedPoint (U.residueField (h t)))) hlamj).trans
        (Scheme.fromSpecResidueField_apply _ _))
  have hφu'' : φ u'' = genericPoint A :=
    (Scheme.Hom.comp_apply lam φ _).symm.trans
      ((congrArg (fun k => k (IsLocalRing.closedPoint (U.residueField (h t)))) hlamφ).trans
        (hψAhtpt _))
  have hu'u'' : u' = u'' :=
    j.isOpenEmbedding.injective (hju.trans hju''.symm)
  -- The two objects of `V` over the residue field at `t` are isomorphic,
  -- by the representing fibre product.
  let z : R.space.obj (op (Spec (T.residueField t))) :=
    e.hom.app (op (Spec (T.residueField t))) mT
  have hmU : R.toSource.app (op (Spec (T.residueField t))) z = mU :=
    (ConcreteCategory.congr_hom
      (congrArg (fun η : yoneda.obj T ⟶ yoneda.obj U =>
        η.app (op (Spec (T.residueField t)))) hh) mT).symm
  have hmF : R.toBase.app (op (Spec (T.residueField t))) z = mF := by
    have hmap : yoneda.map second = e.hom ≫ R.toBase := yoneda.map_preimage _
    exact (ConcreteCategory.congr_hom
      (congrArg (fun η : yoneda.obj T ⟶ yoneda.obj (Spec (CommRingCat.of F)) =>
        η.app (op (Spec (T.residueField t)))) hmap) mT).symm
  have hobjOfFst : (R.objOf z).fst =
      StacksBridge.mapObj (R.toSource.app (op (Spec (T.residueField t))) z) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U)
      (op (Spec (T.residueField t)))).injective
    rw [StacksBridge.mapObj_eq, R.objOf_eq]
    exact (R.toSource_app (op (Spec (T.residueField t))) z).symm
  have hobjOfSnd : (R.objOf z).snd =
      StacksBridge.mapObj (R.toBase.app (op (Spec (T.residueField t))) z) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F)))
      (op (Spec (T.residueField t)))).injective
    rw [StacksBridge.mapObj_eq, R.objOf_eq]
    exact (R.toBase_app (op (Spec (T.residueField t))) z).symm
  let wℓ := (W.W.toStack.toSchPseudofunctor.map mU.op.toLoc).toFunctor.obj w
  let vWℓ := (q.left.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj wℓ
  let vFℓ := (rV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj
    (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.obj
      (.mk (op (Spec (T.residueField t)))) from ⟨⟨mF⟩⟩)
  have hzU : ((schemeStack U).toSchPseudofunctor.map mU.op.toLoc).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) from ⟨⟨𝟙 U⟩⟩) =
      (show (schemeStack U).toSchPseudofunctor.obj
        (.mk (op (Spec (T.residueField t)))) from ⟨⟨mU⟩⟩) := by
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) _).injective
    exact (Pseudofunctor.ofPresheaf.objEquiv_map_toFunctor_obj
      (P := yoneda.obj U) mU.op.toLoc _).trans (Category.comp_id mU)
  have wiso : wℓ ≅ (aU.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj
      (show (schemeStack U).toSchPseudofunctor.obj
        (.mk (op (Spec (T.residueField t)))) from ⟨⟨mU⟩⟩) :=
    ((Cat.Hom.toNatIso (aU.naturality mU.op.toLoc)).app ⟨⟨𝟙 U⟩⟩).symm ≪≫
      (aU.app (.mk (op (Spec (T.residueField t))))).toFunctor.mapIso (eqToIso hzU)
  have iso1 : ((aU.vcomp q.left).app (.mk (op (Spec (T.residueField t))))).toFunctor.obj
        (StacksBridge.mapObj mU) ≅
      (rV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj
        (StacksBridge.mapObj mF) :=
    eqToIso (congrArg (((aU.vcomp q.left).app
        (.mk (op (Spec (T.residueField t))))).toFunctor.obj)
      (hobjOfFst.trans (congrArg StacksBridge.mapObj hmU))).symm ≪≫
      (R.objOf z).iso ≪≫
      eqToIso (congrArg ((rV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj)
        (hobjOfSnd.trans (congrArg StacksBridge.mapObj hmF)))
  have iso_v : vWℓ ≅ vFℓ :=
    (q.left.app (.mk (op (Spec (T.residueField t))))).toFunctor.mapIso wiso ≪≫
      eqToIso (congrArg ((q.left.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj)
        (congrArg ((aU.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj)
          (StacksBridge.mapObj_eq mU))).symm ≪≫
      iso1 ≪≫
      eqToIso (congrArg ((rV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj)
        (StacksBridge.mapObj_eq mF))
  have hpt_v : pt cV.1.left.obj
      ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj vWℓ) =
      pt cV.1.left.obj
        ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj vFℓ) :=
    hom_eq cV.1.left.obj
      ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.mapIso iso_v).hom
  have hπf_pt : ∀ {T0 : Scheme.{u}}
      (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T0))),
      f.left.hom.app (op T0) (pt cW.1.left.obj ((πW.app (.mk (op T0))).toFunctor.obj x)) =
        pt cV.1.left.obj
          ((πV.app (.mk (op T0))).toFunctor.obj ((q.left.app (.mk (op T0))).toFunctor.obj x)) := by
    intro T0 x
    obtain ⟨m⟩ := hπf
    have h := hom_eq cV.1.left.obj ((m.app (.mk (op T0))).toNatTrans.app x)
    exact (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      f.left.hom ((πW.app (.mk (op T0))).toFunctor.obj x)).symm.trans h
  have hφF_pt : pt cV.1.left.obj
        ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj vFℓ) =
      (yoneda.map φF ≫ jB).app (op (Spec (T.residueField t))) mF := by
    obtain ⟨m⟩ := hφFmod
    have h := hom_eq cV.1.left.obj ((m.app (.mk (op (Spec (T.residueField t))))).toNatTrans.app
      (show (schemeStack (Spec (CommRingCat.of F))).toSchPseudofunctor.obj
        (.mk (op (Spec (T.residueField t)))) from ⟨⟨mF⟩⟩))
    exact h.trans (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
      (yoneda.map φF ≫ jB) _)
  let ψ1 : Spec (T.residueField t) ⟶ B := ψAℓ ≫ g
  let ψ2 : Spec (T.residueField t) ⟶ B := mF ≫ φF
  have hψ : ψ1 = ψ2 := by
    haveI : Mono jB := MorphismProperty.presheaf_mono_of_le
      IsOpenImmersion.le_monomorphisms hjB
    apply yoneda.map_injective
    apply (cancel_mono jB).mp
    apply yonedaEquiv.injective
    rw [yonedaEquiv_apply, yonedaEquiv_apply]
    calc (yoneda.map ψ1 ≫ jB).app (op (Spec (T.residueField t)))
          (𝟙 (Spec (T.residueField t)))
        = f.left.hom.app (op (Spec (T.residueField t))) (β.app (op (Spec (T.residueField t))) mU) := by
          have e1 : (yoneda.map ψ1 ≫ jB).app (op (Spec (T.residueField t)))
                (𝟙 (Spec (T.residueField t))) =
              f.left.hom.app (op (Spec (T.residueField t)))
                (jA.app (op (Spec (T.residueField t))) ψAℓ) := by
            have hg := congrArg (fun η : yoneda.obj A ⟶
                  cV.1.left.obj => η.app (op (Spec (T.residueField t))) ψAℓ) hgcomm
            simp only [ψ1, NatTrans.comp_app, types_comp_apply, yoneda_map_app,
              Category.id_comp] at hg ⊢
            exact hg
          rw [e1]
          congr 1
          have hf := congrArg (fun η : yoneda.obj (Spec (T.residueField t)) ⟶
              cW.1.left.obj => η.app (op (Spec (T.residueField t)))
                (𝟙 (Spec (T.residueField t)))) hψAℓfac
          exact hf
      _ = f.left.hom.app (op (Spec (T.residueField t)))
            (pt cW.1.left.obj ((πW.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj wℓ)) :=
          congrArg _ (hkeyβ mU)
      _ = pt cV.1.left.obj
            ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj vWℓ) :=
          hπf_pt wℓ
      _ = pt cV.1.left.obj
            ((πV.app (.mk (op (Spec (T.residueField t))))).toFunctor.obj vFℓ) :=
          hpt_v
      _ = (yoneda.map φF ≫ jB).app (op (Spec (T.residueField t))) mF :=
          hφF_pt
      _ = (yoneda.map ψ2 ≫ jB).app (op (Spec (T.residueField t)))
            (𝟙 (Spec (T.residueField t))) := by
          simp [ψ2]
  -- The two evaluations: both sides are the transported residue-field map of
  -- `ψ1 = ψ2` applied to the generic residue class, transported back along
  -- `mT.residueFieldMap`.
  intro c
  have hmTpt : mT (IsLocalRing.closedPoint (T.residueField t)) = t :=
    Scheme.fromSpecResidueField_apply t _
  haveI : IsIso (mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) :=
    Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField T t _
  let τ : (Spec (T.residueField t)).residueField
        (IsLocalRing.closedPoint (T.residueField t)) ⟶ T.residueField t :=
    (asIso (mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
      (T.residueFieldCongr hmTpt).hom
  have hτ : τ = (asIso (mT.residueFieldMap
        (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
      (T.residueFieldCongr hmTpt).hom := rfl
  have hDτ : ((T.residueFieldCongr hmTpt).inv ≫
        mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) ≫ τ =
      𝟙 (T.residueField t) := by
    rw [hτ]
    simp [Category.assoc]
  have hgGen : g (genericPoint A) = genericPoint B :=
    g.genericPoint_eq_of_isDominant
  have hmFpt : mF (IsLocalRing.closedPoint (T.residueField t)) = second t :=
    (Scheme.Hom.comp_apply mT second _).trans (congrArg second hmTpt)
  have hsect : second t = IsLocalRing.closedPoint F := Subsingleton.elim _ _
  have hφF2 : φF (second t) = genericPoint B := by
    rw [hsect]; exact hφF
  have hψ1pt : ψ1 (IsLocalRing.closedPoint (T.residueField t)) = genericPoint B :=
    (Scheme.Hom.comp_apply ψAℓ g _).trans
      ((congrArg g (hψAℓpt _)).trans hgGen)
  have hψ2pt : ψ2 (IsLocalRing.closedPoint (T.residueField t)) = genericPoint B :=
    (Scheme.Hom.comp_apply mF φF _).trans
      ((congrArg φF hmFpt).trans hφF2)
  have hEv : (B.residueFieldCongr hψ1pt).inv ≫
        ψ1.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ =
      (B.residueFieldCongr hψ2pt).inv ≫
        ψ2.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ := by
    have h := congrArg (fun η => η ≫ τ)
      (Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr hψ hψ1pt hψ2pt)
    simpa [Category.assoc] using h
  have hEv2 : (B.residueFieldCongr hψ2pt).inv ≫
        ψ2.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ =
      (B.residueFieldCongr hφF2).inv ≫ φF.residueFieldMap (second t) ≫
        second.residueFieldMap t := by
    have step1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp mF φF
      hmFpt hφF2 hψ2pt
    have step2 : ((Spec (CommRingCat.of F)).residueFieldCongr hmFpt).inv ≫
          mF.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) =
        (((Spec (CommRingCat.of F)).residueFieldCongr (rfl : second t = second t)).inv ≫
          second.residueFieldMap t) ≫
          ((T.residueFieldCongr hmTpt).inv ≫
            mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) :=
      Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp mT second
        hmTpt rfl hmFpt
    calc (B.residueFieldCongr hψ2pt).inv ≫
          ψ2.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ
        = ((B.residueFieldCongr hφF2).inv ≫ φF.residueFieldMap (second t)) ≫
            (((Spec (CommRingCat.of F)).residueFieldCongr hmFpt).inv ≫
              mF.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) ≫ τ := by
          show (B.residueFieldCongr hψ2pt).inv ≫
              (mF ≫ φF).residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ = _
          exact (congrArg (· ≫ τ) step1).trans (by simp only [Category.assoc])
      _ = ((B.residueFieldCongr hφF2).inv ≫ φF.residueFieldMap (second t)) ≫
            ((((Spec (CommRingCat.of F)).residueFieldCongr
                (rfl : second t = second t)).inv ≫ second.residueFieldMap t) ≫
              (((T.residueFieldCongr hmTpt).inv ≫
                mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) ≫ τ)) := by
          rw [step2]
          simp only [Category.assoc]
      _ = (B.residueFieldCongr hφF2).inv ≫ φF.residueFieldMap (second t) ≫
            second.residueFieldMap t := by
          rw [hDτ]
          simp [Category.assoc]
  have hR : ((yoneda.preimage (e.hom ≫ R.toBase)).residueFieldMap t).hom
        ((((Spec (CommRingCat.of F)).residueFieldCongr
              (show (yoneda.preimage (e.hom ≫ R.toBase)) t =
                IsLocalRing.closedPoint F from Subsingleton.elim _ _)).inv.hom.comp
            ((φF.residueFieldMap (IsLocalRing.closedPoint F)).hom.comp
              ((B.residueFieldCongr hφF).inv.hom.comp
                (Stacks.AlgebraicGeometry.genericResidueEquiv B).toRingHom))) c) =
      (((B.residueFieldCongr hφF2).inv ≫ φF.residueFieldMap (second t) ≫
          second.residueFieldMap t).hom (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) := by
    have hinner : ((Spec (CommRingCat.of F)).residueFieldCongr
          (show second t = IsLocalRing.closedPoint F from Subsingleton.elim _ _)).inv.hom
          ((φF.residueFieldMap (IsLocalRing.closedPoint F)).hom
            ((B.residueFieldCongr hφF).inv.hom
              ((Stacks.AlgebraicGeometry.genericResidueEquiv B).toRingHom c))) =
        (φF.residueFieldMap (second t)).hom
          ((B.residueFieldCongr hφF2).inv.hom
            ((Stacks.AlgebraicGeometry.genericResidueEquiv B).toRingHom c)) := by
      have hlem := Stacks.AlgebraicGeometry.residueFieldCongr_hom_residueFieldMap φF
        hsect.symm hφF hφF2 (Stacks.AlgebraicGeometry.genericResidueEquiv B c)
      simp only [← Scheme.residueFieldCongr_inv] at hlem
      exact hlem
    simp only [CommRingCat.comp_apply, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    exact congrArg (second.residueFieldMap t).hom hinner
  rw [hEv2] at hEv
  have hL : (h.residueFieldMap t).hom
        ((((U.residueFieldCongr hju).hom.hom.comp
            (asIso (j.residueFieldMap u')).inv.hom).comp
          ((φ.residueFieldMap u').hom.comp ((A.residueFieldCongr hφu').inv.hom.comp
            (Stacks.AlgebraicGeometry.genericResidueEquiv A).toRingHom)))
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)) =
      (((B.residueFieldCongr hψ1pt).inv ≫
          ψ1.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ).hom
        (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) := by
    -- The point of `Spec (U.residueField (h t))` below `ptℓ`.
    have hψAhtpt' : ψAht (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t))) = genericPoint A :=
      hψAhtpt _
    have hgφ : φ (lam (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) = genericPoint A :=
      (Scheme.Hom.comp_apply lam φ _).symm.trans
        ((congrArg (fun k => k (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) hlamφ).trans hψAhtpt')
    have hj : j (lam (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) = h t :=
      (Scheme.Hom.comp_apply lam j _).symm.trans
        ((congrArg (fun k => k (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) hlamj).trans
          (Scheme.fromSpecResidueField_apply (h t) _))
    have hUf : U.fromSpecResidueField (h t) (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t))) = h t :=
      Scheme.fromSpecResidueField_apply _ _
    have hmU : (mT ≫ h) (IsLocalRing.closedPoint (T.residueField t)) = h t :=
      (Scheme.Hom.comp_apply mT h _).trans (congrArg h hmTpt)
    have hcomp_eq : Spec.map (h.residueFieldMap t) ≫ U.fromSpecResidueField (h t) =
        mT ≫ h :=
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField h t
    have hSmpt : (Spec.map (h.residueFieldMap t) ≫ U.fromSpecResidueField (h t))
          (IsLocalRing.closedPoint (T.residueField t)) = h t :=
      (Scheme.Hom.comp_apply _ _ _).trans hUf
    haveI : IsIso ((U.fromSpecResidueField (h t)).residueFieldMap
          (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))) :=
      Stacks.AlgebraicGeometry.isIso_residueFieldMap_fromSpecResidueField U (h t) _
    -- Transported residue maps along the equal composites `Spec.map ≫ fromSpec = mT ≫ h`.
    have htransU : ((U.residueFieldCongr hUf).inv ≫
          (U.fromSpecResidueField (h t)).residueFieldMap
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)))) ≫
        (((Spec (U.residueField (h t))).residueFieldCongr
            (rfl : Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)) =
              Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
          (Spec.map (h.residueFieldMap t)).residueFieldMap
            (IsLocalRing.closedPoint (T.residueField t))) =
        h.residueFieldMap t ≫
          ((T.residueFieldCongr hmTpt).inv ≫
            mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) := by
      have e1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
        hcomp_eq hSmpt hmU
      have e2 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp
        (Spec.map (h.residueFieldMap t)) (U.fromSpecResidueField (h t)) rfl hUf hSmpt
      have e3 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp mT h
        hmTpt rfl hmU
      have h4 := e2.symm.trans (e1.trans e3)
      simpa [Category.assoc, Scheme.residueFieldCongr_refl] using h4
    have hBτ : (((Spec (U.residueField (h t))).residueFieldCongr
            (rfl : Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)) =
              Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
          (Spec.map (h.residueFieldMap t)).residueFieldMap
            (IsLocalRing.closedPoint (T.residueField t))) ≫ τ =
        (asIso ((U.fromSpecResidueField (h t)).residueFieldMap
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
          (U.residueFieldCongr hUf).hom ≫ h.residueFieldMap t := by
      have hAinvA : ((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
              (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
            (U.residueFieldCongr hUf).hom) ≫
          ((U.residueFieldCongr hUf).inv ≫
            (U.fromSpecResidueField (h t)).residueFieldMap
              (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))) =
          𝟙 ((Spec (U.residueField (h t))).residueField
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)))) := by
        simp [Category.assoc]
      have hmul := congrArg (fun η =>
        ((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
          (U.residueFieldCongr hUf).hom) ≫ η ≫ τ) htransU
      have hDτ2 : (T.residueFieldCongr hmTpt.symm).hom ≫
            mT.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ =
          𝟙 (T.residueField t) := by
        rw [← Category.assoc]; exact hDτ
      simpa [Category.assoc, hAinvA, hDτ2, Scheme.residueFieldCongr_refl] using hmul
    -- Transported residue map of `ψAℓ = Spec.map ≫ ψAht`.
    have stepψAℓ : (A.residueFieldCongr (hψAℓpt
          (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
          ψAℓ.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) =
        ((A.residueFieldCongr hψAhtpt').inv ≫
          ψAht.residueFieldMap (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))) ≫
          (((Spec (U.residueField (h t))).residueFieldCongr
              (rfl : Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)) =
                Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
            (Spec.map (h.residueFieldMap t)).residueFieldMap
              (IsLocalRing.closedPoint (T.residueField t))) := by
      have hfg' : (Spec.map (h.residueFieldMap t) ≫ ψAht)
            (IsLocalRing.closedPoint (T.residueField t)) = genericPoint A :=
        (congrArg (fun k => k (IsLocalRing.closedPoint (T.residueField t)))
          hψAℓeq).symm.trans (hψAℓpt _)
      have e1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
        hψAℓeq (hψAℓpt (IsLocalRing.closedPoint (T.residueField t))) hfg'
      have e2 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp
        (Spec.map (h.residueFieldMap t)) ψAht rfl hψAhtpt' hfg'
      have h4 := e1.trans e2
      simpa [Category.assoc] using h4
    -- Transported residue map of `ψAht = lam ≫ φ`.
    have stepψAht : (A.residueFieldCongr hψAhtpt').inv ≫
          ψAht.residueFieldMap (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))) =
        ((A.residueFieldCongr hgφ).inv ≫
          φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))) ≫
          (((U').residueFieldCongr
              (rfl : lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))) =
                lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
            lam.residueFieldMap (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)))) := by
      have hgφ' : (lam ≫ φ) (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))) = genericPoint A :=
        (congrArg (fun k => k (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) hlamφ).trans hψAhtpt'
      have e1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
        hlamφ hgφ' hψAhtpt'
      have e2 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp lam φ
        rfl hgφ hgφ'
      have h4 := (e2.symm.trans e1).symm
      simpa [Category.assoc] using h4
    -- Transported residue maps along `lam ≫ j = U.fromSpecResidueField`.
    have htransJ : ((U.residueFieldCongr hj).inv ≫
          j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))) ≫
        (((U').residueFieldCongr
            (rfl : lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))) =
              lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
          lam.residueFieldMap (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))) =
        (U.residueFieldCongr hUf).inv ≫
          (U.fromSpecResidueField (h t)).residueFieldMap
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))) := by
      have hjtrans : (lam ≫ j) (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))) = h t :=
        (congrArg (fun k => k (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t)))) hlamj).trans
          (Scheme.fromSpecResidueField_apply (h t) _)
      have e1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp lam j
        rfl hj hjtrans
      have e2 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_congr
        hlamj hjtrans hUf
      have h4 := e1.symm.trans e2
      simpa [Category.assoc] using h4
    have hLamAinv : (((U').residueFieldCongr
            (rfl : lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))) =
              lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
          lam.residueFieldMap (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))) ≫
        ((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
            (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
          (U.residueFieldCongr hUf).hom) =
        (asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
          (U.residueFieldCongr hj).hom := by
      have hJinvJ : ((asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
              (U.residueFieldCongr hj).hom) ≫
            ((U.residueFieldCongr hj).inv ≫
              j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))) =
          𝟙 ((U').residueField (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))) := by
        simp [Category.assoc]
      have hAAinv : ((U.residueFieldCongr hUf).inv ≫
              (U.fromSpecResidueField (h t)).residueFieldMap
                (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t)))) ≫
            ((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
                (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
              (U.residueFieldCongr hUf).hom) =
          𝟙 (U.residueField (h t)) := by
        simp [Category.assoc]
      have hmul := congrArg (fun η =>
        ((asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
          (U.residueFieldCongr hj).hom) ≫ η ≫
          ((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
              (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
            (U.residueFieldCongr hUf).hom)) htransJ
      simpa [Category.assoc, hJinvJ, hAAinv] using hmul
    -- The categorical reduction of the `ψ1` evaluation.
    have hEv1 : (B.residueFieldCongr hψ1pt).inv ≫
          ψ1.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ =
        ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
          ((A.residueFieldCongr hgφ).inv ≫
            φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))) ≫
          (asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
          (U.residueFieldCongr hj).hom ≫ h.residueFieldMap t := by
      have step1 := Scheme.Hom.residueFieldCongr_inv_residueFieldMap_comp
        ψAℓ g (hψAℓpt (IsLocalRing.closedPoint (T.residueField t))) hgGen hψ1pt
      calc (B.residueFieldCongr hψ1pt).inv ≫
            ψ1.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ
          = ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
              (((A.residueFieldCongr (hψAℓpt
                  (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
                ψAℓ.residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) ≫ τ) := by
            show ((B.residueFieldCongr hψ1pt).inv ≫
                (ψAℓ ≫ g).residueFieldMap (IsLocalRing.closedPoint (T.residueField t))) ≫ τ = _
            exact (congrArg (· ≫ τ) step1).trans (by simp only [Category.assoc])
        _ = ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
              (((A.residueFieldCongr hψAhtpt').inv ≫
                ψAht.residueFieldMap (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t)))) ≫
                ((((Spec (U.residueField (h t))).residueFieldCongr
                    (rfl : Spec.map (h.residueFieldMap t)
                      (IsLocalRing.closedPoint (T.residueField t)) =
                      Spec.map (h.residueFieldMap t)
                        (IsLocalRing.closedPoint (T.residueField t)))).inv ≫
                  (Spec.map (h.residueFieldMap t)).residueFieldMap
                    (IsLocalRing.closedPoint (T.residueField t))) ≫ τ)) := by
            rw [stepψAℓ]
            simp only [Category.assoc]
        _ = ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
              (((A.residueFieldCongr hψAhtpt').inv ≫
                ψAht.residueFieldMap (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t)))) ≫
                (((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
                    (Spec.map (h.residueFieldMap t)
                      (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
                  (U.residueFieldCongr hUf).hom) ≫ h.residueFieldMap t)) := by
            rw [hBτ]
            simp only [Category.assoc]
        _ = ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
              (((A.residueFieldCongr hgφ).inv ≫
                φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))) ≫
                ((((U').residueFieldCongr
                    (rfl : lam (Spec.map (h.residueFieldMap t)
                      (IsLocalRing.closedPoint (T.residueField t))) =
                      lam (Spec.map (h.residueFieldMap t)
                        (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
                  lam.residueFieldMap (Spec.map (h.residueFieldMap t)
                    (IsLocalRing.closedPoint (T.residueField t)))) ≫
                  (((asIso ((U.fromSpecResidueField (h t)).residueFieldMap
                      (Spec.map (h.residueFieldMap t)
                        (IsLocalRing.closedPoint (T.residueField t))))).inv ≫
                    (U.residueFieldCongr hUf).hom) ≫ h.residueFieldMap t))) := by
            rw [stepψAht]
            simp only [Category.assoc]
        _ = ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
              ((A.residueFieldCongr hgφ).inv ≫
                φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))) ≫
              (asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
              (U.residueFieldCongr hj).hom ≫ h.residueFieldMap t := by
            have h5 := congrArg (fun η =>
              ((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
                ((A.residueFieldCongr hgφ).inv ≫
                  φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                    (IsLocalRing.closedPoint (T.residueField t))))) ≫ η ≫
                h.residueFieldMap t) hLamAinv
            simpa only [Category.assoc] using h5
    -- The `g` step: the dominant residue-field lemma.
    have hstar : ∀ d : ↥B.functionField,
        Stacks.AlgebraicGeometry.genericResidueEquivOfDominant g d =
          (B.residueFieldCongr hgGen).inv.hom (Stacks.AlgebraicGeometry.genericResidueEquiv B d) := by
      intro d
      have h := congrArg (fun η : B.presheaf.stalk (genericPoint B) ⟶
          B.residueField (g (genericPoint A)) => η.hom d)
        (B.residue_residueFieldCongr hgGen.symm)
      simp only [CommRingCat.comp_apply] at h
      simp only [Stacks.AlgebraicGeometry.genericResidueEquivOfDominant,
        Stacks.AlgebraicGeometry.genericResidueEquiv, Scheme.residueFieldCongr_inv,
        RingEquiv.trans_apply, RingEquiv.coe_toRingHom,
        CategoryTheory.Iso.commRingCatIsoToRingEquiv_toRingHom,
        CategoryTheory.Iso.commRingCatIsoToRingEquiv,
        Stacks.AlgebraicGeometry.stalkResidueEquiv, RingEquiv.ofBijective_apply]
      exact h.symm
    have hτeq : (AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c =
        Stacks.AlgebraicGeometry.functionFieldMap g c := by
      have hcat : CommRingCat.ofHom (Stacks.AlgebraicGeometry.functionFieldMap g) =
          AlgebraicGeometry.Scheme.Hom.functionFieldMap g :=
        (AlgebraicGeometry.Scheme.Hom.eq_functionFieldMap_iff g _).mpr
          (Stacks.AlgebraicGeometry.functionFieldMap_fromSpecStalk g)
      have h2 := congrArg (fun η : B.functionField ⟶ A.functionField => η.hom c) hcat
      simpa using h2.symm
    have hgstep : (g.residueFieldMap (genericPoint A)).hom
          ((B.residueFieldCongr hgGen).inv.hom (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) =
        Stacks.AlgebraicGeometry.genericResidueEquiv A
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c) := by
      have h2 := RingHom.ext_iff.mp
        (Stacks.AlgebraicGeometry.residueFieldMap_comp_genericResidueEquivOfDominant g) c
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom] at h2
      rw [hstar, ← hτeq] at h2
      exact h2
    -- Transport from `lam ptU'` to `u'`.
    have ept : lam (Spec.map (h.residueFieldMap t)
          (IsLocalRing.closedPoint (T.residueField t))) = u' :=
      (congrArg lam (Subsingleton.elim _ _)).trans hu'u''.symm
    have hφstep : (φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))).hom
          ((A.residueFieldCongr hgφ).inv.hom
            (Stacks.AlgebraicGeometry.genericResidueEquiv A
              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))) =
        ((U').residueFieldCongr ept).inv.hom
          ((φ.residueFieldMap u').hom
            ((A.residueFieldCongr hφu').inv.hom
              (Stacks.AlgebraicGeometry.genericResidueEquiv A
                ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))) := by
      have hlem := Stacks.AlgebraicGeometry.residueFieldCongr_hom_residueFieldMap φ ept hgφ hφu'
        (Stacks.AlgebraicGeometry.genericResidueEquiv A
          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))
      have h3 := congrArg ((U').residueFieldCongr ept).inv.hom hlem
      have hcancel : ((U').residueFieldCongr ept).inv.hom
            (((U').residueFieldCongr ept).hom
              ((φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).hom
                ((A.residueFieldCongr hgφ).inv.hom
                  (Stacks.AlgebraicGeometry.genericResidueEquiv A
                    ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))) =
          (φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))).hom
            ((A.residueFieldCongr hgφ).inv.hom
              (Stacks.AlgebraicGeometry.genericResidueEquiv A
                ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))) :=
        CategoryTheory.Iso.hom_inv_id_apply _ _
      exact hcancel.symm.trans h3
    have hjstep : (U.residueFieldCongr hj).hom
          ((asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t)))))).inv.hom
            ((φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))).hom
              ((A.residueFieldCongr hgφ).inv.hom
                (Stacks.AlgebraicGeometry.genericResidueEquiv A
                  ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))) =
        (U.residueFieldCongr hju).hom
          ((asIso (j.residueFieldMap u')).inv.hom
            ((φ.residueFieldMap u').hom
              ((A.residueFieldCongr hφu').inv.hom
                (Stacks.AlgebraicGeometry.genericResidueEquiv A
                  ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))) := by
      have hlemj := Stacks.AlgebraicGeometry.residueFieldCongr_hom_residueFieldMap j ept hj hju
        ((U.residueFieldCongr hju).hom
          ((asIso (j.residueFieldMap u')).inv.hom
            ((φ.residueFieldMap u').hom
              ((A.residueFieldCongr hφu').inv.hom
                (Stacks.AlgebraicGeometry.genericResidueEquiv A
                  ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))))
      have hRHS : (j.residueFieldMap u').hom
            ((U.residueFieldCongr hju).inv.hom
              ((U.residueFieldCongr hju).hom
                ((asIso (j.residueFieldMap u')).inv.hom
                  ((φ.residueFieldMap u').hom
                    ((A.residueFieldCongr hφu').inv.hom
                      (Stacks.AlgebraicGeometry.genericResidueEquiv A
                        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))))) =
          (φ.residueFieldMap u').hom
            ((A.residueFieldCongr hφu').inv.hom
              (Stacks.AlgebraicGeometry.genericResidueEquiv A
                ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))) := by
        have step1 : (U.residueFieldCongr hju).inv.hom
              ((U.residueFieldCongr hju).hom
                ((asIso (j.residueFieldMap u')).inv.hom
                  ((φ.residueFieldMap u').hom
                    ((A.residueFieldCongr hφu').inv.hom
                      (Stacks.AlgebraicGeometry.genericResidueEquiv A
                        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))))) =
            (asIso (j.residueFieldMap u')).inv.hom
              ((φ.residueFieldMap u').hom
                ((A.residueFieldCongr hφu').inv.hom
                  (Stacks.AlgebraicGeometry.genericResidueEquiv A
                    ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))) :=
          CategoryTheory.Iso.hom_inv_id_apply _ _
        rw [step1]
        exact CategoryTheory.Iso.inv_hom_id_apply (asIso (j.residueFieldMap u')) _
      rw [hRHS] at hlemj
      have hjres : (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
            (IsLocalRing.closedPoint (T.residueField t))))).hom
            ((U.residueFieldCongr hj).inv.hom
              ((U.residueFieldCongr hju).hom
                ((asIso (j.residueFieldMap u')).inv.hom
                  ((φ.residueFieldMap u').hom
                    ((A.residueFieldCongr hφu').inv.hom
                      (Stacks.AlgebraicGeometry.genericResidueEquiv A
                        ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))))) =
          ((U').residueFieldCongr ept).inv.hom
            ((φ.residueFieldMap u').hom
              ((A.residueFieldCongr hφu').inv.hom
                (Stacks.AlgebraicGeometry.genericResidueEquiv A
                  ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))) := by
        have h3 := congrArg ((U').residueFieldCongr ept).inv.hom hlemj
        have hcancel : ((U').residueFieldCongr ept).inv.hom
              (((U').residueFieldCongr ept).hom
                ((j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))).hom
                  ((U.residueFieldCongr hj).inv.hom
                    ((U.residueFieldCongr hju).hom
                      ((asIso (j.residueFieldMap u')).inv.hom
                        ((φ.residueFieldMap u').hom
                          ((A.residueFieldCongr hφu').inv.hom
                            (Stacks.AlgebraicGeometry.genericResidueEquiv A
                              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))))))) =
            (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t))))).hom
              ((U.residueFieldCongr hj).inv.hom
                ((U.residueFieldCongr hju).hom
                  ((asIso (j.residueFieldMap u')).inv.hom
                    ((φ.residueFieldMap u').hom
                      ((A.residueFieldCongr hφu').inv.hom
                        (Stacks.AlgebraicGeometry.genericResidueEquiv A
                          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))))) ) :=
          CategoryTheory.Iso.hom_inv_id_apply _ _
        exact hcancel.symm.trans h3
      calc (U.residueFieldCongr hj).hom
            ((asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)))))).inv.hom
              ((φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))).hom
                ((A.residueFieldCongr hgφ).inv.hom
                  (Stacks.AlgebraicGeometry.genericResidueEquiv A
                    ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))))
          = (U.residueFieldCongr hj).hom
              ((U.residueFieldCongr hj).inv.hom
                ((U.residueFieldCongr hju).hom
                  ((asIso (j.residueFieldMap u')).inv.hom
                    ((φ.residueFieldMap u').hom
                      ((A.residueFieldCongr hφu').inv.hom
                        (Stacks.AlgebraicGeometry.genericResidueEquiv A
                          ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))))) := by
            have h3 := congrArg (asIso (j.residueFieldMap
              (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t)))))).inv.hom hjres
            have hcancel : (asIso (j.residueFieldMap
                  (lam (Spec.map (h.residueFieldMap t)
                    (IsLocalRing.closedPoint (T.residueField t)))))).inv.hom
                ((j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t))))).hom
                  ((U.residueFieldCongr hj).inv.hom
                    ((U.residueFieldCongr hju).hom
                      ((asIso (j.residueFieldMap u')).inv.hom
                        ((φ.residueFieldMap u').hom
                          ((A.residueFieldCongr hφu').inv.hom
                            (Stacks.AlgebraicGeometry.genericResidueEquiv A
                              ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))))))) =
                (U.residueFieldCongr hj).inv.hom
                  ((U.residueFieldCongr hju).hom
                    ((asIso (j.residueFieldMap u')).inv.hom
                      ((φ.residueFieldMap u').hom
                        ((A.residueFieldCongr hφu').inv.hom
                          (Stacks.AlgebraicGeometry.genericResidueEquiv A
                            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c)))))) :=
              CategoryTheory.Iso.hom_inv_id_apply _ _
            exact congrArg (U.residueFieldCongr hj).hom
              ((congrArg (asIso (j.residueFieldMap
                (lam (Spec.map (h.residueFieldMap t)
                  (IsLocalRing.closedPoint (T.residueField t)))))).inv.hom hφstep).trans
                (h3.symm.trans hcancel))
        _ = (U.residueFieldCongr hju).hom
              ((asIso (j.residueFieldMap u')).inv.hom
                ((φ.residueFieldMap u').hom
                  ((A.residueFieldCongr hφu').inv.hom
                    (Stacks.AlgebraicGeometry.genericResidueEquiv A
                      ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))))) :=
            CategoryTheory.Iso.inv_hom_id_apply _ _
    -- Assemble: rewrite the `ψ1` evaluation by `hEv1`, then the three steps.
    calc (h.residueFieldMap t).hom
          ((((U.residueFieldCongr hju).hom.hom.comp
              (asIso (j.residueFieldMap u')).inv.hom).comp
            ((φ.residueFieldMap u').hom.comp ((A.residueFieldCongr hφu').inv.hom.comp
              (Stacks.AlgebraicGeometry.genericResidueEquiv A).toRingHom)))
            ((AlgebraicGeometry.Scheme.Hom.functionFieldMap g).hom c))
        = (((B.residueFieldCongr hgGen).inv ≫ g.residueFieldMap (genericPoint A)) ≫
            ((A.residueFieldCongr hgφ).inv ≫
              φ.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
                (IsLocalRing.closedPoint (T.residueField t))))) ≫
            (asIso (j.residueFieldMap (lam (Spec.map (h.residueFieldMap t)
              (IsLocalRing.closedPoint (T.residueField t)))))).inv ≫
            (U.residueFieldCongr hj).hom ≫ h.residueFieldMap t).hom
          (Stacks.AlgebraicGeometry.genericResidueEquiv B c) := by
          simp only [CommRingCat.comp_apply, RingHom.comp_apply,
            RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
          rw [hgstep, hjstep]
      _ = (((B.residueFieldCongr hψ1pt).inv ≫
            ψ1.residueFieldMap (IsLocalRing.closedPoint (T.residueField t)) ≫ τ).hom
          (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) :=
        (congrArg (fun η => η.hom (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) hEv1).symm
  exact hL.trans
    ((congrArg (fun η => η.hom (Stacks.AlgebraicGeometry.genericResidueEquiv B c)) hEv).trans
      hR.symm)

end HodgeAtoms.Stack
