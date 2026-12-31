module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Principal
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_pushforward_proper
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.cycle_pushforward
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.dm_stack_principal_divisor
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_rational_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import Mathlib.Topology.Sober
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField.api
public import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.smooth_fiber_locus.flat.relative_nonzerodivisor_flat.v1.fiber_regular_stalk.fiber_stalk_quotient
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.flat_scheme_degree_zero_comparison.scheme_stack_map_representable_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.smooth_artin_stack_definition.etale_presentation_independence.etale_source_locality
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.GenericFibre
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import StacksFrontier.AlgebraicGeometry.Flatness.Flattening.GenericFibrePointFreeness
import StacksFrontier.AlgebraicGeometry.SyntomicBaseChange.FibreStalk
import StacksFrontier.AlgebraicGeometry.F6Rank89.IdealSheafStalk
import StacksFrontier.AlgebraicGeometry.Spaces.BeauvilleLaszloGlueingProperties
import TauCeti.AlgebraicGeometry.IdealSheaf.OfIdealTop
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory WithZero Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u


/-- The first projection from a represented scheme to the first factor of a 2-fibre product. -/
private noncomputable def firstProjMap {S : StackInGroupoids.{u}} {F : Scheme.{u}}
    {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    {f : S.toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack T).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (e : yoneda.obj F ≅ R.space) :
    StackInGroupoids.Hom (schemeStack F) S :=
  (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
    (R.bicategoricalEquivalence.hom.vcomp
      (TauCeti.Stack.twoFiberProduct.fst _ _))

/-- The first component of the representing pair of a scheme point is its image under the
first projection. -/
private lemma fst_objOf_firstProjMap {S : StackInGroupoids.{u}} {F T' Tleg : Scheme.{u}}
    {G : SchPseudofunctor.{u}}
    {f : S.toSchPseudofunctor.StrongTrans G}
    {t : (schemeStack Tleg).toSchPseudofunctor.StrongTrans G}
    (R : SpaceRep f t) (e : yoneda.obj F ≅ R.space) (b : T' ⟶ F) :
    (R.objOf (e.hom.app (op T') b)).fst =
      ((firstProjMap R e).app (.mk (op T'))).toFunctor.obj ⟨⟨b⟩⟩ := by
  have h := SpaceRep.bicategoricalEquivalence_hom_app_obj R (op T')
    (show ULift.{u + 1} (Discrete (R.space.obj (op T'))) from ⟨⟨e.hom.app (op T') b⟩⟩)
  change ((R.bicategoricalEquivalence.hom.app ⟨op T'⟩).toFunctor.obj
      ⟨⟨e.hom.app (op T') b⟩⟩).fst = _
  rw [h]
  rfl

/-- The underlying ring homomorphism of an isomorphism in `CommRingCat` is bijective. -/
private lemma bijective_hom_of_iso_commRingCat {X Y : CommRingCat.{u}} (α : X ≅ Y) :
    Function.Bijective α.hom.hom := by
  constructor
  · intro x y hxy
    have h := congrArg α.inv.hom hxy
    simpa using h
  · intro y
    refine ⟨α.inv.hom y, ?_⟩
    have h := ConcreteCategory.congr_hom (CategoryTheory.Iso.inv_hom_id α) y
    simpa using h.symm

/-- The stalk map at the fibre point of the projection from a scheme-theoretic fibre to the
ambient scheme is essentially of finite type over the ambient stalk: it factors through the
quotient by the extended maximal ideal. -/
private lemma essFiniteType_fiberι_stalkMap {U W : Scheme.{u}} (πU : W ⟶ U) (w : W) :
    (((πU.fiberι (πU w)).stalkMap (πU.asFiber w)).hom).EssFiniteType := by
  set J := Ideal.map (πU.stalkMap w).hom
    (IsLocalRing.maximalIdeal (U.presheaf.stalk (πU w))) with hJdef
  have H := fiber_stalk_quotient πU w
  dsimp only at H
  rw [← hJdef] at H
  obtain ⟨hker, θ, hθ⟩ := H
  have hquotC : (Ideal.Quotient.mk J).EssFiniteType :=
    (RingHom.FiniteType.of_surjective _ Ideal.Quotient.mk_surjective).essFiniteType
  have hfiber_eq : ((πU.fiberι (πU w)).stalkMap (πU.asFiber w)).hom =
      θ.toRingHom.comp ((Ideal.Quotient.mk J).comp
        (((W.presheaf.stalkCongr (.of_eq (πU.fiberι_asFiber w))).hom).hom)) := by
    apply RingHom.ext
    intro b
    show ((πU.fiberι (πU w)).stalkMap (πU.asFiber w)).hom b =
      θ ((Ideal.Quotient.mk J)
        (((W.presheaf.stalkCongr (.of_eq (πU.fiberι_asFiber w))).hom).hom b))
    rw [hθ]
    simp only [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.Iso.hom_inv_id_apply]
  rw [hfiber_eq]
  exact RingHom.EssFiniteType.comp
    (RingHom.EssFiniteType.comp
      (RingHom.FiniteType.of_surjective _ (bijective_hom_of_iso_commRingCat _).2).essFiniteType
      hquotC)
    (RingHom.FiniteType.of_surjective _ θ.surjective).essFiniteType

/-- The stalk map at the fibre point of the projection from a scheme-theoretic fibre to the
residue-field spectrum is essentially of finite type when the composite structure stalk map and
the fibre-projection stalk map are. -/
private lemma essFiniteType_fiberToSpec_stalkMap {K : Type u} [Field K] {U W : Scheme.{u}}
    (πU : W ⟶ U) (sU : U ⟶ Spec (CommRingCat.of K)) (sW : W ⟶ Spec (CommRingCat.of K))
    (w : W) (hπU_sU : πU ≫ sU = sW)
    (hfiber : (((πU.fiberι (πU w)).stalkMap (πU.asFiber w)).hom).EssFiniteType)
    (hsW : ∀ w' : W, ((sW.stalkMap w').hom).EssFiniteType) :
    (((πU.fiberToSpecResidueField (πU w)).stalkMap (πU.asFiber w)).hom).EssFiniteType := by
  set q := πU.fiberToSpecResidueField (πU w) with hqdef
  set xF := πU.asFiber w with hxFdef
  have hscheme : q ≫ (U.fromSpecResidueField (πU w) ≫ sU) =
      πU.fiberι (πU w) ≫ sW := by
    have hcond : q ≫ U.fromSpecResidueField (πU w) = πU.fiberι (πU w) ≫ πU :=
      (Limits.pullback.condition).symm
    rw [← Category.assoc, hcond, Category.assoc, hπU_sU]
  algebraize [(((U.fromSpecResidueField (πU w)) ≫ sU).stalkMap (q xF)).hom, (q.stalkMap xF).hom,
    ((q.stalkMap xF).hom).comp (((U.fromSpecResidueField (πU w)) ≫ sU).stalkMap (q xF)).hom]
  haveI : Algebra.EssFiniteType
      (↑((Spec (CommRingCat.of K)).presheaf.stalk
        ((U.fromSpecResidueField (πU w) ≫ sU) (q xF))))
      (↑((πU.fiber (πU w)).presheaf.stalk xF)) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    have hcomp1 : ((q.stalkMap xF).hom).comp
          (((U.fromSpecResidueField (πU w)) ≫ sU).stalkMap (q xF)).hom =
        (((q ≫ (U.fromSpecResidueField (πU w) ≫ sU)).stalkMap xF).hom) :=
      (congrArg CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap_comp q _ xF)).symm
    rw [hcomp1]
    have hcong := AlgebraicGeometry.Scheme.Hom.stalkMap_congr_hom
      (q ≫ (U.fromSpecResidueField (πU w) ≫ sU)) (πU.fiberι (πU w) ≫ sW) hscheme xF
    have hEq := congrArg CommRingCat.Hom.hom hcong
    have ess1 : ((((πU.fiberι (πU w)) ≫ sW).stalkMap xF).hom).EssFiniteType :=
      (congrArg CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap_comp (πU.fiberι (πU w)) sW xF)).symm ▸
        RingHom.EssFiniteType.comp (hsW _) hfiber
    have ess2 : ((((Spec (CommRingCat.of K)).presheaf.stalkCongr
          (x := ((q ≫ (U.fromSpecResidueField (πU w) ≫ sU)) xF))
          (y := (((πU.fiberι (πU w)) ≫ sW) xF))
          (.of_eq (by rw [hscheme]))).hom ≫
        ((πU.fiberι (πU w)) ≫ sW).stalkMap xF).hom).EssFiniteType :=
      RingHom.EssFiniteType.comp
        (RingHom.FiniteType.of_surjective _ (bijective_hom_of_iso_commRingCat _).2).essFiniteType
        ess1
    exact hEq.symm ▸ ess2
  exact Algebra.EssFiniteType.of_comp
    (↑((Spec (CommRingCat.of K)).presheaf.stalk
      ((U.fromSpecResidueField (πU w) ≫ sU) (q xF)))) _ _

/-- The first projection of a represented 2-fibre product is injective on scheme points
when the other leg is a monomorphism of presheaves. -/
private lemma firstProjMap_injective {S : StackInGroupoids.{u}} {F Tleg : Scheme.{u}}
    {G : SchemePresheaf.{u}} {f : S.toSchPseudofunctor.StrongTrans
      (Pseudofunctor.ofPresheaf.{u + 1} G)}
    (t : yoneda.obj Tleg ⟶ G) (htmono : Mono t)
    (R : SpaceRep f (ofPresheafHom t)) (e : yoneda.obj F ≅ R.space)
    (T : Scheme.{u}) (a b : T ⟶ F)
    (h : ((firstProjMap R e).app (.mk (op T))).toFunctor.obj ⟨⟨a⟩⟩ ≅
      ((firstProjMap R e).app (.mk (op T))).toFunctor.obj ⟨⟨b⟩⟩) : a = b := by
    have htinj : Function.Injective (t.app (op T)) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app t).1 htmono (op T))
    letI : ((ofPresheafHom t).app (.mk (op T))).toFunctor.Full :=
      (Pseudofunctor.full_ofPresheafMap_app_iff t _).2 htinj
    letI : ((ofPresheafHom t).app (.mk (op T))).toFunctor.Faithful := inferInstance
    let d₁ := R.objOf (e.hom.app (op T) a)
    let d₂ := R.objOf (e.hom.app (op T) b)
    have hfst : d₁.fst ≅ d₂.fst := by
      rw [fst_objOf_firstProjMap R e a, fst_objOf_firstProjMap R e b]
      exact h
    have hfull := (twoFiberProduct_pi1_fullyFaithful (f.app (.mk (op T))).toFunctor
      ((ofPresheafHom t).app (.mk (op T))).toFunctor
      (Functor.FullyFaithful.ofFullyFaithful ((ofPresheafHom t).app (.mk (op T))).toFunctor)).1
    obtain ⟨m, hm⟩ := hfull.map_surjective (X := d₁) (Y := d₂) hfst.hom
    letI : (R.equiv (op T)).IsEquivalence := R.isEquivalence (op T)
    let E := (R.equiv (op T)).asEquivalence
    let v₁ : ULift.{u + 1} (Discrete (R.space.obj (op T))) := ⟨⟨e.hom.app (op T) a⟩⟩
    let v₂ : ULift.{u + 1} (Discrete (R.space.obj (op T))) := ⟨⟨e.hom.app (op T) b⟩⟩
    have hpoint : e.hom.app (op T) a = e.hom.app (op T) b := by
      change pt R.space v₁ = pt R.space v₂
      exact hom_eq R.space ((E.unitIso.app v₁).hom ≫ E.inverse.map m ≫ (E.unitIso.app v₂).inv)
    have := congrArg (e.inv.app (op T)) hpoint
    simpa using this

set_option profiler true in
/-- The flat stalk map from the chart stalk to the common refinement stalk extends the
maximal ideal onto the maximal ideal. -/
@[blueprint "canonical_order.fibre_maximal"]
theorem genericFibre_horizontalOrders_chartHorizontalOrders_fieldIsoChartOrder_canonicalOrder_fibreMaximal
    {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (F : Scheme.{u}) [IsIntegral F] [IsLocallyNoetherian F] (e : yoneda.obj F ≅ R.space)
    (hF_proper : IsProper (yoneda.preimage (e.hom ≫ R.toBase)))
    (ψS : substackFunctionField νM₁.source νM₁.sourceWhole ≃+* F.functionField)
    (θ : Spec F.functionField ⟶
      (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1)
    (hθ : letI : IsIntegral (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1 :=
        (selectedCoarseDenseAffineOpen_properties νM₁.source νM₁.sourceWhole).2.2
      ∀ r : Γ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1, ⊤),
      ψS ((eqToIso (substackFunctionField_def νM₁.source νM₁.sourceWhole)).commRingCatIsoToRingEquiv.symm
        ((selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.1.germToFunctionField
          ⊤ r)) =
        (Scheme.ΓSpecIso F.functionField).hom (θ.appTop r))
    (hθgeom :
      (ofPresheafHom (yoneda.map θ ≫
          (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.2.2.1) :
        (schemeStack (Spec F.functionField)).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace
            (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).1).X.toSchPseudofunctor) =
      (ofPresheafHom
          (yoneda.map (TauCeti.AlgebraicGeometry.Scheme.fromSpecFunctionField F))).vcomp
        ((ofPresheafHom e.hom).vcomp
          ((R.bicategoricalEquivalence.hom.vcomp
              (TauCeti.Stack.twoFiberProduct.fst _ _)).vcomp
            ((νM₁.sourceWhole.W.lift
                (Pseudofunctor.StrongTrans.id νM₁.source.X.toSchPseudofunctor)
                (fun _ _ => by rw [νM₁.source_is_whole]; trivial)).vcomp
              (selectedCoarseDenseAffineOpen νM₁.source νM₁.sourceWhole).2.1.left)))) :
    ∀ (U : Scheme.{u}) (p : StackInGroupoids.Hom (schemeStack U) νM₁.source.X)
      (hEt : IsRepresentableWith (HoldsViaSome @Etale) p)
      (hSurj : IsRepresentableWith (HoldsViaSome @Surjective) p) (u : U)
      [IsDomain (U.presheaf.stalk u)]
      [IsDiscreteValuationRing (U.presheaf.stalk u)]
      (x : {x : F // Order.coheight x = 1})
      (_ : dmFiniteTypeProperStacks.pointOfScheme νM₁.source.X U p u =
        (StackPoints.ofObj (X := νM₁.source.X) (R.objOf (e.hom.app (op F) (𝟙 F))).fst x.1)),
      ∀ (W : Scheme.{u}) (πF : W ⟶ F) (πU : W ⟶ U) (w : W)
        (r : StackInGroupoids.Hom (schemeStack W) νM₁.source.X)
        (hπF : Etale πF) (hπU : Flat πU) (hwU : πU w = u) (hwF : πF w = x.1)
        (hrF : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πF)).vcomp
              (((HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
                (R.bicategoricalEquivalence.hom.vcomp
                  (TauCeti.Stack.twoFiberProduct.fst _ _))) :
                (schemeStack F).toSchPseudofunctor.StrongTrans
                  νM₁.source.X.toSchPseudofunctor))))
        (hrU : Nonempty (Pseudofunctor.StrongTrans.Modification r
            ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map πU)).vcomp p))),
        (IsLocalRing.maximalIdeal (U.presheaf.stalk (πU w))).map (πU.stalkMap w).hom =
          IsLocalRing.maximalIdeal (W.presheaf.stalk w) := by
  intro U p hEt hSurj u hUdom hUdvr x hxpts W πF πU w r hπF hπU hwU hwF hrF hrU
  subst hwU
  obtain ⟨hrF⟩ := hrF
  obtain ⟨hrU⟩ := hrU
  classical
  -- The first projection, the residue-field point of the chart, and structure maps to `Spec K`.
  let Φ : StackInGroupoids.Hom (schemeStack F) νM₁.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom e.hom).vcomp
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst _ _))
  let tκ : StackInGroupoids.Hom (schemeStack (Spec (U.residueField (πU w)))) νM₁.source.X :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (U.fromSpecResidueField (πU w)))).vcomp p
  let πK : F ⟶ Spec (B.residueField (genericPoint B)) := yoneda.preimage (e.hom ≫ R.toBase)
  let sB : B ⟶ Spec (CommRingCat.of K) := yoneda.preimage (jB ≫ M₂.hom.hom)
  let sU : U ⟶ Spec (CommRingCat.of K) :=
    νM₁.source.str ((p.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
  let sF : F ⟶ Spec (CommRingCat.of K) :=
    νM₁.source.str ((Φ.app (.mk (op F))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (F ⟶ F)) from ⟨⟨𝟙 F⟩⟩))
  let sW : W ⟶ Spec (CommRingCat.of K) :=
    νM₁.source.str ((r.app (.mk (op W))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
  -- Naturality of the structure map along scheme morphisms.
  have hstr_nat : ∀ {T V : Scheme.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) νM₁.source.X) (v : V ⟶ T),
      νM₁.source.str ((t.app (.mk (op V))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨v⟩⟩)) =
        v ≫ νM₁.source.str ((t.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) := by
    intro T V t v
    let xT := (t.app (.mk (op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let i₁ := (Cat.Hom.toNatIso (t.naturality v.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
    let i₂ := (Cat.Hom.toNatIso (νM₁.source.toBase.naturality v.op.toLoc)).app xT
    let i₀ : ((schemeStack T).toSchPseudofunctor.map v.op.toLoc).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) ≅
        (show ULift.{u + 1} (Discrete (V ⟶ T)) from ⟨⟨v⟩⟩) :=
      eqToIso (by
        change (⟨⟨v ≫ 𝟙 T⟩⟩ : ULift.{u + 1} (Discrete (V ⟶ T))) = ⟨⟨v⟩⟩
        rw [Category.comp_id])
    let iso := i₂.symm ≪≫ (νM₁.source.toBase.app (.mk (op V))).toFunctor.mapIso (i₁.symm ≪≫
      (t.app (.mk (op V))).toFunctor.mapIso i₀)
    exact (hom_eq (yoneda.obj (Spec (CommRingCat.of K))) iso.hom).symm
  have hsU_fin : LocallyOfFiniteType sU :=
    chart_locallyOfFiniteType νM₁.source νM₁.sourceWhole.isFiniteType U p hEt
  -- `B` is locally of finite type over `Spec K`: pull an étale presentation of `M₂` back along `jB`.
  have hsB_fin : LocallyOfFiniteType sB := by
    have hHolds : HoldsViaSome @LocallyOfFiniteType M₂.hom.hom := by
      have hQS : QuasiSeparatedSpace (Spec (CommRingCat.of K)) := inferInstance
      exact (((algebraic_space_agreement M₂).1 inferInstance hQS).mp hM₂.2.2).2
    rcases hHolds with ⟨π, hπFT⟩
    let hr := π.isEtaleAtlas.relativelyRepresentable
    let P : Scheme.{u} := hr.pullback jB
    let pV : P ⟶ B := hr.snd jB
    let pU : P ⟶ π.U := hr.fst' jB
    have hpV_etale : Etale pV := π.isEtaleAtlas.etale_snd jB
    have hpV_surj : Surjective pV := π.isEtaleAtlas.surjective_snd jB
    have hpU_open : IsOpenImmersion pU :=
      hjB_open.2 π.a (yoneda.map pV) pU (hr.isPullback' jB).flip
    have hsq : yoneda.map pU ≫ π.a = yoneda.map pV ≫ jB := (hr.isPullback' jB).w
    have hsBmap : yoneda.map sB = jB ≫ M₂.hom.hom := yoneda.map_preimage _
    have hcomm : pV ≫ sB = pU ≫ yoneda.preimage (π.a ≫ M₂.hom.hom) := by
      apply yoneda.map_injective
      simp only [Functor.map_comp, Functor.map_preimage, hsBmap]
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ M₂.hom.hom) hsq.symm)).trans (Category.assoc _ _ _)
    have hcomp : LocallyOfFiniteType (pV ≫ sB) := by
      rw [hcomm]
      have : LocallyOfFiniteType (yoneda.preimage (π.a ≫ M₂.hom.hom)) := hπFT
      infer_instance
    exact locallyOfFiniteType_of_etale_surjective_comp P B (Spec (CommRingCat.of K)) pV sB
      hpV_etale hpV_surj hcomp
  have hπU_sU : πU ≫ sU = sW := by
    have hobj : ((Pseudofunctor.ofPresheafMap (yoneda.map πU)).app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨πU⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map πU) (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)).trans ?_
      simp
      exact Category.id_comp πU
    let α := asIso ((hrU.app (.mk (op W))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    let α' := α ≪≫ (p.app (.mk (op W))).toFunctor.mapIso (eqToIso hobj)
    have h2 : νM₁.source.str ((r.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) =
        νM₁.source.str ((p.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ U)) from ⟨⟨πU⟩⟩)) :=
      hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
        ((νM₁.source.toBase.app (.mk (op W))).toFunctor.map α'.hom)
    show πU ≫ νM₁.source.str ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) =
        νM₁.source.str ((r.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    rw [← hstr_nat p πU, ← h2]
  have hπF_sF : πF ≫ sF = sW := by
    have hobj : ((Pseudofunctor.ofPresheafMap (yoneda.map πF)).app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩) =
        (show ULift.{u + 1} (Discrete (W ⟶ F)) from ⟨⟨πF⟩⟩) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (op W)).injective
      refine (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj
        (yoneda.map πF) (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)).trans ?_
      simp
      exact Category.id_comp πF
    let α := asIso ((hrF.app (.mk (op W))).toNatTrans.app
      (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    let α' := α ≪≫ (Φ.app (.mk (op W))).toFunctor.mapIso (eqToIso hobj)
    have h2 : νM₁.source.str ((r.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) =
        νM₁.source.str ((Φ.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ F)) from ⟨⟨πF⟩⟩)) :=
      hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
        ((νM₁.source.toBase.app (.mk (op W))).toFunctor.map α'.hom)
    show πF ≫ νM₁.source.str ((Φ.app (.mk (op F))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (F ⟶ F)) from ⟨⟨𝟙 F⟩⟩)) =
        νM₁.source.str ((r.app (.mk (op W))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩))
    rw [← hstr_nat Φ πF, ← h2]
  have hsF_eq : sF = πK ≫ B.fromSpecResidueField (genericPoint B) ≫ sB := by
    let iν : νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver :=
      νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
    have hπKmap : yoneda.map πK = e.hom ≫ R.toBase := yoneda.map_preimage _
    have hsBmap : yoneda.map sB = jB ≫ M₂.hom.hom := yoneda.map_preimage _
    apply yoneda.map_injective
    ext ⟨T⟩ b
    show (b : T ⟶ F) ≫ sF = (b : T ⟶ F) ≫ πK ≫ B.fromSpecResidueField (genericPoint B) ≫ sB
    rw [← hstr_nat Φ (b : T ⟶ F)]
    -- The two objects of the representing pair for `b`.
    have hfst : (R.objOf (e.hom.app (op T) b)).fst =
        (Φ.app (.mk (op T))).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩ :=
      fst_objOf_firstProjMap R e (b : T ⟶ F)
    have hsnd : (R.objOf (e.hom.app (op T) b)).snd = schemePt ((b : T ⟶ F) ≫ πK) := by
      refine (SpaceRep.objOf_snd R _).trans ?_
      apply schemePt_ext
      show (e.hom ≫ R.toBase).app (op T) b = (b : T ⟶ F) ≫ πK
      rw [← hπKmap]
      simp
    have hM2pt : pt M₂.left.obj
          (((iν.left.vcomp gStack.left).app (.mk (op T))).toFunctor.obj
            ((Φ.app (.mk (op T))).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩)) =
        pt M₂.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
                (.mk (op T))).toFunctor.obj (schemePt ((b : T ⟶ F) ≫ πK))) := by
      have hiso := (R.objOf (e.hom.app (op T) b)).iso.hom
      rw [hfst, hsnd] at hiso
      exact hom_eq M₂.left.obj hiso
    have hstrM2 : νM₁.source.str ((Φ.app (.mk (op T))).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩) =
        M₂.hom.hom.app (op T) (pt M₂.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
                (.mk (op T))).toFunctor.obj (schemePt ((b : T ⟶ F) ≫ πK)))) := by
      let iνg : νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₂).toOver := iν ≫ gStack
      have hw : iνg.left.vcomp (StackOver.ofAlgSpace M₂).toBase =
          νM₁.source.toBase := iνg.w
      have hobj : ((Φ.vcomp (iνg.left.vcomp (StackOver.ofAlgSpace M₂).toBase)).app
            ⟨op T⟩).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩ =
          ((Φ.vcomp νM₁.source.toBase).app ⟨op T⟩).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩ :=
        congrArg (fun t => (t.app ⟨op T⟩).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩)
          (congrArg (fun t => Φ.vcomp t) hw)
      have hpt1 : pt (yoneda.obj (Spec (CommRingCat.of K)))
            (((StackOver.ofAlgSpace M₂).toBase.app ⟨op T⟩).toFunctor.obj
              (((Φ.vcomp iνg.left).app ⟨op T⟩).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩)) =
          M₂.hom.hom.app (op T) (pt M₂.left.obj
            (((Φ.vcomp iνg.left).app ⟨op T⟩).toFunctor.obj ⟨⟨(b : T ⟶ F)⟩⟩)) :=
        Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _
      refine (congrArg (pt (yoneda.obj (Spec (CommRingCat.of K)))) hobj.symm).trans ?_
      exact hpt1.trans (congrArg _ hM2pt)
    rw [hstrM2]
    have hpt : pt M₂.left.obj
          (((HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)).app
                (.mk (op T))).toFunctor.obj (schemePt ((b : T ⟶ F) ≫ πK))) =
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op T)
          ((b : T ⟶ F) ≫ πK) :=
      (Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj _ _).trans
        (congrArg _ (objEquiv_schemePt _))
    rw [hpt]
    show M₂.hom.hom.app (op T)
        ((yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB).app (op T)
          ((b : T ⟶ F) ≫ πK)) = (b : T ⟶ F) ≫ πK ≫
        B.fromSpecResidueField (genericPoint B) ≫ sB
    simp only [← Functor.map_comp, ← hsBmap]
    simp
    show ((jB ≫ M₂.hom.hom).app (op T)) ((b : T ⟶ F) ≫ πK ≫
        B.fromSpecResidueField (genericPoint B)) = (b : T ⟶ F) ≫ πK ≫
      B.fromSpecResidueField (genericPoint B) ≫ sB
    rw [← hsBmap]
    show ((b : T ⟶ F) ≫ πK ≫ B.fromSpecResidueField (genericPoint B)) ≫ sB =
      (b : T ⟶ F) ≫ πK ≫ B.fromSpecResidueField (genericPoint B) ≫ sB
    rw [Category.assoc, Category.assoc]
  have hπK_fin : LocallyOfFiniteType πK := by
    haveI : IsProper πK := hF_proper
    infer_instance
  -- The first projection `Φ` is representable with flat projections.
  have ht_flat : IsRepresentableWith (HoldsViaSome @Flat)
      (HodgeAtoms.Stack.ofPresheafHom
        (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)) := by
    classical
    let fromSpec : Spec (B.residueField (genericPoint B)) ⟶ B :=
      B.fromSpecResidueField (genericPoint B)
    haveI : Flat fromSpec := by
      dsimp [fromSpec]
      infer_instance
    have hfrom : IsRepresentableWith (HoldsViaSome @Flat)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec)) :=
      HodgeAtoms.Stack.schemeStackMap_representableFlat fromSpec
    have hjB_etale : MorphismProperty.presheaf @Etale jB := by
      refine MorphismProperty.relative_monotone
        (P := @IsOpenImmersion) (P' := @Etale) ?_ jB hjB_open
      intro X Y f hf
      haveI := hf
      infer_instance
    have hjB_rep_etale : IsRepresentableWith (HoldsViaSome @Etale)
        (HodgeAtoms.Stack.ofPresheafHom jB) :=
      HodgeAtoms.Stack.isRepresentableEtale_of_presheaf (W := M₂.left) jB hjB_etale
    have hjB_rep_flat : IsRepresentableWith (HoldsViaSome @Flat)
        (HodgeAtoms.Stack.ofPresheafHom jB) := by
      refine ⟨hjB_rep_etale.1, hjB_rep_etale.2.1, ?_⟩
      intro T t
      obtain ⟨R₀, hR₀⟩ := hjB_rep_etale.2.2 T t
      refine ⟨R₀, ?_⟩
      obtain ⟨π₀, hπ₀⟩ := (holdsViaSome_iff_exists R₀.toBase).mp hR₀
      refine (holdsViaSome_iff_exists R₀.toBase).mpr ⟨π₀, ?_⟩
      haveI : Etale (yoneda.preimage (π₀.a ≫ R₀.toBase)) := hπ₀
      infer_instance
    have hcomp : IsRepresentableWith (HoldsViaSome @Flat)
        ((HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec)).vcomp
          (HodgeAtoms.Stack.ofPresheafHom jB)) :=
      compositionRepresentable_of_comp (P₁ := @Flat) (P₂ := @Flat) (P₃ := @Flat)
        (fun k l hk hl => MorphismProperty.comp_mem @Flat k l hk hl)
        (HodgeAtoms.Stack.ofPresheafHom (yoneda.map fromSpec))
        (HodgeAtoms.Stack.ofPresheafHom jB) hfrom hjB_rep_flat
    exact isRepresentableWith_of_iso
      (Pseudofunctor.ofPresheafMapComp.{u + 1} (yoneda.map fromSpec) jB).symm hcomp
  have hprecomp : ∀ {G : SchPseudofunctor.{u}} {P Q : SchemePresheaf.{u}} (eP : P ≅ Q)
      {f : (Pseudofunctor.ofPresheaf.{u + 1} Q).StrongTrans G}
      (hf : IsRepresentableWith (HoldsViaSome @Flat) f),
      IsRepresentableWith (HoldsViaSome @Flat)
        ((HodgeAtoms.Stack.ofPresheafHom eP.hom).vcomp f) := by
    intro G P Q eP f hf
    haveI hEe : ∀ b, ((HodgeAtoms.Stack.ofPresheafHom eP.hom).app b).toFunctor.IsEquivalence := by
      intro b
      have hbij : Function.Bijective (eP.hom.app b.as) := by
        constructor
        · intro x y hxy
          have h := congrArg (eP.inv.app b.as) hxy
          have hleft : eP.inv.app b.as (eP.hom.app b.as x) = x := by
            have h' := ConcreteCategory.congr_hom (NatTrans.congr_app eP.hom_inv_id b.as) x
            simpa using h'
          have hright : eP.inv.app b.as (eP.hom.app b.as y) = y := by
            have h' := ConcreteCategory.congr_hom (NatTrans.congr_app eP.hom_inv_id b.as) y
            simpa using h'
          rw [hleft, hright] at h
          exact h
        · intro y
          refine ⟨eP.inv.app b.as y, ?_⟩
          have h' := ConcreteCategory.congr_hom (NatTrans.congr_app eP.inv_hom_id b.as) y
          simpa using h'
      refine
        { faithful := inferInstance
          full := (Pseudofunctor.full_ofPresheafMap_app_iff eP.hom b).mpr hbij.1
          essSurj := ⟨fun y => ?_⟩ }
      obtain ⟨x, hx⟩ := hbij.2 y.down.as
      refine ⟨(show ULift.{u + 1} (Discrete (P.obj b.as)) from ⟨⟨x⟩⟩), ?_⟩
      exact ⟨Pseudofunctor.ofPresheaf.isoMk hx⟩
    let E := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (HodgeAtoms.Stack.ofPresheafHom eP.hom)
    have h := hf.comp_equivalence E
    rwa [CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h
  have hfirst : IsRepresentableWith (HoldsViaSome @Flat)
      (R.bicategoricalEquivalence.hom.vcomp
        (TauCeti.Stack.twoFiberProduct.fst _ _)) :=
    R.firstProjection_isRepresentableWith νM₁.source.X.isGroupoid ht_flat
  have hΦrep : IsRepresentableWith (HoldsViaSome @Flat) Φ := hprecomp e hfirst
  have hessK_C : ∀ w' : W, ((sW.stalkMap w').hom).EssFiniteType := by
    intro w'
    have hsW_eq : sW = πF ≫ πK ≫ B.fromSpecResidueField (genericPoint B) ≫ sB :=
      hπF_sF.symm.trans (congrArg (fun f => πF ≫ f) hsF_eq)
    haveI : Etale πF := hπF
    have e1 : ((πF.stalkMap w').hom).EssFiniteType := LocallyOfFiniteType.stalkMap πF w'
    haveI : LocallyOfFiniteType πK := hπK_fin
    have e2 : ((πK.stalkMap (πF w')).hom).EssFiniteType :=
      LocallyOfFiniteType.stalkMap πK _
    have e3 : (((B.fromSpecResidueField (genericPoint B)).stalkMap (πK (πF w'))).hom).EssFiniteType := by
      have hmaxbot : IsLocalRing.maximalIdeal (B.presheaf.stalk (genericPoint B)) = ⊥ :=
        IsLocalRing.isField_iff_maximalIdeal_eq.mp
          (Stacks.AlgebraicGeometry.isField_stalk_of_isGenericPoint (genericPoint B)
            (genericPoint_spec B))
      have hresbij : Function.Bijective (B.residue (genericPoint B)).hom := by
        constructor
        · apply (RingHom.injective_iff_ker_eq_bot _).mpr
          show RingHom.ker (B.residue (genericPoint B)).hom = ⊥
          rw [show (B.residue (genericPoint B)).hom =
              IsLocalRing.residue (B.presheaf.stalk (genericPoint B)) from rfl]
          exact IsLocalRing.ker_residue.trans hmaxbot
        · exact AlgebraicGeometry.Scheme.residue_surjective B _
      have hclosed : Function.Bijective
          (((B.fromSpecResidueField (genericPoint B)).stalkMap
            (IsLocalRing.closedPoint (B.residueField (genericPoint B)))).hom) := by
        have hform := Stacks.AlgebraicGeometry.stalkMap_fromSpecResidueField_closedPoint B
          (genericPoint B)
        have hcomp : Function.Bijective
            (((B.fromSpecResidueField (genericPoint B)).stalkMap
                (IsLocalRing.closedPoint (B.residueField (genericPoint B))) ≫
              (AlgebraicGeometry.stalkClosedPointIso
                (B.residueField (genericPoint B))).hom).hom) := by
          have hEq := congrArg CommRingCat.Hom.hom hform
          rw [hEq]
          exact hresbij.comp (bijective_hom_of_iso_commRingCat (B.presheaf.stalkCongr (.of_eq
            (B.fromSpecResidueField_apply (genericPoint B)
              (IsLocalRing.closedPoint (B.residueField (genericPoint B)))))))
        exact (Function.Bijective.of_comp_iff'
          (bijective_hom_of_iso_commRingCat (AlgebraicGeometry.stalkClosedPointIso
            (B.residueField (genericPoint B)))) _).mp hcomp
      have hs0 : πK (πF w') =
          IsLocalRing.closedPoint (B.residueField (genericPoint B)) :=
        Subsingleton.elim _ _
      have hcongr := AlgebraicGeometry.Scheme.Hom.stalkMap_congr_point
        (f := B.fromSpecResidueField (genericPoint B)) (πK (πF w'))
        (IsLocalRing.closedPoint (B.residueField (genericPoint B))) hs0
      have hcomp2 : Function.Bijective
          ((((B.fromSpecResidueField (genericPoint B)).stalkMap (πK (πF w'))) ≫
            (((Spec (B.residueField (genericPoint B))).presheaf.stalkCongr
              (.of_eq hs0)).hom)).hom) := by
        have hEq := congrArg CommRingCat.Hom.hom hcongr
        rw [hEq]
        exact hclosed.comp (bijective_hom_of_iso_commRingCat (B.presheaf.stalkCongr (.of_eq (congrArg
          (B.fromSpecResidueField (genericPoint B)) hs0))))
      have hbij : Function.Bijective
          (((B.fromSpecResidueField (genericPoint B)).stalkMap (πK (πF w'))).hom) :=
        (Function.Bijective.of_comp_iff' (bijective_hom_of_iso_commRingCat _) _).mp hcomp2
      exact (RingHom.FiniteType.of_surjective _ hbij.2).essFiniteType
    haveI : LocallyOfFiniteType sB := hsB_fin
    have e4 : ((sB.stalkMap (B.fromSpecResidueField (genericPoint B) (πK (πF w')))).hom).EssFiniteType :=
      LocallyOfFiniteType.stalkMap sB _
    rw [hsW_eq]
    simp only [AlgebraicGeometry.Scheme.Hom.stalkMap_comp, Scheme.Hom.comp_apply]
    show (((πF.stalkMap w').hom).comp
      ((((πK.stalkMap (πF w')).hom).comp
        ((((B.fromSpecResidueField (genericPoint B)).stalkMap (πK (πF w'))).hom).comp
          ((sB.stalkMap (B.fromSpecResidueField (genericPoint B) (πK (πF w')))).hom))))).EssFiniteType
    exact RingHom.EssFiniteType.comp
      (RingHom.EssFiniteType.comp
        (RingHom.EssFiniteType.comp e4 e3) e2) e1
  have hessAC : ((πU.stalkMap w).hom).EssFiniteType := by
    algebraize [(sU.stalkMap (πU w)).hom, (πU.stalkMap w).hom,
      ((πU.stalkMap w).hom.comp (sU.stalkMap (πU w)).hom)]
    haveI : Algebra.EssFiniteType ((Spec (CommRingCat.of K)).presheaf.stalk (sU (πU w)))
        (W.presheaf.stalk w) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
      have hcomp1 : ((πU.stalkMap w).hom).comp ((sU.stalkMap (πU w)).hom) =
          (((πU ≫ sU).stalkMap w).hom) :=
        (congrArg CommRingCat.Hom.hom
          (AlgebraicGeometry.Scheme.Hom.stalkMap_comp πU sU w)).symm
      rw [hcomp1]
      have hcong := AlgebraicGeometry.Scheme.Hom.stalkMap_congr_hom (πU ≫ sU) sW hπU_sU w
      have hEq := congrArg CommRingCat.Hom.hom hcong
      have h1 : (((πU ≫ sU).stalkMap w).hom).EssFiniteType := by
        rw [hEq]
        exact RingHom.EssFiniteType.comp
          (RingHom.FiniteType.of_surjective _ (bijective_hom_of_iso_commRingCat _).2).essFiniteType (hessK_C w)
      exact h1
    exact Algebra.EssFiniteType.of_comp
      (↑((Spec (CommRingCat.of K)).presheaf.stalk (sU (πU w)))) _ _
  -- The generic fibre projection is pointwise fully faithful because its other leg is mono.
  have hΦinj : ∀ (T : Scheme.{u}) (a b : T ⟶ F),
      Nonempty (((Φ.app (.mk (op T))).toFunctor.obj ⟨⟨a⟩⟩) ≅
        ((Φ.app (.mk (op T))).toFunctor.obj ⟨⟨b⟩⟩)) → a = b := by
    intro T a b ⟨h⟩
    have hjmono : Mono jB := MorphismProperty.presheaf_mono_of_le
      (fun _ _ f hf => by letI : AlgebraicGeometry.IsOpenImmersion f := hf; infer_instance)
      hjB_open
    have htmono : Mono (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB) := by
      letI : Mono jB := hjmono
      infer_instance
    exact firstProjMap_injective _ htmono R e T a b h
  have hformalU : FormallyUnramified πU := by
    apply FormallyUnramified.of_hom_ext πU
    intro A C φ hsurj hnil g₁ g₂ hg hU
    have hΦ : Nonempty (((Φ.app (.mk (op (Spec A)))).toFunctor.obj ⟨⟨g₁ ≫ πF⟩⟩) ≅
        ((Φ.app (.mk (op (Spec A)))).toFunctor.obj ⟨⟨g₂ ≫ πF⟩⟩)) := by
      let a₁ : ULift.{u + 1} (Discrete (Spec A ⟶ W)) := ⟨⟨g₁⟩⟩
      let a₂ : ULift.{u + 1} (Discrete (Spec A ⟶ W)) := ⟨⟨g₂⟩⟩
      have hUobj : (((ofPresheafHom (yoneda.map πU)).vcomp p).app
          (.mk (op (Spec A)))).toFunctor.obj a₁ =
          (((ofPresheafHom (yoneda.map πU)).vcomp p).app
          (.mk (op (Spec A)))).toFunctor.obj a₂ := by
        change ((p.app (.mk (op (Spec A)))).toFunctor.obj ⟨⟨g₁ ≫ πU⟩⟩) =
          ((p.app (.mk (op (Spec A)))).toFunctor.obj ⟨⟨g₂ ≫ πU⟩⟩)
        rw [hU]
      let iF₁ := asIso ((hrF.app (.mk (op (Spec A)))).toNatTrans.app a₁)
      let iF₂ := asIso ((hrF.app (.mk (op (Spec A)))).toNatTrans.app a₂)
      let iU₁ := asIso ((hrU.app (.mk (op (Spec A)))).toNatTrans.app a₁)
      let iU₂ := asIso ((hrU.app (.mk (op (Spec A)))).toNatTrans.app a₂)
      exact ⟨iF₁.symm ≪≫ iU₁ ≪≫ eqToIso hUobj ≪≫ iU₂.symm ≪≫ iF₂⟩
    have hF : g₁ ≫ πF = g₂ ≫ πF := hΦinj _ _ _ hΦ
    have hclosed : AlgebraicGeometry.IsClosedImmersion (Spec.map φ) :=
      (Stacks.BeauvilleLaszlo.isClosedImmersion_SpecMap_iff φ).2 hsurj
    have hker : IsNilpotent (Spec.map φ).ker := by
      refine ⟨2, ?_⟩
      rw [Stacks.AlgebraicGeometry.Scheme.ker_SpecMap,
        ← Scheme.IdealSheafData.ofIdealTop_pow, ← Ideal.map_pow, hnil, Ideal.map_bot]
      exact (Scheme.IdealSheafData.ofIdealTop_eq_bot_iff _).2 rfl
    letI : AlgebraicGeometry.IsClosedImmersion (Spec.map φ) := hclosed
    letI : Etale πF := hπF
    exact FormallyUnramified.hom_ext (Spec.map φ) hker πF hg hF
  have hformal_q : FormallyUnramified (πU.fiberToSpecResidueField (πU w)) := by
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (P := @FormallyUnramified) (CategoryTheory.IsPullback.of_hasPullback _ _) hformalU
  have hfiber := essFiniteType_fiberι_stalkMap πU w
  have hess_q := essFiniteType_fiberToSpec_stalkMap πU sU sW w hπU_sU hfiber hessK_C
  -- Assemble: the fibre stalk map sends the maximal ideal of the residue field (zero) onto
  -- the maximal ideal of the fibre stalk, whose kernel is the extended maximal ideal.
  set q := πU.fiberToSpecResidueField (πU w) with hqdef
  set xF := πU.asFiber w with hxFdef
  have hqmax : (IsLocalRing.maximalIdeal
        ((Spec (U.residueField (πU w))).presheaf.stalk (q xF))).map (q.stalkMap xF).hom =
      IsLocalRing.maximalIdeal ((πU.fiber (πU w)).presheaf.stalk xF) := by
    haveI : FormallyUnramified q := hformal_q
    algebraize [(q.stalkMap xF).hom]
    have hess : Algebra.EssFiniteType
        ((Spec (U.residueField (πU w))).presheaf.stalk (q xF))
        ((πU.fiber (πU w)).presheaf.stalk xF) := by
      rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
      exact hess_q
    haveI : IsLocalHom (algebraMap
        ((Spec (U.residueField (πU w))).presheaf.stalk (q xF))
        ((πU.fiber (πU w)).presheaf.stalk xF)) :=
      AlgebraicGeometry.Scheme.Hom.isLocalHom_stalkMap_toAlgebra q xF
    have hfun : Algebra.FormallyUnramified
        ((Spec (U.residueField (πU w))).presheaf.stalk (q xF))
        ((πU.fiber (πU w)).presheaf.stalk xF) :=
      AlgebraicGeometry.Scheme.Hom.formallyUnramified_stalkMap_toAlgebra q xF
    exact Algebra.FormallyUnramified.map_maximalIdeal
  have hfield : IsLocalRing.maximalIdeal
      ((Spec (U.residueField (πU w))).presheaf.stalk (q xF)) = ⊥ := by
    rw [← IsLocalRing.isField_iff_maximalIdeal_eq]
    apply isField_stalk_of_closure_mem_irreducibleComponents
    have hcl : closure {q xF} = (Set.univ : Set (Spec (U.residueField (πU w)))) := by
      rw [Set.eq_univ_iff_forall]
      intro z
      rw [Subsingleton.elim z (q xF)]
      exact subset_closure rfl
    rw [hcl]
    exact (irreducibleComponents_eq_singleton
      (X := Spec (U.residueField (πU w)))).symm ▸ rfl
  rw [hfield, Ideal.map_bot] at hqmax
  have H := fiber_stalk_quotient πU w
  dsimp only at H
  obtain ⟨hker, -⟩ := H
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.2 fun a ha =>
      map_nonunit (πU.stalkMap w).hom a ha
  · intro b hb
    rw [← hker, RingHom.mem_ker]
    have hb2 := map_nonunit
      ((W.presheaf.stalkCongr (.of_eq (πU.fiberι_asFiber w))).inv ≫
        (πU.fiberι (πU w)).stalkMap (πU.asFiber w)).hom b hb
    rw [← hqmax] at hb2
    exact Ideal.mem_bot.mp hb2

end HodgeAtoms.Stack
