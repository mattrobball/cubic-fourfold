module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
public import TauCeti.Topology.KrullDimension.ClosedCover
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.prestable_curve_stack.stable_marked_curve_scheme_smooth_pure_dim
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleFibreSupportDimension
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.NowhereDenseFibres.FibrePoints
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.fibre_rank
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport.api.comp_section
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.«def».stack_layer.stack_two_fibre_products.groupoid

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pure relative dimension of a composite with a surjective étale map implies pure relative
dimension of the map itself. -/
theorem pureRelativeDimension_of_etale_surjective_comp
    {W U T : Scheme.{u}} (g : W ⟶ U) (f : U ⟶ T)
    [Etale g] (hgS : Surjective g) [LocallyOfFiniteType f] {n : ℕ}
    (hcomp : PureRelativeDimension n (g ≫ f)) :
    PureRelativeDimension n f := by
  classical
  have hfiberMap_surj : ∀ t : T,
      Function.Surjective (Stacks.AlgebraicGeometry.Scheme.Hom.fiberMapComp g f t) := by
    intro t x
    have hmem : x ∈ (f.fiberι t).base ⁻¹' Set.range g.base := by
      obtain ⟨w, hw⟩ := hgS.surj ((f.fiberι t).base x)
      exact ⟨w, hw⟩
    rw [← Stacks.AlgebraicGeometry.Scheme.Hom.range_fiberMapComp g f t] at hmem
    obtain ⟨w, hw⟩ := hmem
    exact ⟨w, hw⟩
  have hfiberPure : ∀ t : T, TauCeti.IsPureDimensional n (f.fiber t) := by
    intro t
    let k := T.residueField t
    letI : (f.fiber t).Over (Spec (CommRingCat.of k)) := f.fiberOverSpecResidueField t
    letI : ((g ≫ f).fiber t).Over (Spec (CommRingCat.of k)) :=
      (g ≫ f).fiberOverSpecResidueField t
    haveI : LocallyOfFiniteType (f.fiber t ↘ Spec (CommRingCat.of k)) := by
      change LocallyOfFiniteType (f.fiberToSpecResidueField t)
      infer_instance
    haveI : LocallyOfFiniteType ((g ≫ f).fiber t ↘ Spec (CommRingCat.of k)) := by
      change LocallyOfFiniteType ((g ≫ f).fiberToSpecResidueField t)
      infer_instance
    refine isPureDimensional_of_forall_topologicalKrullDimAt_eq (k := k) (d := n) ?_
    intro x
    obtain ⟨w, hw⟩ := hfiberMap_surj t x
    have het := (inferInstance : Etale
      (Stacks.AlgebraicGeometry.Scheme.Hom.fiberMapComp g f t))
    have hdimEq : TauCeti.topologicalKrullDimAt ((g ≫ f).fiber t) w =
        TauCeti.topologicalKrullDimAt (f.fiber t)
          ((Stacks.AlgebraicGeometry.Scheme.Hom.fiberMapComp g f t) w) := by
      have h := Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale
        (Stacks.AlgebraicGeometry.Scheme.Hom.fiberMapComp g f t) w
      rw [← tauCeti_topologicalKrullDimAt_eq_stacks,
        ← tauCeti_topologicalKrullDimAt_eq_stacks] at h
      exact h
    have hsrcPure : TauCeti.IsPureDimensional n ((g ≫ f).fiber t) :=
      PureRelativeDimension.isPureDimensional_fiber (g ≫ f) t
    have hsrcDim : TauCeti.topologicalKrullDimAt ((g ≫ f).fiber t) w =
        ((n : ℕ∞) : WithBot ℕ∞) :=
      TauCeti.AlgebraicGeometry.topologicalKrullDimAt_eq_of_isPureDimensional (k := k) hsrcPure w
    rw [hw] at hdimEq
    exact hdimEq.symm.trans hsrcDim
  refine (TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_relativeDimensionLE_and_isPureDimensional_fiber f).mpr
    ⟨?_, hfiberPure⟩
  refine ⟨fun t => ?_⟩
  have hpure := hfiberPure t
  rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents (f.fiber t)]
  refine iSup_le fun C => ?_
  rw [TauCeti.isPureDimensional_iff.mp hpure C.val C.property]

/-- A morphism to a scheme that is pure relative dimension on one étale surjective atlas is pure
relative dimension. -/
theorem isPureRelativeDimensionDMStacks_of_atlas {F : StackInGroupoids.{u}} {L : Scheme.{u}}
    (f : StackInGroupoids.Hom F (schemeStack L)) {A : Scheme.{u}}
    (π : StackInGroupoids.Hom (schemeStack A) F)
    (hπE : IsRepresentableWith (HoldsViaSome @Etale) π)
    (hπS : IsRepresentableWith (HoldsViaSome @Surjective) π) (n : ℕ)
    (hσ : PureRelativeDimension n (yoneda.preimage (homOfStrongTrans (π.vcomp f))))
    (hσlft : LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (π.vcomp f)))) :
    IsPureRelativeDimensionDMStacks f n := by
  classical
  set σ : A ⟶ L := yoneda.preimage (homOfStrongTrans (π.vcomp f)) with hσdef
  have hσpure : PureRelativeDimension n σ := hσ
  have hσlft' : LocallyOfFiniteType σ := hσlft
  intro T s
  obtain ⟨τ, rfl⟩ : ∃ τ : T ⟶ L, s = schemeStackMap τ :=
    ⟨yoneda.preimage (homOfStrongTrans s), delta_flat_strongTrans_eq_schemeStackMap s⟩
  obtain ⟨e0, ep, eq, -⟩ := schemeStackCartesianComparison τ σ
    (Limits.pullback.fst σ τ) (Limits.pullback.snd σ τ)
    (CategoryTheory.IsPullback.flip
      (CategoryTheory.IsPullback.of_hasPullback σ τ))
  have hσeq : π.vcomp f = schemeStackMap σ :=
    delta_flat_strongTrans_eq_schemeStackMap (π.vcomp f)
  let lift := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap τ) f
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap τ) (schemeStackMap σ))
    ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap τ)
      (schemeStackMap σ)).vcomp π)
    (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} (schemeStackMap τ) π
      (eqToIso hσeq.symm))
  let eZ : (schemeStack (Limits.pullback σ τ)).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f (schemeStackMap τ)) :=
    e0.hom.vcomp (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _))
  have hliftE : IsRepresentableWith (HoldsViaSome @Etale) lift :=
    twoFiberProduct_rightMap_isRepresentableWith _ π (eqToIso hσeq.symm)
      (fun b => inferInstance) (fun b => inferInstance) (fun b => inferInstance) hπE
  have hliftS : IsRepresentableWith (HoldsViaSome @Surjective) lift :=
    twoFiberProduct_rightMap_isRepresentableWith _ π (eqToIso hσeq.symm)
      (fun b => inferInstance) (fun b => inferInstance) (fun b => inferInstance) hπS
  have hswapE : IsRepresentableWith (HoldsViaSome @Etale)
      (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _)) :=
    isRepresentableWith_comp_of_section _ lift _
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.inv
      (fun b => ⟨inferInstance, inferInstance⟩)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.counit
      (twoFibreProduct_isGroupoid _ _ inferInstance inferInstance) hliftE
  have hswapS : IsRepresentableWith (HoldsViaSome @Surjective)
      (lift.vcomp (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _)) :=
    isRepresentableWith_comp_of_section _ lift _
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.inv
      (fun b => ⟨inferInstance, inferInstance⟩)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} _ _).equivalenceOfIsEquivalence.counit
      (twoFibreProduct_isGroupoid _ _ inferInstance inferInstance) hliftS
  have heZE : IsRepresentableWith (HoldsViaSome @Etale) eZ :=
    IsRepresentableWith.comp_equivalence e0 hswapE
  have heZS : IsRepresentableWith (HoldsViaSome @Surjective) eZ :=
    IsRepresentableWith.comp_equivalence e0 hswapS
  refine ⟨⟨Limits.pullback σ τ, eZ, heZE, heZS⟩, ?_⟩
  intro U p hpE hpS
  obtain ⟨W, α, β, hαE, hαS, hβE, hβS, hαβ⟩ := delta_flat_common_cover_over_base
    (G := twoFibreProductStack f (schemeStackMap τ))
    (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _) p eZ hpE hpS heZE heZS
  have hesnd : yoneda.preimage (homOfStrongTrans (eZ.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _))) =
      Limits.pullback.snd σ τ := by
    have hE : eZ = e0.hom.vcomp (lift.vcomp
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (schemeStackMap τ) f)) := rfl
    refine delta_flat_preimage_eq_of_iso _ _ ?_
    refine eqToIso (congrArg (fun φ => φ.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (schemeStackMap τ))) hE) ≪≫ ?_
    exact (α_ e0.hom (lift.vcomp
        (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (schemeStackMap τ) f))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (schemeStackMap τ))) ≪≫
      Bicategory.whiskerLeftIso e0.hom
        ((α_ lift (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (schemeStackMap τ) f)
          (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f (schemeStackMap τ))) ≪≫
        Bicategory.whiskerLeftIso lift
          (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} (schemeStackMap τ) f)) ≪≫
      Bicategory.whiskerLeftIso e0.hom
        (TauCeti.Stack.twoFiberProduct.liftCompFst (schemeStackMap τ) f
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (schemeStackMap τ) (schemeStackMap σ))
          ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (schemeStackMap τ)
            (schemeStackMap σ)).vcomp π)
          (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} (schemeStackMap τ) π
            (eqToIso hσeq.symm))) ≪≫ ep
  let φ : U ⟶ T := yoneda.preimage (homOfStrongTrans
    (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} _ _)))
  have hcompEq : α ≫ φ = β ≫ Limits.pullback.snd σ τ :=
    hαβ.trans (congrArg (β ≫ ·) hesnd)
  haveI : Etale α := hαE
  haveI : Surjective α := hαS
  haveI : Etale β := hβE
  haveI : Surjective β := hβS
  haveI : LocallyOfFiniteType σ := hσlft'
  haveI : PureRelativeDimension n σ := hσpure
  have hSndPure : PureRelativeDimension n (Limits.pullback.snd σ τ) :=
    PureRelativeDimension.of_isPullback (CategoryTheory.IsPullback.of_hasPullback σ τ)
  haveI : LocallyOfFiniteType (Limits.pullback.snd σ τ) := by infer_instance
  have hβPure : PureRelativeDimension 0 β := inferInstance
  have hβSnd : PureRelativeDimension n (β ≫ Limits.pullback.snd σ τ) := by
    have h := pureRelativeDimension_comp_of_flat β (Limits.pullback.snd σ τ) 0 n
      (inferInstance : Flat β) (inferInstance : LocallyOfFiniteType β)
      (inferInstance : LocallyOfFiniteType (Limits.pullback.snd σ τ)) hβPure hSndPure
    simpa using h
  have hαφ : PureRelativeDimension n (α ≫ φ) := by
    rw [hcompEq]
    exact hβSnd
  have hφlft : LocallyOfFiniteType φ := by
    apply Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale α φ hαS hαE
    rw [hcompEq]
    exact inferInstance
  haveI : LocallyOfFiniteType φ := hφlft
  exact pureRelativeDimension_of_etale_surjective_comp α φ hαS hαφ

/-- The structure map of an integral closed substack of finite type over a field, of dimension `d`,
has pure relative dimension `d` over the field. -/
theorem dmStack_toSpec_isPureRelativeDimension (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (I : IntegralSubstack.IntegralClosedSubstack X)
    (d : ℕ) (hd : I.dimension = (d : WithBot ℕ∞)) :
    IsPureRelativeDimensionDMStacks (I.W.toStackOver X).toBase d := by
  classical
  obtain ⟨hDM, _, hFT⟩ := closedSubstack_inherits_stack_properties X I
  obtain ⟨U, p, hpE, hpS⟩ := I.etaleAtlas_exists
  let σ : U ⟶ Spec (CommRingCat.of K) :=
    yoneda.preimage (homOfStrongTrans (p.vcomp (I.W.toStackOver X).toBase))
  have hpure : TauCeti.IsPureDimensional d U :=
    IntegralSubstack.atlas_isPureDimensional K X I d hd U p hpE hpS
  have hσpure : PureRelativeDimension d σ := by
    rw [TauCeti.AlgebraicGeometry.pureRelativeDimension_iff_of_field σ]
    refine ⟨?_, hpure⟩
    rw [TauCeti.AlgebraicGeometry.relativeDimensionLE_iff_of_field σ,
      TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents U]
    refine iSup_le fun C => ?_
    rw [TauCeti.isPureDimensional_iff.mp hpure C.val C.property]
  have hσlft : LocallyOfFiniteType σ := by
    have hstr := IntegralSubstack.chart_locallyOfFiniteType (I.W.toStackOver X) hFT U p hpE
    have hstr_eq_of_iso : ∀ {T : Scheme.{u}}
        {x y : (I.W.toStackOver X).X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y),
        (I.W.toStackOver X).str x = (I.W.toStackOver X).str y := by
      intro T x y e
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
        (((I.W.toStackOver X).toBase.app (.mk (op T))).toFunctor.map e.hom)
    have hstr_nat : ∀ {S T : Scheme.{u}} (k : S ⟶ T)
        (x : (I.W.toStackOver X).X.toSchPseudofunctor.obj (.mk (op T))),
        (I.W.toStackOver X).str
            (((I.W.toStackOver X).X.toSchPseudofunctor.map k.op.toLoc).toFunctor.obj x) =
          k ≫ (I.W.toStackOver X).str x := by
      intro S T k x
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (Spec (CommRingCat.of K)))
        ((Cat.Hom.toNatIso ((I.W.toStackOver X).toBase.naturality k.op.toLoc)).hom.app x)
    have heq : σ = (I.W.toStackOver X).str
        ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
      apply yoneda.map_injective
      rw [Functor.map_preimage]
      ext b x
      change (homOfStrongTrans (p.vcomp (I.W.toStackOver X).toBase)).app b x =
        (yoneda.map ((I.W.toStackOver X).str
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))).app b x
      have h1 : (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨x⟩⟩) =
          ((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) :=
        congrArg (fun f : b.unop ⟶ U =>
            (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨f⟩⟩))
          (Category.comp_id x).symm
      have hpure_str : (homOfStrongTrans (p.vcomp (I.W.toStackOver X).toBase)).app b x =
          (I.W.toStackOver X).str
            ((p.app (.mk b)).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨x⟩⟩)) := by
        rfl
      rw [hpure_str]
      have hstep1 : (I.W.toStackOver X).str
            ((p.app (.mk b)).toFunctor.obj
              (show ULift.{u + 1} (Discrete (b.unop ⟶ U)) from ⟨⟨x⟩⟩)) =
          (I.W.toStackOver X).str
            ((p.app (.mk b)).toFunctor.obj
              (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) := by
        rw [← h1]
      rw [hstep1]
      have hnat' := (Cat.Hom.toNatIso ((p.naturality x.op.toLoc))).app
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)
      change (I.W.toStackOver X).str
          ((p.app (.mk b)).toFunctor.obj
            (((schemeStack U).toSchPseudofunctor.map x.op.toLoc).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) =
        x ≫ (I.W.toStackOver X).str
          ((p.app (.mk (op U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))
      exact (hstr_eq_of_iso hnat').trans
        (hstr_nat x ((p.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
    rw [heq]
    exact hstr
  exact isPureRelativeDimensionDMStacks_of_atlas
    (F := (I.W.toStackOver X).X) (L := Spec (CommRingCat.of K))
    (f := (I.W.toStackOver X).toBase) (A := U) p hpE hpS d hσpure hσlft

end HodgeAtoms.Stack
