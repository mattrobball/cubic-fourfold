module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.AffineScheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
public import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.atlas_composite_chart_pullback_spread_space_rep
public import HodgeAtoms.Nodes.def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.isFinite_restrict_of_locallyQuasiFinite_of_genericFiber_finite
import HodgeAtoms.Nodes.def.stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.def.stack_layer.users.prestable_curves.atlas_common_refinement.etale_atlas_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.pointTrans_schemeStackMap_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.space_rep_of_modification
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.generic_chart_pullback_finite_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.exists_finite_neighborhood_preimage_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.etale_site_cohomology.scheme_etale_comparison.scheme_etale_category_equivalence.essentially_surjective.etale_of_etale_on_etale_presentation.etale_surjective_precomposition_cancellation
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Limits.SigmaDescent
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.Assembly.Relativize

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- After shrinking the chart around its generic point, the representing algebraic
space of the composite pullback is finite on some étale presentation over an affine
integral open. Stacks 02NW; step of
`atlas_composite_chart_pullback_finite_after_shrink`. -/
@[blueprint "atlas_composite_chart_pullback_holds_finite_after_shrink"]
theorem atlasCompositeChartPullbackHoldsFiniteAfterShrink {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (H : Scheme.{u})
    (aH : StackInGroupoids.Hom (schemeStack H) W.W.toStack)
    (U1 : Scheme.{u}) (hU1 : AlgebraicGeometry.IsIntegral U1) (hU1ne : Nonempty U1)
    (aV1 : StackInGroupoids.Hom (schemeStack U1) V.W.toStack)
    (R : SpaceRep (aH.vcomp q.left) aV1)
    (hRlft : HoldsViaSome @LocallyOfFiniteType R.toBase)
    (hRqs : HoldsViaSome @QuasiSeparated R.toBase)
    (hRqc : HoldsViaSome @QuasiCompact R.toBase)
    (Lf : Type u) [Field Lf]
    (a1 : U1.residueField (genericPoint U1) →+* Lf)
    (R1 : SpaceRep (aH.vcomp q.left)
      (pointTrans V.W.toStack.toSchPseudofunctor (Spec (CommRingCat.of Lf))
        ((aV1.app ⟨op (Spec (CommRingCat.of Lf))⟩).toFunctor.obj
          (ULift.up (Discrete.mk
            (Spec.map (CommRingCat.ofHom a1) ≫
              U1.fromSpecResidueField (genericPoint U1)))))))
    (T1 : Scheme.{u}) (e1 : yoneda.obj T1 ≅ R1.space)
    (hfin1 : IsFinite (yoneda.preimage (e1.hom ≫ R1.toBase))) :
    ∃ (U2 : Scheme.{u}) (_ : AlgebraicGeometry.IsIntegral U2) (_ : IsAffine U2) (i2 : U2 ⟶ U1)
      (aV2 : StackInGroupoids.Hom (schemeStack U2) V.W.toStack)
      (R2 : SpaceRep (aH.vcomp q.left) aV2),
      IsOpenImmersion i2 ∧ Nonempty U2 ∧
      i2.base (genericPoint U2) = genericPoint U1 ∧
      aV2 = (HodgeAtoms.schemeStackMap i2).vcomp aV1 ∧
      HoldsViaSome @IsFinite R2.toBase ∧
      HoldsViaSome @QuasiSeparated R2.toBase := by
  classical
  -- Pullback of an etale presentation along a base change of the representation.
  have helper : ∀ {F G : SchPseudofunctor.{u}} {ν : F.StrongTrans G} {T U2 : Scheme.{u}}
      {t : (schemeStack T).toSchPseudofunctor.StrongTrans G} (R : SpaceRep ν t)
      (π : EtalePresentation R.space) (i2 : U2 ⟶ T)
      (Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap i2).vcomp t))
      (e : Rc.space ≅ pullback R.toBase (yoneda.map i2))
      (he : e.hom ≫ pullback.snd R.toBase (yoneda.map i2) = Rc.toBase),
      ∃ (π2 : EtalePresentation Rc.space)
        (eU : π2.U ≅ pullback (yoneda.preimage (π.a ≫ R.toBase)) i2),
        π2.a ≫ Rc.toBase =
          yoneda.map (eU.hom ≫
            pullback.snd (yoneda.preimage (π.a ≫ R.toBase)) i2) := by
    intro F G ν T U2 t R π i2 Rc e he
    set f : π.U ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hfdef
    have hf : π.a ≫ R.toBase = yoneda.map f := (yoneda.map_preimage _).symm
    set a_lift : yoneda.obj (pullback f i2) ⟶ pullback R.toBase (yoneda.map i2) :=
      pullback.lift (yoneda.map (pullback.fst f i2) ≫ π.a) (yoneda.map (pullback.snd f i2)) (by
        rw [Category.assoc, hf, ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition]) with ha_lift
    have hsch : IsPullback (yoneda.map (pullback.fst f i2)) (yoneda.map (pullback.snd f i2))
        (yoneda.map f) (yoneda.map i2) := (IsPullback.of_hasPullback f i2).map yoneda
    have hw : yoneda.map (pullback.fst f i2) ≫ π.a =
        a_lift ≫ pullback.fst R.toBase (yoneda.map i2) := (pullback.lift_fst _ _ _).symm
    have hcompat : ∀ (s : PullbackCone π.a (pullback.fst R.toBase (yoneda.map i2))),
        s.fst ≫ yoneda.map f =
          (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) ≫ yoneda.map i2 := by
      intro s
      calc s.fst ≫ yoneda.map f = s.fst ≫ (π.a ≫ R.toBase) := by rw [← hf]
        _ = (s.snd ≫ pullback.fst R.toBase (yoneda.map i2)) ≫ R.toBase := by
          rw [← Category.assoc, s.condition]
        _ = (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) ≫ yoneda.map i2 := by
          rw [Category.assoc, pullback.condition, ← Category.assoc]
    have hsq : IsPullback (yoneda.map (pullback.fst f i2)) a_lift π.a
        (pullback.fst R.toBase (yoneda.map i2)) := by
      refine ⟨⟨hw⟩, ⟨PullbackCone.IsLimit.mk hw
        (fun s => hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s))
        (fun s => hsch.lift_fst _ _ _) (fun s => by
          apply pullback.hom_ext
          · calc ((hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
                  a_lift) ≫ pullback.fst R.toBase (yoneda.map i2))
                = s.fst ≫ π.a := by
                  rw [Category.assoc, ← hw, ← Category.assoc, hsch.lift_fst]
              _ = s.snd ≫ pullback.fst R.toBase (yoneda.map i2) := s.condition
          · calc ((hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
                  a_lift) ≫ pullback.snd R.toBase (yoneda.map i2))
                = s.snd ≫ pullback.snd R.toBase (yoneda.map i2) := by
                  rw [Category.assoc, ha_lift, pullback.lift_snd, hsch.lift_snd]) ?_⟩⟩
      intro s m hm1 hm2
      apply hsch.hom_ext
      · rw [hm1, hsch.lift_fst]
      · calc m ≫ yoneda.map (pullback.snd f i2)
            = m ≫ a_lift ≫ pullback.snd R.toBase (yoneda.map i2) := by
              rw [← Category.assoc, ha_lift, Category.assoc, pullback.lift_snd]
          _ = s.snd ≫ pullback.snd R.toBase (yoneda.map i2) := by
              rw [← Category.assoc, hm2]
          _ = hsch.lift s.fst (s.snd ≫ pullback.snd R.toBase (yoneda.map i2)) (hcompat s) ≫
              yoneda.map (pullback.snd f i2) := (hsch.lift_snd _ _ _).symm
    have hatlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a_lift :=
      etaleAtlas_baseChange hsq π.isEtaleAtlas
    refine ⟨⟨pullback f i2, a_lift ≫ e.inv, hatlas.comp_iso e.symm⟩, Iso.refl _, ?_⟩
    have hesnd : e.inv ≫ Rc.toBase = pullback.snd R.toBase (yoneda.map i2) := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    change (a_lift ≫ e.inv) ≫ Rc.toBase = _
    simp only [Iso.refl_hom, Category.id_comp]
    rw [Category.assoc, hesnd, ha_lift, pullback.lift_snd]
  -- The QC presentation and its finite generic fibre.
  obtain ⟨πqc, hqc⟩ := (holdsViaSome_iff_exists R.toBase).mp hRqc
  set fq : πqc.U ⟶ U1 := yoneda.preimage (πqc.a ≫ R.toBase) with hfqdef
  haveI : QuasiCompact fq := hqc
  haveI : LocallyOfFiniteType fq :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      R.isAlgebraicSpace R.toBase).mp hRlft πqc
  have hgf : IsFinite (pullback.snd fq (U1.fromSpecResidueField (genericPoint U1))) := by
    let mU : Spec (CommRingCat.of Lf) ⟶ U1 :=
      Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1)
    obtain ⟨RcLf, eLf, heLf⟩ := spaceRep_comp_schemeStackMap (aH.vcomp q.left) aV1 R mU
    obtain ⟨πLf, eLfU, hprojLf⟩ := helper R πqc mU RcLf eLf heLf
    obtain ⟨mPt⟩ := pointTrans_schemeStackMap_modification U1 (Spec (CommRingCat.of Lf)) mU aV1
    obtain ⟨RA, eiA, htbA⟩ := spaceRep_of_modification (fun T => V.W.toStack.isGroupoid T) mPt RcLf
    obtain ⟨esp, hesp⟩ := space_representation_iso_over_base RA R1
    set a1pf : yoneda.obj πLf.U ⟶ R1.space := (πLf.a ≫ eiA.inv) ≫ esp.hom with ha1pf
    have hatlas1pf : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas a1pf :=
      (πLf.isEtaleAtlas.comp_iso eiA.symm).comp_iso esp
    set hALf : πLf.U ⟶ T1 := yoneda.preimage (a1pf ≫ e1.inv) with hhALf
    have hEtaleALf : Etale hALf := by
      have hα : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map hALf) := by
        rw [yoneda.map_preimage]
        exact hatlas1pf.comp_iso e1.symm
      exact (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff hALf).mp hα |>.1
    haveI : Etale hALf := hEtaleALf
    haveI : IsFinite (yoneda.preimage (e1.hom ≫ R1.toBase)) := hfin1
    have hfact : hALf ≫ yoneda.preimage (e1.hom ≫ R1.toBase) =
        eLfU.hom ≫ pullback.snd fq mU := by
      apply yoneda.map_injective
      rw [yoneda.map_comp, yoneda.map_preimage, yoneda.map_preimage]
      calc (a1pf ≫ e1.inv) ≫ (e1.hom ≫ R1.toBase)
            = ((a1pf ≫ e1.inv) ≫ e1.hom) ≫ R1.toBase := (Category.assoc _ _ _).symm
        _ = (a1pf ≫ (e1.inv ≫ e1.hom)) ≫ R1.toBase :=
            congrArg (· ≫ R1.toBase) (Category.assoc _ _ _)
        _ = a1pf ≫ R1.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
        _ = ((πLf.a ≫ eiA.inv) ≫ esp.hom) ≫ R1.toBase := by rw [ha1pf]
        _ = (πLf.a ≫ eiA.inv) ≫ (esp.hom ≫ R1.toBase) := Category.assoc _ _ _
        _ = (πLf.a ≫ eiA.inv) ≫ RA.toBase :=
            congrArg (fun k => (πLf.a ≫ eiA.inv) ≫ k) hesp
        _ = (πLf.a ≫ eiA.inv) ≫ (eiA.hom ≫ RcLf.toBase) :=
            congrArg (fun k => (πLf.a ≫ eiA.inv) ≫ k) htbA
        _ = ((πLf.a ≫ eiA.inv) ≫ eiA.hom) ≫ RcLf.toBase := (Category.assoc _ _ _).symm
        _ = (πLf.a ≫ (eiA.inv ≫ eiA.hom)) ≫ RcLf.toBase :=
            congrArg (· ≫ RcLf.toBase) (Category.assoc _ _ _)
        _ = πLf.a ≫ RcLf.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
        _ = yoneda.map (eLfU.hom ≫ pullback.snd fq mU) := hprojLf
    haveI : LocallyQuasiFinite (eLfU.hom ≫ pullback.snd fq mU) := by
      rw [← hfact]
      infer_instance
    haveI : QuasiCompact (eLfU.hom ≫ pullback.snd fq mU) := by infer_instance
    have hfinLf : IsFinite (eLfU.hom ≫ pullback.snd fq mU) :=
      IsFinite.of_locallyQuasiFinite _
    haveI : IsFinite (eLfU.hom ≫ pullback.snd fq mU) := hfinLf
    have hfinSnd : IsFinite (pullback.snd fq mU) := by
      have heq : pullback.snd fq mU =
          eLfU.inv ≫ (eLfU.hom ≫ pullback.snd fq mU) := by
        rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [heq]
      infer_instance
    haveI : IsFinite (pullback.snd fq mU) := hfinSnd
    haveI : IsFinite (pullback.snd fq
        (Spec.map (CommRingCat.ofHom a1) ≫ U1.fromSpecResidueField (genericPoint U1))) := hfinSnd
    have hfinG : IsFinite (pullback.snd
        (pullback.snd fq (U1.fromSpecResidueField (genericPoint U1)))
        (Spec.map (CommRingCat.ofHom a1))) := by
      have heq := pullbackLeftPullbackSndIso_hom_snd fq
        (U1.fromSpecResidueField (genericPoint U1)) (Spec.map (CommRingCat.ofHom a1))
      rw [← heq]
      exact MorphismProperty.IsStableUnderComposition.comp_mem _ _ inferInstance hfinSnd
    exact genericChartPullbackFiniteDescent a1 _ hfinG
  -- Generic point of an open subscheme containing the generic point.
  have hgenOpens : ∀ {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] (W : X.Opens)
      (hηW : genericPoint X ∈ W),
      IsGenericPoint (⟨genericPoint X, hηW⟩ : W.toScheme) Set.univ := by
    intro X _ W hηW
    have hηgen : IsGenericPoint (⟨genericPoint X, hηW⟩ : W.toScheme) Set.univ := by
      rw [isGenericPoint_iff_specializes]
      intro y
      constructor
      · intro _
        exact Set.mem_univ y
      · intro _
        rw [specializes_iff_forall_open]
        intro O hO hyO
        have h1 : (genericPoint X : X) ⤳ y.val :=
          (genericPoint_spec X).specializes (Set.mem_univ _)
        set O' : W.toScheme.Opens := ⟨O, hO⟩ with hO'def
        have hyO' : y.val ∈ W.ι ''ᵁ O' := ⟨y, hyO, rfl⟩
        have h2 := h1.mem_open (W.ι ''ᵁ O').isOpen hyO'
        obtain ⟨z, hzO, hz⟩ := h2
        have hzy : z = ⟨genericPoint X, hηW⟩ := by
          apply Subtype.ext
          simp only [Scheme.Opens.ι_apply] at hz
          exact hz
        rw [← hzy]
        exact hzO
    exact hηgen
  -- An affine open neighbourhood of the generic point, and the representation over it.
  have hexU1 : ∃ W0 : U1.Opens, IsAffineOpen W0 ∧ genericPoint U1 ∈ W0 := by
    obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, -⟩ :=
      U1.isBasis_affineOpens.exists_subset_of_mem_open
        (show genericPoint U1 ∈ (⊤ : U1.Opens) by simp) (⊤ : U1.Opens).is_open'
    exact ⟨W0, hW0, hxW0⟩
  obtain ⟨T0, hT0aff, hηT0⟩ := hexU1
  set U0 : Scheme.{u} := T0.toScheme with hU0def
  haveI : IsAffine U0 := hT0aff
  haveI : Nonempty U0 := ⟨⟨genericPoint U1, hηT0⟩⟩
  haveI : AlgebraicGeometry.IsIntegral U0 := isIntegral_of_isOpenImmersion T0.ι
  have hgenU0 : genericPoint U0 = ⟨genericPoint U1, hηT0⟩ :=
    (genericPoint_spec U0).eq (hgenOpens T0 hηT0)
  obtain ⟨R0, e0, he0⟩ := spaceRep_comp_schemeStackMap (aH.vcomp q.left) aV1 R T0.ι
  set A0w : Scheme.{u} := pullback fq T0.ι with hA0wdef
  set f0w : A0w ⟶ U0 := pullback.snd fq T0.ι with hf0wdef
  obtain ⟨π0, e0U, hπ0⟩ := helper R πqc T0.ι R0 e0 he0
  set π0w : EtalePresentation R0.space :=
    ⟨A0w, yoneda.map e0U.inv ≫ π0.a, π0.isEtaleAtlas.yoneda_map_comp e0U.inv⟩ with hπ0wdef
  have hf0w : π0w.a ≫ R0.toBase = yoneda.map f0w := by
    change (yoneda.map e0U.inv ≫ π0.a) ≫ R0.toBase = _
    rw [Category.assoc, hπ0, ← yoneda.map_comp]
    simp only [← Category.assoc, Iso.inv_hom_id, Category.id_comp, hf0wdef, hfqdef]
    rfl
  haveI : LocallyOfFiniteType f0w :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd fq T0.ι))
  haveI : QuasiCompact f0w := inferInstanceAs (QuasiCompact (pullback.snd fq T0.ι))
  -- A finite affine cover of A0w, giving an affine presentation over U0.
  have hex : ∀ x : A0w, ∃ A : A0w.Opens, IsAffineOpen A ∧ x ∈ A := by
    intro x
    obtain ⟨-, ⟨A, hA, rfl⟩, hxA, -⟩ :=
      A0w.isBasis_affineOpens.exists_subset_of_mem_open
        (show x ∈ (⊤ : A0w.Opens) by simp) (⊤ : A0w.Opens).is_open'
    exact ⟨A, hA, hxA⟩
  choose A hAaff hxA using hex
  haveI : CompactSpace A0w := by
    refine ⟨?_⟩
    have h := QuasiCompact.isCompact_preimage (f := f0w) (Set.univ) isOpen_univ isCompact_univ
    simpa using h
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun i : A0w => ((A i : A0w.Opens) : Set A0w)) (fun i => (A i).is_open')
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, hxA x⟩)
  set A' : Scheme.{u} := CategoryTheory.Limits.sigmaObj (fun i : t => (A i.1).toScheme) with hA'def
  set Φ : A' ⟶ A0w := CategoryTheory.Limits.Sigma.desc (fun i => (A i.1).ι) with hΦdef
  haveI : ∀ i : t, IsAffine ((A i.1).toScheme) := fun i => hAaff i.1
  haveI : IsAffine A' := by infer_instance
  haveI : Etale Φ := Stacks.AlgebraicGeometry.etale_sigmaDesc _ (fun i => by infer_instance)
  haveI : Surjective Φ := by
    constructor
    intro y
    have hy : y ∈ ⋃ i ∈ t, ((A i : A0w.Opens) : Set A0w) := ht (Set.mem_univ y)
    obtain ⟨i, hit, hyi⟩ := Set.mem_iUnion₂.mp hy
    refine ⟨CategoryTheory.Limits.Sigma.ι (fun i : t => (A i.1).toScheme) ⟨i, hit⟩ ⟨y, hyi⟩, ?_⟩
    rw [hΦdef]
    exact (Scheme.Hom.comp_apply _ _ _).symm.trans
      (congrArg (fun k => k ⟨y, hyi⟩)
        (CategoryTheory.Limits.Sigma.ι_comp_desc (fun i : t => (A i.1).ι) ⟨i, hit⟩))
  set π' : EtalePresentation R0.space :=
    ⟨A', yoneda.map Φ ≫ π0w.a, π0w.isEtaleAtlas.yoneda_map_comp Φ⟩ with hπ'def
  set f'0 : A' ⟶ U0 := Φ ≫ f0w with hf'0def
  have hf'0 : π'.a ≫ R0.toBase = yoneda.map f'0 := by
    change (yoneda.map Φ ≫ π0w.a) ≫ R0.toBase = _
    rw [Category.assoc, hf0w, ← yoneda.map_comp]
  haveI : LocallyOfFiniteType f'0 := by infer_instance
  haveI : QuasiSeparated f'0 := by infer_instance
  haveI : QuasiCompact f'0 := by infer_instance
  have hgf' : IsFinite (pullback.snd f'0 (U0.fromSpecResidueField (genericPoint U0))) := by
    haveI : IsFinite (pullback.snd fq (U1.fromSpecResidueField (genericPoint U1))) := hgf
    have hpoint : T0.ι (genericPoint U0) = genericPoint U1 := by
      rw [hgenU0]
      exact Scheme.Opens.ι_apply T0 ⟨genericPoint U1, hηT0⟩
    haveI : IsFinite (pullback.snd fq
        (U1.fromSpecResidueField (T0.ι (genericPoint U0)))) := by
      rw [hpoint]
      exact hgf
    have hgf0 : IsFinite (pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0))) := by
      have heq1 := pullbackLeftPullbackSndIso_hom_snd fq T0.ι
        (U0.fromSpecResidueField (genericPoint U0))
      have hfinSnd1 : IsFinite (pullback.snd fq
          (U0.fromSpecResidueField (genericPoint U0) ≫ T0.ι)) := by
        have heqF := (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField T0.ι
          (genericPoint U0)).symm
        rw [heqF]
        have heq2 : pullback.snd fq
            (Spec.map (T0.ι.residueFieldMap (genericPoint U0)) ≫
              U1.fromSpecResidueField (T0.ι (genericPoint U0))) =
            (pullbackLeftPullbackSndIso fq
              (U1.fromSpecResidueField (T0.ι (genericPoint U0)))
              (Spec.map (T0.ι.residueFieldMap (genericPoint U0)))).inv ≫
            pullback.snd (pullback.snd fq
              (U1.fromSpecResidueField (T0.ι (genericPoint U0))))
              (Spec.map (T0.ι.residueFieldMap (genericPoint U0))) := by
          rw [← pullbackLeftPullbackSndIso_hom_snd fq
            (U1.fromSpecResidueField (T0.ι (genericPoint U0)))
            (Spec.map (T0.ι.residueFieldMap (genericPoint U0))), ← Category.assoc,
            Iso.inv_hom_id, Category.id_comp]
        rw [heq2]
        infer_instance
      haveI : IsFinite (pullback.snd fq
          (U0.fromSpecResidueField (genericPoint U0) ≫ T0.ι)) := hfinSnd1
      show IsFinite (pullback.snd (pullback.snd fq T0.ι)
        (U0.fromSpecResidueField (genericPoint U0)))
      rw [← heq1]
      infer_instance
    haveI : IsFinite (pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0))) := hgf0
    have hpaste : IsPullback
        (pullback.fst Φ (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0))))
        (pullback.snd Φ (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0))) ≫
          pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0)))
        (Φ ≫ f0w) (U0.fromSpecResidueField (genericPoint U0)) :=
      (IsPullback.of_hasPullback Φ _).paste_vert (IsPullback.of_hasPullback f0w _)
    have heq3 : pullback.snd (Φ ≫ f0w) (U0.fromSpecResidueField (genericPoint U0)) =
        hpaste.isoPullback.inv ≫
          (pullback.snd Φ (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0))) ≫
            pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0))) := by
      calc pullback.snd (Φ ≫ f0w) (U0.fromSpecResidueField (genericPoint U0))
          = hpaste.isoPullback.inv ≫
              (hpaste.isoPullback.hom ≫
                pullback.snd (Φ ≫ f0w) (U0.fromSpecResidueField (genericPoint U0))) := by
            rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
        _ = hpaste.isoPullback.inv ≫
              (pullback.snd Φ (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0))) ≫
                pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0))) := by
            rw [hpaste.isoPullback_hom_snd]
    haveI : IsAffine (pullback f0w (U0.fromSpecResidueField (genericPoint U0))) := by
      haveI : IsAffineHom (pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0))) := by
        infer_instance
      exact isAffine_of_isAffineHom
        (f := pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0)))
    haveI : IsAffine (pullback Φ
        (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0)))) :=
      IsAffine.of_isIso hpaste.isoPullback.hom
    haveI : IsLocallyArtinian (pullback f0w (U0.fromSpecResidueField (genericPoint U0))) :=
      IsLocallyArtinian.of_locallyQuasiFinite
        (f := pullback.snd f0w (U0.fromSpecResidueField (genericPoint U0)))
    haveI : QuasiCompact (pullback.snd Φ
        (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0)))) := by infer_instance
    haveI : IsFinite (pullback.snd Φ
        (pullback.fst f0w (U0.fromSpecResidueField (genericPoint U0)))) :=
      IsFinite.of_locallyQuasiFinite _
    show IsFinite (pullback.snd (Φ ≫ f0w) (U0.fromSpecResidueField (genericPoint U0)))
    rw [heq3]
    infer_instance
  obtain ⟨Vn, hVnη, W, hWpts, hWVn, hfinW⟩ :=
    exists_finite_neighborhood_of_genericFiber_finite f'0 hgf'
  obtain ⟨V', hV'V, hV'η, hfinV', hpbV'⟩ :=
    exists_finite_neighborhood_preimage_finite f'0 hVnη hWpts hWVn hfinW
  have hexU0 : ∃ W0 : U0.Opens, IsAffineOpen W0 ∧ genericPoint U0 ∈ W0 ∧ W0 ≤ V' := by
    obtain ⟨-, ⟨W0, hW0, rfl⟩, hxW0, hW0V'⟩ :=
      U0.isBasis_affineOpens.exists_subset_of_mem_open hV'η V'.is_open'
    exact ⟨W0, hW0, hxW0, hW0V'⟩
  obtain ⟨U2o, hU2aff, hηU2, hU2V'⟩ := hexU0
  set U2 : Scheme.{u} := U2o.toScheme with hU2def
  set i2rel : U2 ⟶ U0 := U2o.ι with hi2reldef
  set i2 : U2 ⟶ U1 := i2rel ≫ T0.ι with hi2def
  haveI : Nonempty U2 := ⟨⟨genericPoint U0, hηU2⟩⟩
  haveI : AlgebraicGeometry.IsIntegral U2 := isIntegral_of_isOpenImmersion i2rel
  have haffU2 : IsAffine U2 := hU2aff
  have hgenU2 : genericPoint U2 = ⟨genericPoint U0, hηU2⟩ :=
    (genericPoint_spec U2).eq (hgenOpens U2o hηU2)
  have hgen : i2.base (genericPoint U2) = genericPoint U1 := by
    change i2 (genericPoint U2) = genericPoint U1
    rw [hgenU2]
    have hT0 : T0.ι (genericPoint U0) = genericPoint U1 := by
      rw [hgenU0]
      exact Scheme.Opens.ι_apply T0 ⟨genericPoint U1, hηT0⟩
    exact (Scheme.Hom.comp_apply i2rel T0.ι ⟨genericPoint U0, hηU2⟩).trans
      ((congrArg (fun q : U0 => T0.ι q) (Scheme.Opens.ι_apply U2o ⟨genericPoint U0, hηU2⟩)).trans
        hT0)
  have hi2open : IsOpenImmersion i2 := by infer_instance
  obtain ⟨Rc0, ec0, hec0⟩ := spaceRep_comp_schemeStackMap (aH.vcomp q.left)
    ((HodgeAtoms.schemeStackMap T0.ι).vcomp aV1) R0 i2rel
  obtain ⟨π2c, ecU, hπ2c⟩ := helper R0 π' i2rel Rc0 ec0 hec0
  have hpre' : yoneda.preimage (π'.a ≫ R0.toBase) = f'0 := by
    rw [hf'0, yoneda.preimage_map]
  have hfin2 : IsFinite (pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel) := by
    rw [hpre']
    haveI : IsFinite (pullback.snd f'0 V'.ι) := by
      have heqC : pullback.snd f'0 V'.ι =
          hpbV'.isoPullback.inv ≫ f'0.resLE V' (f'0 ⁻¹ᵁ V') le_rfl := by
        calc pullback.snd f'0 V'.ι
            = hpbV'.isoPullback.inv ≫
                (hpbV'.isoPullback.hom ≫ pullback.snd f'0 V'.ι) := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = hpbV'.isoPullback.inv ≫ f'0.resLE V' (f'0 ⁻¹ᵁ V') le_rfl := by
              rw [hpbV'.isoPullback_hom_snd]
      rw [heqC]
      haveI : IsFinite (f'0.resLE V' (f'0 ⁻¹ᵁ V') le_rfl) := hfinV'
      infer_instance
    haveI : IsFinite (pullback.snd (pullback.snd f'0 V'.ι) (V'.ι ⁻¹ᵁ U2o).ι) := by
      infer_instance
    have hfinMid : IsFinite (pullback.snd f'0 ((V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι)) := by
      have heqB := pullbackLeftPullbackSndIso_hom_snd f'0 V'.ι (V'.ι ⁻¹ᵁ U2o).ι
      have heqB' : pullback.snd f'0 ((V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι) =
          (pullbackLeftPullbackSndIso f'0 V'.ι (V'.ι ⁻¹ᵁ U2o).ι).inv ≫
            pullback.snd (pullback.snd f'0 V'.ι) (V'.ι ⁻¹ᵁ U2o).ι := by
        calc pullback.snd f'0 ((V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι)
            = (pullbackLeftPullbackSndIso f'0 V'.ι (V'.ι ⁻¹ᵁ U2o).ι).inv ≫
                ((pullbackLeftPullbackSndIso f'0 V'.ι (V'.ι ⁻¹ᵁ U2o).ι).hom ≫
                  pullback.snd f'0 ((V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι)) := by
              rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp]
          _ = (pullbackLeftPullbackSndIso f'0 V'.ι (V'.ι ⁻¹ᵁ U2o).ι).inv ≫
                pullback.snd (pullback.snd f'0 V'.ι) (V'.ι ⁻¹ᵁ U2o).ι := by
              rw [heqB]
      rw [heqB']
      infer_instance
    have hιeq : (V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι =
        ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ U2o.ι := by
      calc (V'.ι ⁻¹ᵁ U2o).ι ≫ V'.ι
          = (((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ U0.homOfLE hU2V') ≫ V'.ι := by
            rw [Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage_inv_homOfLE]
        _ = ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ (U0.homOfLE hU2V' ≫ V'.ι) :=
            Category.assoc _ _ _
        _ = ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ U2o.ι := by
            rw [Scheme.homOfLE_ι]
    have hfinMid2 : IsFinite (pullback.snd f'0 (((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ U2o.ι)) := by
      rw [← hιeq]
      exact hfinMid
    have heqA := pullbackLeftPullbackSndIso_hom_snd f'0 U2o.ι ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv
    haveI : IsFinite (pullback.snd (pullback.snd f'0 U2o.ι) ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv) := by
      rw [← heqA]
      haveI : IsFinite (pullback.snd f'0 (((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ U2o.ι)) := hfinMid2
      infer_instance
    have hfinComp : IsFinite (pullback.fst (pullback.snd f'0 U2o.ι)
        ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv ≫ pullback.snd f'0 U2o.ι) := by
      rw [pullback.condition]
      infer_instance
    show IsFinite (pullback.snd f'0 U2o.ι)
    exact (MorphismProperty.cancel_left_of_respectsIso (@IsFinite)
      (pullback.fst (pullback.snd f'0 U2o.ι) ((Stacks.AlgebraicGeometry.Scheme.Opens.isoPreimage V') hU2V').inv)
      (pullback.snd f'0 U2o.ι)).mp hfinComp
  have m2 : Pseudofunctor.StrongTrans.Modification ((HodgeAtoms.schemeStackMap i2).vcomp aV1)
      ((HodgeAtoms.schemeStackMap i2rel).vcomp
        ((HodgeAtoms.schemeStackMap T0.ι).vcomp aV1)) := by
    rw [hi2def, schemeStackMap_comp_eq i2rel T0.ι]
    exact (Pseudofunctor.StrongTrans.associator (HodgeAtoms.schemeStackMap i2rel)
      (HodgeAtoms.schemeStackMap T0.ι) aV1).hom.as
  obtain ⟨R2, ei2, htb2⟩ :=
    spaceRep_of_modification (fun T => V.W.toStack.isGroupoid T) m2 Rc0
  set π2 : EtalePresentation R2.space :=
    ⟨π2c.U, π2c.a ≫ ei2.inv, π2c.isEtaleAtlas.comp_iso ei2.symm⟩ with hπ2def
  have hπ2 : π2.a ≫ R2.toBase =
      yoneda.map (ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel) := by
    change (π2c.a ≫ ei2.inv) ≫ R2.toBase = _
    calc (π2c.a ≫ ei2.inv) ≫ R2.toBase
        = (π2c.a ≫ ei2.inv) ≫ (ei2.hom ≫ Rc0.toBase) :=
          congrArg (fun k => (π2c.a ≫ ei2.inv) ≫ k) htb2
      _ = ((π2c.a ≫ ei2.inv) ≫ ei2.hom) ≫ Rc0.toBase := (Category.assoc _ _ _).symm
      _ = (π2c.a ≫ (ei2.inv ≫ ei2.hom)) ≫ Rc0.toBase :=
          congrArg (· ≫ Rc0.toBase) (Category.assoc _ _ _)
      _ = π2c.a ≫ Rc0.toBase := by rw [Iso.inv_hom_id, Category.comp_id]
      _ = yoneda.map (ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel) :=
          hπ2c
  have hpre2 : yoneda.preimage (π2.a ≫ R2.toBase) =
      ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel := by
    rw [hπ2, yoneda.preimage_map]
  haveI : IsFinite (pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel) := hfin2
  haveI : IsFinite (ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel) := by
    infer_instance
  refine ⟨U2, inferInstance, haffU2, i2, (HodgeAtoms.schemeStackMap i2).vcomp aV1, R2,
    hi2open, inferInstance, hgen, rfl, ⟨π2, ?_⟩, ⟨π2, ?_⟩⟩
  · exact hpre2.symm ▸ inferInstanceAs
      (IsFinite (ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel))
  · exact hpre2.symm ▸ inferInstanceAs
      (QuasiSeparated (ecU.hom ≫ pullback.snd (yoneda.preimage (π'.a ≫ R0.toBase)) i2rel))

end HodgeAtoms.Stack
