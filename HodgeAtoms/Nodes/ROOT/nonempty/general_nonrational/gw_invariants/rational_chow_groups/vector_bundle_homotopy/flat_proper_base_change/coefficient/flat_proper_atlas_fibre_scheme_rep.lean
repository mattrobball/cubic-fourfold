module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.proper_dm_stack_hom_is_proper_sep.relative_diagonal_test_isom_space_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.etale_local_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_separated_finite_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.finite_inertia_of_separated.finite_scheme_of_etale_local_finite_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.pullback_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_iso_presheaf
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Order
open CategoryTheory.Limits
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- Scheme representation of a fibre of a morphism from a scheme to a
separated Deligne--Mumford stack: the 2-fibre product of two schemes over
such a stack is represented by a scheme, because the diagonal of the stack
is representable by schemes (the separated Deligne--Mumford diagonal is a
closed immersion). Step of `flat_proper_atlas_generic_fibre_zero_dim`. -/
@[blueprint "flat_proper_atlas_fibre_scheme_rep"]
theorem flatProperAtlasFibreSchemeRep {K : Type u} [Field K]
    {X : StackOver (Spec (CommRingCat.of K))}
    (V : IntegralClosedSubstack X)
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (U : Scheme.{u})
    (f : StackInGroupoids.Hom (schemeStack U) V.W.toStack)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack) :
    ∃ (R : SpaceRep f rV) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
      (g : T ⟶ Spec (CommRingCat.of F)) (h : T ⟶ U),
      yoneda.map g = e.hom ≫ R.toBase ∧ yoneda.map h = e.hom ≫ R.toSource := by
  obtain ⟨hDM, hSep, -⟩ := hV
  -- The structure maps of `f` and `rV` to `Spec K`, their fibre product `W'`,
  -- and the two maps `a'`, `b'` to `V` over `W'`.
  let φ : U ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver X).str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))
  let ψ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver X).str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
      (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))
  let W' : Scheme.{u} := Limits.pullback φ ψ
  let pr1 : W' ⟶ U := Limits.pullback.fst φ ψ
  let pr2 : W' ⟶ Spec (CommRingCat.of F) := Limits.pullback.snd φ ψ
  let a' : StackInGroupoids.Hom (schemeStack W') V.W.toStack :=
    (schemeStackMap pr1).vcomp f
  let b' : StackInGroupoids.Hom (schemeStack W') V.W.toStack :=
    (schemeStackMap pr2).vcomp rV
  -- The structure map is invariant under isomorphism in a fibre.
  have hstrIso : ∀ {T : Scheme.{u}} {x y : (V.W.toStackOver X).X.toSchPseudofunctor.obj (.mk (op T))},
      (x ≅ y) → (V.W.toStackOver X).str x = (V.W.toStackOver X).str y := by
    intro T x y e
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((((V.W.toStackOver X).toBase.app (.mk (op T))).toFunctor).mapIso e).hom
  -- The structure map of a restricted object is the composite with the structure map.
  have hstrMap : ∀ {S T : Scheme.{u}} (u : T ⟶ S)
      (y : (V.W.toStackOver X).X.toSchPseudofunctor.obj (.mk (op S))),
      (V.W.toStackOver X).str ((((V.W.toStackOver X).X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y) = u ≫ (V.W.toStackOver X).str y := by
    intro S T u y
    have e := (Cat.Hom.toNatIso ((V.W.toStackOver X).toBase.naturality u.op.toLoc)).app y
    calc (V.W.toStackOver X).str ((((V.W.toStackOver X).X.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y)
        = pt (yoneda.obj (Spec (CommRingCat.of K)))
            ((((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor).map
              u.op.toLoc).toFunctor.obj (((V.W.toStackOver X).toBase.app (.mk (op S))).toFunctor.obj y)) :=
          hom_eq _ e.hom
      _ = (yoneda.obj (Spec (CommRingCat.of K))).map u.op
            (pt (yoneda.obj (Spec (CommRingCat.of K)))
              (((V.W.toStackOver X).toBase.app (.mk (op S))).toFunctor.obj y)) := pt_map _ u _
      _ = u ≫ (V.W.toStackOver X).str y := rfl
  -- The structure map of the value of `f` at `u` is `u ≫ φ`, and similarly for `rV`.
  have hstrF : ∀ {b : Scheme.{u}} (u : b ⟶ U),
      (V.W.toStackOver X).str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u)) = u ≫ φ := by
    intro b u
    have e := StacksBridge.appCompIso f u (𝟙 U)
    simp only [Category.comp_id] at e
    calc (V.W.toStackOver X).str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u))
        = (V.W.toStackOver X).str (((V.W.toStack.toSchPseudofunctor).map u.op.toLoc).toFunctor.obj
            ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))) := hstrIso e
      _ = u ≫ (V.W.toStackOver X).str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U))) :=
          hstrMap u _
      _ = u ≫ φ := rfl
  have hstrR : ∀ {b : Scheme.{u}} (s : b ⟶ Spec (CommRingCat.of F)),
      (V.W.toStackOver X).str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) = s ≫ ψ := by
    intro b s
    have e := StacksBridge.appCompIso rV s (𝟙 (Spec (CommRingCat.of F)))
    simp only [Category.comp_id] at e
    calc (V.W.toStackOver X).str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s))
        = (V.W.toStackOver X).str (((V.W.toStack.toSchPseudofunctor).map s.op.toLoc).toFunctor.obj
            ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))) := hstrIso e
      _ = s ≫ (V.W.toStackOver X).str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))) := hstrMap s _
      _ = s ≫ ψ := rfl
  -- An isomorphism in `V` between values of `f` and `rV` forces the structure maps to agree.
  have hS1 : ∀ {b : Scheme.{u}} (u : b ⟶ U) (s : b ⟶ Spec (CommRingCat.of F)),
      ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u) ≅
        (rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) → u ≫ φ = s ≫ ψ := by
    intro b u s i
    rw [← hstrF u, ← hstrR s]
    exact hstrIso i
  -- Values of the composites `a'`, `b'` at a map to `W'`.
  have hAobj : ∀ {b : Scheme.{u}} (t : b ⟶ W'),
      (a'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
        (f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr1)) := by
    intro b t
    have hst : ((schemeStackMap pr1).app (.mk (op b))).toFunctor.obj
        (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ pr1) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    exact congrArg (f.app (.mk (op b))).toFunctor.obj hst
  have hBobj : ∀ {b : Scheme.{u}} (t : b ⟶ W'),
      (b'.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj t) =
        (rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj (t ≫ pr2)) := by
    intro b t
    have hst : ((schemeStackMap pr2).app (.mk (op b))).toFunctor.obj
        (StacksBridge.mapObj t) = StacksBridge.mapObj (t ≫ pr2) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv
        (P := yoneda.obj (Spec (CommRingCat.of F))) (op b)).injective
      simp only [HodgeAtoms.schemeStackMap_def, StacksBridge.mapObj_eq]
      rfl
    exact congrArg (rV.app (.mk (op b))).toFunctor.obj hst
  -- `a'` and `b'` have the same structure map at the identity of `W'`.
  have hS2 : (V.W.toStackOver X).str ((a'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) =
      (V.W.toStackOver X).str ((b'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) := by
    calc (V.W.toStackOver X).str ((a'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W')))
        = (V.W.toStackOver X).str ((f.app (.mk (op W'))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 W' ≫ pr1))) := congrArg (V.W.toStackOver X).str (hAobj (𝟙 W'))
      _ = pr1 ≫ φ := by
          rw [Category.id_comp]
          exact hstrF pr1
      _ = pr2 ≫ ψ := Limits.pullback.condition
      _ = (V.W.toStackOver X).str ((rV.app (.mk (op W'))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 W' ≫ pr2))) := by
          rw [Category.id_comp]
          exact (hstrR pr2).symm
      _ = (V.W.toStackOver X).str ((b'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) :=
          congrArg (V.W.toStackOver X).str (hBobj (𝟙 W')).symm
  -- A representation of the self fibre product of `a'` and `b'`.
  have hrepa := scheme_to_DMStack_representable (X := V.W.toStack) hDM W' a'
  obtain ⟨-, -, hR0exists⟩ := hrepa
  obtain ⟨R0, -⟩ := hR0exists W' b'
  -- Separatedness of presheaf maps is stable under base change.
  have hsep_pullback : ∀ {E : Scheme.{u}} {F : SchemePresheaf.{u}}
      (q : F ⟶ yoneda.obj E), IsSeparatedHom q → ∀ {V' : Scheme.{u}} (v : V' ⟶ E),
      IsSeparatedHom (Limits.pullback.snd q (yoneda.map v)) := by
    intro E F q hsep V' v
    have hk : IsPullback (Limits.pullback.fst q (yoneda.map v))
        (Limits.pullback.snd q (yoneda.map v)) q (yoneda.map v) :=
      IsPullback.of_hasPullback q (yoneda.map v)
    have hcart : IsPullback (Limits.pullback.fst q (yoneda.map v))
        (Limits.pullback.diagonal (Limits.pullback.snd q (yoneda.map v)))
        (Limits.pullback.diagonal q)
        (Limits.pullback.map _ _ _ _
          (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
          (yoneda.map v) hk.w.symm hk.w.symm) := by
      have e₁ : Limits.pullback.map _ _ _ _
            (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
            (yoneda.map v) hk.w.symm hk.w.symm ≫ Limits.pullback.fst _ _ =
          Limits.pullback.fst _ _ ≫
            Limits.pullback.fst q (yoneda.map v) := Limits.pullback.lift_fst _ _ _
      have e₂ : Limits.pullback.map _ _ _ _
            (Limits.pullback.fst q (yoneda.map v)) (Limits.pullback.fst q (yoneda.map v))
            (yoneda.map v) hk.w.symm hk.w.symm ≫ Limits.pullback.snd _ _ =
          Limits.pullback.snd _ _ ≫
            Limits.pullback.fst q (yoneda.map v) := Limits.pullback.lift_snd _ _ _
      refine ⟨⟨by apply Limits.pullback.hom_ext <;> simp [e₁, e₂]⟩,
        ⟨Limits.PullbackCone.IsLimit.mk _ (fun c => c.snd ≫ Limits.pullback.fst _ _) ?_ ?_ ?_⟩⟩
      · intro c
        simpa [e₁] using (c.condition =≫ Limits.pullback.fst _ _).symm
      · intro c
        have h₁ := c.condition =≫ Limits.pullback.fst _ _
        have h₂ := c.condition =≫ Limits.pullback.snd _ _
        simp [e₁, e₂] at h₁ h₂
        apply Limits.pullback.hom_ext
        · simp
        · simp only [Category.assoc, Limits.pullback.diagonal_snd, Category.comp_id]
          apply hk.hom_ext
          · rw [Category.assoc, Category.assoc, ← h₁, ← h₂]
          · simp [Limits.pullback.condition]
      · intro c l _ h₂
        rw [← h₂]
        simp
    rw [isSeparatedHom_iff]
    haveI : (MorphismProperty.presheaf
        @AlgebraicGeometry.IsClosedImmersion.{u}).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
        (P := @AlgebraicGeometry.IsClosedImmersion.{u})
    exact MorphismProperty.of_isPullback hcart ((isSeparatedHom_iff q).mp hsep)
  -- Step A: the relative isomorphism presheaf of `a'` and `b'` is represented by a
  -- scheme finite over `W'`.
  have hA : ∃ (Z : Scheme.{u}) (fZ : Z ⟶ W') (eZ : yoneda.obj Z ≅ R0.isomSpace),
      eZ.hom ≫ R0.isomToBase = yoneda.map fZ := by
    have hAlg : IsAlgebraicSpace R0.isomSpace := relativeDiagonalTest_isomSpace_algebraic R0
    have hProp : IsProperHom R0.isomToBase :=
      ((dmFiniteTypeProperStacks_isSeparated_iff (V.W.toStackOver X)).mp hSep).2 W' a' b' (by
        rw [StacksBridge.mapObj_eq] at hS2
        exact hS2) R0
    have hDM' : dmFiniteTypeProperStacks.IsDeligneMumfordStack V.W.toStack := hDM
    have hUnram := unramified_diagonal_of_dm V.W.toStack hDM' W' a' b' R0
    have hLoc := FiniteInertiaOfSeparated.etale_local_finite_presentation
      hAlg R0.isomToBase hProp hUnram
    obtain ⟨Z, fZ, eZ, -, hfZ⟩ :=
      FiniteInertiaOfSeparated.finite_scheme_of_etale_local_finite_scheme hAlg R0.isomToBase
        (fun e => by
          obtain ⟨V, v, hVaff, hvet, herange, hfin⟩ := hLoc e
          refine ⟨V, v, hVaff, hvet, herange, ?_⟩
          haveI : IsAffine V := hVaff
          have hGV : IsAlgebraicSpace
              (Limits.pullback R0.isomToBase (yoneda.map v)) :=
            pullback_is_algebraic_space hAlg (IsAlgebraicSpace.yoneda_obj W')
              R0.isomToBase V (yoneda.map v)
          have hSepV : IsSeparatedHom
              (Limits.pullback.snd R0.isomToBase (yoneda.map v)) :=
            hsep_pullback R0.isomToBase hProp.1 v
          exact FiniteInertiaOfSeparated.finite_scheme_of_separated_finite_presentation
            hGV _ hSepV hfin)
    exact ⟨Z, fZ, eZ, hfZ⟩
  -- Step B: the representing space of `R` is the pointwise isomorphism presheaf
  -- of `a'` and `b'`, compatibly with the projections.
  obtain ⟨R, isoB, hBbase, hBsource⟩ :=
    @flatProperAtlasFibreIsoPresheaf _ (V.W.toStackOver X) hDM U f _ rV
  obtain ⟨Z, fZ, eZ, hfZ⟩ := hA
  obtain ⟨isoPW, hisoPW1, -⟩ := StacksBridge.isomSpace_iso_isomPointwise R0
  have hisoPWcompat : isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b' =
      R0.isomToBase := by
    ext b s
    obtain ⟨i, hi⟩ := hisoPW1 b s
    show (StacksBridge.isomPointwiseToBase a' b').app b (isoPW.hom.app b s) =
      R0.isomToBase.app b s
    rw [hi]
    exact StacksBridge.isomPointwiseToBase_app a' b' b _
  refine ⟨R, Z, eZ ≪≫ isoPW ≪≫ isoB.symm, fZ ≫ pr2, fZ ≫ pr1, ?_, ?_⟩
  · calc yoneda.map (fZ ≫ pr2) = yoneda.map fZ ≫ yoneda.map pr2 := yoneda.map_comp _ _
      _ = (eZ.hom ≫ R0.isomToBase) ≫ yoneda.map pr2 := by rw [hfZ]
      _ = eZ.hom ≫ (isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫
            yoneda.map pr2 := by
          rw [hisoPWcompat]
          simp only [Category.assoc]
      _ = eZ.hom ≫ isoPW.hom ≫ (isoB.inv ≫ R.toBase) :=
          (show eZ.hom ≫ (isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫
              yoneda.map pr2 =
            eZ.hom ≫ isoPW.hom ≫
              (StacksBridge.isomPointwiseToBase a' b' ≫ yoneda.map pr2) from by
            simp only [Category.assoc]).trans
            (congrArg (fun q => eZ.hom ≫ isoPW.hom ≫ q) hBbase).symm
      _ = (eZ ≪≫ isoPW ≪≫ isoB.symm).hom ≫ R.toBase := by
          show eZ.hom ≫ isoPW.hom ≫ (isoB.inv ≫ R.toBase) =
            (eZ.hom ≫ isoPW.hom ≫ isoB.inv) ≫ R.toBase
          rw [← Category.assoc eZ.hom isoPW.hom (isoB.inv ≫ R.toBase),
            ← Category.assoc (eZ.hom ≫ isoPW.hom) isoB.inv R.toBase,
            ← Category.assoc eZ.hom isoPW.hom isoB.inv]
  · calc yoneda.map (fZ ≫ pr1) = yoneda.map fZ ≫ yoneda.map pr1 := yoneda.map_comp _ _
      _ = (eZ.hom ≫ R0.isomToBase) ≫ yoneda.map pr1 := by rw [hfZ]
      _ = eZ.hom ≫ (isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫
            yoneda.map pr1 := by
          rw [hisoPWcompat]
          simp only [Category.assoc]
      _ = eZ.hom ≫ isoPW.hom ≫ (isoB.inv ≫ R.toSource) :=
          (show eZ.hom ≫ (isoPW.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫
              yoneda.map pr1 =
            eZ.hom ≫ isoPW.hom ≫
              (StacksBridge.isomPointwiseToBase a' b' ≫ yoneda.map pr1) from by
            simp only [Category.assoc]).trans
            (congrArg (fun q => eZ.hom ≫ isoPW.hom ≫ q) hBsource).symm
      _ = (eZ ≪≫ isoPW ≪≫ isoB.symm).hom ≫ R.toSource := by
          show eZ.hom ≫ isoPW.hom ≫ (isoB.inv ≫ R.toSource) =
            (eZ.hom ≫ isoPW.hom ≫ isoB.inv) ≫ R.toSource
          rw [← Category.assoc eZ.hom isoPW.hom (isoB.inv ≫ R.toSource),
            ← Category.assoc (eZ.hom ≫ isoPW.hom) isoB.inv R.toSource,
            ← Category.assoc eZ.hom isoPW.hom isoB.inv]

end HodgeAtoms.Stack
