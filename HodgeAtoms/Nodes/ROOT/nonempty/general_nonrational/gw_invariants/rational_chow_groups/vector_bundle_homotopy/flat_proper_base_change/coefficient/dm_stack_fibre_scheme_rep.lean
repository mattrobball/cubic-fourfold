module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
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
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.dm_stack_fibre_iso_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.separated_dm_isom_scheme_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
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
separated Deligne-Mumford stack over a field: the 2-fibre product of two
schemes over such a stack is represented by a scheme, because the diagonal
of the stack is representable by schemes and finite (the separated
Deligne-Mumford diagonal is unramified and proper). If the source scheme
is Noetherian, the representing scheme is quasi-compact, being finite over
the relative product of the source scheme and the field spectrum, which is
quasi-compact. Generalisation of `flat_proper_atlas_fibre_scheme_rep` from
an integral closed substack to the ambient stack. Step of
`stack_flat_proper_atlas_pullback_a_chart_pos`. -/
@[blueprint "dm_stack_fibre_scheme_rep"]
theorem dmStackFibreSchemeRep {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hDM : IsDeligneMumford Z.X)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack Z)
    (U : Scheme.{u}) (hU : IsNoetherian U)
    (f : StackInGroupoids.Hom (schemeStack U) Z.X)
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) Z.X) :
    ∃ (R : SpaceRep f rV) (T : Scheme.{u}) (e : yoneda.obj T ≅ R.space)
      (g : T ⟶ Spec (CommRingCat.of F)) (h : T ⟶ U),
      yoneda.map g = e.hom ≫ R.toBase ∧ yoneda.map h = e.hom ≫ R.toSource ∧
        CompactSpace T := by
  -- The structure maps of `f` and `rV` to `Spec K`, their fibre product `W'`,
  -- and the two maps `a'`, `b'` to `Z` over `W'`.
  let φ : U ⟶ Spec (CommRingCat.of K) :=
    Z.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))
  let ψ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K) :=
    Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
      (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))
  let W' : Scheme.{u} := Limits.pullback φ ψ
  let pr1 : W' ⟶ U := Limits.pullback.fst φ ψ
  let pr2 : W' ⟶ Spec (CommRingCat.of F) := Limits.pullback.snd φ ψ
  let a' : StackInGroupoids.Hom (schemeStack W') Z.X :=
    (schemeStackMap pr1).vcomp f
  let b' : StackInGroupoids.Hom (schemeStack W') Z.X :=
    (schemeStackMap pr2).vcomp rV
  -- The structure map is invariant under isomorphism in a fibre.
  have hstrIso : ∀ {T : Scheme.{u}} {x y : Z.X.toSchPseudofunctor.obj (.mk (op T))},
      (x ≅ y) → Z.str x = Z.str y := by
    intro T x y e
    exact hom_eq (yoneda.obj (Spec (CommRingCat.of K)))
      ((((Z).toBase.app (.mk (op T))).toFunctor).mapIso e).hom
  -- The structure map of a restricted object is the composite with the structure map.
  have hstrMap : ∀ {S T : Scheme.{u}} (u : T ⟶ S)
      (y : Z.X.toSchPseudofunctor.obj (.mk (op S))),
      Z.str ((((Z.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y) = u ≫ Z.str y := by
    intro S T u y
    have e := (Cat.Hom.toNatIso ((Z).toBase.naturality u.op.toLoc)).app y
    calc Z.str ((((Z.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj y)
        = pt (yoneda.obj (Spec (CommRingCat.of K)))
            ((((schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor).map
              u.op.toLoc).toFunctor.obj (((Z).toBase.app (.mk (op S))).toFunctor.obj y)) :=
          hom_eq _ e.hom
      _ = (yoneda.obj (Spec (CommRingCat.of K))).map u.op
            (pt (yoneda.obj (Spec (CommRingCat.of K)))
              ((((Z).toBase.app (.mk (op S))).toFunctor.obj y))) := pt_map _ u _
      _ = u ≫ Z.str y := rfl
  -- The structure map of the value of `f` at `u` is `u ≫ φ`, and similarly for `rV`.
  have hstrF : ∀ {b : Scheme.{u}} (u : b ⟶ U),
      Z.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u)) = u ≫ φ := by
    intro b u
    have e := StacksBridge.appCompIso f u (𝟙 U)
    simp only [Category.comp_id] at e
    calc Z.str ((f.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj u))
        = Z.str ((((Z.X).toSchPseudofunctor).map u.op.toLoc).toFunctor.obj
            ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))) := hstrIso e
      _ = u ≫ Z.str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U))) :=
          hstrMap u _
      _ = u ≫ φ := rfl
  have hstrR : ∀ {b : Scheme.{u}} (s : b ⟶ Spec (CommRingCat.of F)),
      Z.str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s)) = s ≫ ψ := by
    intro b s
    have e := StacksBridge.appCompIso rV s (𝟙 (Spec (CommRingCat.of F)))
    simp only [Category.comp_id] at e
    calc Z.str ((rV.app (.mk (op b))).toFunctor.obj (StacksBridge.mapObj s))
        = Z.str ((((Z.X).toSchPseudofunctor).map s.op.toLoc).toFunctor.obj
            ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
              (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))) := hstrIso e
      _ = s ≫ Z.str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))) := hstrMap s _
      _ = s ≫ ψ := rfl
  -- An isomorphism in `Z` between values of `f` and `rV` forces the structure maps to agree.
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
  have hS2 : Z.str ((a'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) =
      Z.str ((b'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) := by
    calc Z.str ((a'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W')))
        = Z.str ((f.app (.mk (op W'))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 W' ≫ pr1))) := congrArg Z.str (hAobj (𝟙 W'))
      _ = pr1 ≫ φ := by
          rw [Category.id_comp]
          exact hstrF pr1
      _ = pr2 ≫ ψ := Limits.pullback.condition
      _ = Z.str ((rV.app (.mk (op W'))).toFunctor.obj
            (StacksBridge.mapObj (𝟙 W' ≫ pr2))) := by
          rw [Category.id_comp]
          exact (hstrR pr2).symm
      _ = Z.str ((b'.app (.mk (op W'))).toFunctor.obj (StacksBridge.mapObj (𝟙 W'))) :=
          congrArg Z.str (hBobj (𝟙 W')).symm
  -- A representation of the self fibre product of `a'` and `b'`.
  have hrepa := scheme_to_DMStack_representable (X := Z.X) hDM W' a'
  obtain ⟨-, -, hR0exists⟩ := hrepa
  obtain ⟨R0, -⟩ := hR0exists W' b'
  -- Step A: the relative isomorphism presheaf of `a'` and `b'` is represented by a
  -- scheme finite over `W'`.
  obtain ⟨Zc, fZ, hfinZ, eZ, hfZ⟩ := exists_finite_isomScheme hDM hSep W' a' b' hS2
  -- Step B: the representing space of `R` is the pointwise isomorphism presheaf
  -- of `a'` and `b'`, compatibly with the projections.
  obtain ⟨R, isoB, hBbase, hBsource⟩ :=
    dmStackFibreIsoPresheaf hDM U f F rV
  haveI : IsNoetherian U := hU
  haveI : CompactSpace W' := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := pr1) Set.univ isOpen_univ
      isCompact_univ⟩
  haveI : IsFinite fZ := hfinZ
  have hCompact : CompactSpace Zc := ⟨by
    simpa using QuasiCompact.isCompact_preimage (f := fZ) Set.univ isOpen_univ
      isCompact_univ⟩
  refine ⟨R, Zc, eZ ≪≫ isoB.symm, fZ ≫ pr2, fZ ≫ pr1, ?_, ?_, hCompact⟩
  · calc yoneda.map (fZ ≫ pr2) = yoneda.map fZ ≫ yoneda.map pr2 := yoneda.map_comp _ _
      _ = (eZ.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫ yoneda.map pr2 := by rw [hfZ]
      _ = eZ.hom ≫ (isoB.inv ≫ R.toBase) :=
          (Category.assoc _ _ _).trans (congrArg (fun q => eZ.hom ≫ q) hBbase).symm
      _ = (eZ ≪≫ isoB.symm).hom ≫ R.toBase := by
          show eZ.hom ≫ (isoB.inv ≫ R.toBase) = (eZ.hom ≫ isoB.inv) ≫ R.toBase
          simp only [Category.assoc]
  · calc yoneda.map (fZ ≫ pr1) = yoneda.map fZ ≫ yoneda.map pr1 := yoneda.map_comp _ _
      _ = (eZ.hom ≫ StacksBridge.isomPointwiseToBase a' b') ≫ yoneda.map pr1 := by rw [hfZ]
      _ = eZ.hom ≫ (isoB.inv ≫ R.toSource) :=
          (Category.assoc _ _ _).trans (congrArg (fun q => eZ.hom ≫ q) hBsource).symm
      _ = (eZ ≪≫ isoB.symm).hom ≫ R.toSource := by
          show eZ.hom ≫ (isoB.inv ≫ R.toSource) = (eZ.hom ≫ isoB.inv) ≫ R.toSource
          simp only [Category.assoc]

end HodgeAtoms.Stack
