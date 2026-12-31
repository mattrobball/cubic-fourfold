module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.def.stack_layer.representation_source_projection
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.Topology.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition_child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.flat_proper_atlas_fibre_iso_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_restrict
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover_isom_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry Order
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Stack.IntegralSubstack

attribute [local instance] CategoryTheory.uliftCategory

namespace HodgeAtoms.Stack

universe u

/-- The map from a representing scheme for a fibre over a separated
finite-type Deligne--Mumford stack to the product of the atlas scheme and
the field spectrum over `Spec K` is formally unramified and locally of
finite type: it is the base change of the diagonal of the target (the
relative isomorphism presheaf) along the pair given by the atlas composite
and the field point, and the diagonal of a Deligne--Mumford stack is
unramified. No assertion is made about the composite source projection
`h : T ⟶ U`, whose second factor (the field spectrum over `Spec K`) need
not be unramified or of finite type. Step of
`flat_proper_atlas_fibre_zero_dim_of_generic`. -/
@[blueprint "flat_proper_atlas_fibre_source_unramified"]
theorem flatProperAtlasFibreSourceUnramified {K : Type u} [Field K]
    {S X : StackOver (Spec (CommRingCat.of K))}
    (W : IntegralClosedSubstack S) (V : IntegralClosedSubstack X)
    (q : StackOver.Hom (W.W.toStackOver S) (V.W.toStackOver X))
    (hV : IsDeligneMumford (V.W.toStackOver X).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (V.W.toStackOver X) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (V.W.toStackOver X))
    (F : Type u) [Field F]
    (rV : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F))) V.W.toStack)
    (U : Scheme.{u})
    (aU : StackInGroupoids.Hom (schemeStack U) W.W.toStack)
    (haU : IsRepresentableWith (HoldsViaSome @Etale) aU)
    (R : SpaceRep (aU.vcomp q.left) rV) (T : Scheme.{u})
    (e : yoneda.obj T ≅ R.space) (h : T ⟶ U)
    (hh : yoneda.map h = e.hom ≫ R.toSource) :
    ∃ g : T ⟶ Limits.pullback
        ((W.W.toStackOver S).str ((aU.app (.mk (op U))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)))
        ((V.W.toStackOver X).str
          ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
            (show ULift.{u + 1}
                (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F))) from
              ⟨⟨𝟙 (Spec (CommRingCat.of F))⟩⟩))),
      g ≫ Limits.pullback.fst _ _ = h ∧
      g ≫ Limits.pullback.snd _ _ = yoneda.preimage (e.hom ≫ R.toBase) ∧
      FormallyUnramified g ∧ LocallyOfFiniteType g := by
  classical
  obtain ⟨hDM, -, -⟩ := hV
  -- The composite of the atlas with `q`, its structure map `φ` to `Spec K`,
  -- and the structure map `ψ` of `rV`.
  let f : StackInGroupoids.Hom (schemeStack U) V.W.toStack := aU.vcomp q.left
  let φ : U ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver X).str ((f.app (.mk (op U))).toFunctor.obj (StacksBridge.mapObj (𝟙 U)))
  let ψ : Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver X).str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
      (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F)))))
  have hφA : φ = (W.W.toStackOver S).str ((aU.app (.mk (op U))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩)) := by
    show (V.W.toStackOver X).str (((aU.vcomp q.left).app (.mk (op U))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 U))) = _
    rw [StacksBridge.mapObj_eq]
    exact StackOver.Hom.str_app q U _
  have hψB : ψ = (V.W.toStackOver X).str
      ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
        (show ULift.{u + 1}
            (Discrete (Spec (CommRingCat.of F) ⟶ Spec (CommRingCat.of F))) from
          ⟨⟨𝟙 (Spec (CommRingCat.of F))⟩⟩)) := by
    show (V.W.toStackOver X).str ((rV.app (.mk (op (Spec (CommRingCat.of F))))).toFunctor.obj
        (StacksBridge.mapObj (𝟙 (Spec (CommRingCat.of F))))) = _
    rw [StacksBridge.mapObj_eq]
  rw [← hφA, ← hψB]
  -- The relative product `W' = U ×_{Spec K} Spec F` and the two maps to `V`.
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
  -- Components of points of `R` under its representing equivalence.
  have hobjOfFst : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b),
      (R.objOf x).fst = StacksBridge.mapObj (R.toSource.app b x) := by
    intro b x
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U) b).injective
    rw [StacksBridge.mapObj_eq, R.objOf_eq]
    exact (R.toSource_app b x).symm
  have hobjOfSnd : ∀ {b : Schemeᵒᵖ} (x : R.space.obj b),
      (R.objOf x).snd = StacksBridge.mapObj (R.toBase.app b x) := by
    intro b x
    apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj (Spec (CommRingCat.of F))) b).injective
    rw [StacksBridge.mapObj_eq]
    exact (R.toBase_app b x).symm
  -- The second projection of `T` and the morphism `g : T ⟶ W'`.
  let second : T ⟶ Spec (CommRingCat.of F) := yoneda.preimage (e.hom ≫ R.toBase)
  have hcompat : h ≫ φ = second ≫ ψ := by
    apply yoneda.map_injective
    ext b x
    have hxS : x ≫ h = R.toSource.app b (e.hom.app b x) :=
      ConcreteCategory.congr_hom
        (congrArg (fun η : yoneda.obj T ⟶ yoneda.obj U => η.app b) hh) x
    have hxB : x ≫ second = R.toBase.app b (e.hom.app b x) := by
      have hmap : yoneda.map second = e.hom ≫ R.toBase := yoneda.map_preimage _
      exact ConcreteCategory.congr_hom
        (congrArg (fun η : yoneda.obj T ⟶ yoneda.obj (Spec (CommRingCat.of F)) =>
          η.app b) hmap) x
    rw [yoneda.map_comp, yoneda.map_comp]
    show (x ≫ h) ≫ φ = (x ≫ second) ≫ ψ
    rw [hxS, hxB]
    exact hS1 _ _ ((eqToIso (congrArg (f.app ⟨b⟩).toFunctor.obj
        (hobjOfFst (e.hom.app b x))).symm ≪≫
      (R.objOf (e.hom.app b x)).iso ≪≫
      eqToIso (congrArg (rV.app ⟨b⟩).toFunctor.obj (hobjOfSnd (e.hom.app b x)))))
  let g : T ⟶ W' := Limits.pullback.lift h second hcompat
  have hg1 : g ≫ Limits.pullback.fst φ ψ = h := Limits.pullback.lift_fst _ _ _
  have hg2 : g ≫ Limits.pullback.snd φ ψ = second := Limits.pullback.lift_snd _ _ _
  -- A representation of the self fibre product of `a'` and `b'`.
  have hrepa := scheme_to_DMStack_representable (X := V.W.toStack) hDM W' a'
  obtain ⟨-, -, hR0exists⟩ := hrepa
  obtain ⟨R0, -⟩ := hR0exists W' b'
  -- The étale presentation of the relative isomorphism presheaf from the
  -- unramified diagonal of the Deligne--Mumford stack `V`.
  have hDM' : dmFiniteTypeProperStacks.IsDeligneMumfordStack V.W.toStack := hDM
  obtain ⟨π, hFUπ, hLFTπ⟩ := unramified_diagonal_of_dm V.W.toStack hDM' W' a' b' R0
  -- The representing space of `R` is the pointwise isomorphism presheaf of `a'`, `b'`.
  obtain ⟨Rsib, isoB, hBbase, hBsource⟩ :=
    @flatProperAtlasFibreIsoPresheaf _
      ⟨V.W.toStack, (V.W.toStackOver X).toBase⟩ hDM U f _ rV
  -- A canonical isomorphism between the two representations `R` and `Rsib`,
  -- compatible with both projections.
  obtain ⟨isoR, hisoRbase, hisoRsource⟩ :
      ∃ eR : R.space ≅ Rsib.space,
        eR.hom ≫ Rsib.toBase = R.toBase ∧ eR.hom ≫ Rsib.toSource = R.toSource := by
    let pointEquiv : ∀ b : Scheme.{u}ᵒᵖ,
        CategoryTheory.Equivalence
          ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).obj ⟨b⟩)
          ↑((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rsib.space).obj ⟨b⟩) := by
      intro b
      letI : (R.equiv b).IsEquivalence := R.isEquivalence b
      letI : (Rsib.equiv b).IsEquivalence := Rsib.isEquivalence b
      exact (R.equiv b).asEquivalence.trans (Rsib.equiv b).asEquivalence.symm
    let mk : ∀ {P : SchemePresheaf.{u}} {b : Scheme.{u}ᵒᵖ}, P.obj b →
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} P).obj ⟨b⟩ := fun x => (⟨⟨x⟩⟩ :
        ULift.{u + 1} (Discrete _))
    let componentEquiv (b : Scheme.{u}ᵒᵖ) : R.space.obj b ≃ Rsib.space.obj b := {
      toFun := fun x => pt Rsib.space ((pointEquiv b).functor.obj (mk x))
      invFun := fun y => pt R.space ((pointEquiv b).inverse.obj (mk y))
      left_inv := fun x => (hom_eq R.space ((pointEquiv b).unitIso.app (mk x)).hom).symm
      right_inv := fun y => hom_eq Rsib.space ((pointEquiv b).counitIso.app (mk y)).hom }
    have comparison {b b' : Scheme.{u}ᵒᵖ} (u : b ⟶ b') :
        (((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map u.toLoc).toFunctor ⋙
          (pointEquiv b').functor) ≅
          ((pointEquiv b).functor ⋙
            ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rsib.space).map
              u.toLoc).toFunctor) := by
      let X := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space).map
        u.toLoc).toFunctor
      let Y := ((CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} Rsib.space).map
        u.toLoc).toFunctor
      let Q := TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f rV u
      let A := R.equiv b
      let A' := R.equiv b'
      let B := Rsib.equiv b
      let B' := Rsib.equiv b'
      letI : B.IsEquivalence := Rsib.isEquivalence b
      letI : B'.IsEquivalence := Rsib.isEquivalence b'
      let leftTo : ((X ⋙ (pointEquiv b').functor) ⋙ B') ≅ (X ⋙ A') := by
        simp only [pointEquiv]
        exact Functor.isoWhiskerRight (Functor.associator X A' _).symm B' ≪≫
          Functor.associator (X ⋙ A') _ _ ≪≫
          Functor.isoWhiskerLeft (X ⋙ A') B'.asEquivalence.counitIso ≪≫
          Functor.rightUnitor (X ⋙ A')
      let rightTo : (((pointEquiv b).functor ⋙ Y) ⋙ B') ≅ (A ⋙ Q) := by
        simp only [pointEquiv]
        exact Functor.associator (A ⋙ _) Y B' ≪≫
          Functor.isoWhiskerLeft (A ⋙ _) (Rsib.naturality u) ≪≫
          Functor.associator A _ (B ⋙ Q) ≪≫
          Functor.isoWhiskerLeft A (Functor.associator _ B Q).symm ≪≫
          Functor.isoWhiskerLeft A (Functor.isoWhiskerRight B.asEquivalence.counitIso Q) ≪≫
          Functor.isoWhiskerLeft A (Functor.leftUnitor Q)
      exact Functor.fullyFaithfulCancelRight B' (leftTo ≪≫ R.naturality u ≪≫ rightTo.symm)
    let eR : R.space ≅ Rsib.space := NatIso.ofComponents
      (fun b => Equiv.toIso (componentEquiv b)) (by
        intro b b' u
        ext x
        change componentEquiv b' (R.space.map u x) = Rsib.space.map u (componentEquiv b x)
        exact hom_eq Rsib.space ((comparison u).app (mk x)).hom)
    refine ⟨eR, ?_, ?_⟩
    · ext b x
      change pt (yoneda.obj (Spec (CommRingCat.of F)))
          ((Rsib.equiv b).obj (mk (componentEquiv b x))).snd =
        pt (yoneda.obj (Spec (CommRingCat.of F))) ((R.equiv b).obj (mk x)).snd
      let B := Rsib.equiv b
      let BEquiv := @Functor.asEquivalence _ _ _ _ B (Rsib.isEquivalence b)
      exact hom_eq (yoneda.obj (Spec (CommRingCat.of F)))
        (BEquiv.counitIso.app ((R.equiv b).obj (mk x))).hom.snd
    · ext b x
      change pt (yoneda.obj U) ((Rsib.equiv b).obj (mk (componentEquiv b x))).fst =
        pt (yoneda.obj U) ((R.equiv b).obj (mk x)).fst
      let B := Rsib.equiv b
      let BEquiv := @Functor.asEquivalence _ _ _ _ B (Rsib.isEquivalence b)
      exact hom_eq (yoneda.obj U) (BEquiv.counitIso.app ((R.equiv b).obj (mk x))).hom.fst
  obtain ⟨isoPW, -, hisoPW2⟩ := StacksBridge.isomSpace_iso_isomPointwise R0
  have hisoPWcompat : isoPW.inv ≫ R0.isomToBase = StacksBridge.isomPointwiseToBase a' b' := by
    ext b s
    obtain ⟨p, i⟩ := s
    show R0.isomToBase.app b (isoPW.inv.app b (⟨p, i⟩ :
      (StacksBridge.isomPointwise a' b').obj b)) =
      (StacksBridge.isomPointwiseToBase a' b').app b (⟨p, i⟩ :
      (StacksBridge.isomPointwise a' b').obj b)
    rw [hisoPW2 b p i, StacksBridge.isomPointwiseToBase_app]
  -- The identification of `T` with the relative isomorphism presheaf over `W'`.
  let eT : yoneda.obj T ≅ R0.isomSpace := e ≪≫ isoR ≪≫ isoB ≪≫ isoPW.symm
  have hisoBbase' : isoB.hom ≫ StacksBridge.isomPointwiseToBase a' b' ≫
      yoneda.map pr2 = Rsib.toBase := by
    have hh2 := congrArg (fun η => isoB.hom ≫ η) hBbase
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hh2
    simp only [← Category.assoc]
    exact hh2.symm
  have hisoBsource' : isoB.hom ≫ StacksBridge.isomPointwiseToBase a' b' ≫
      yoneda.map pr1 = Rsib.toSource := by
    have hh2 := congrArg (fun η => isoB.hom ≫ η) hBsource
    simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hh2
    simp only [← Category.assoc]
    exact hh2.symm
  have heTbase : eT.hom ≫ R0.isomToBase = yoneda.map g := by
    have key1 : (eT.hom ≫ R0.isomToBase) ≫ yoneda.map pr1 =
        yoneda.map g ≫ yoneda.map pr1 := by
      calc (eT.hom ≫ R0.isomToBase) ≫ yoneda.map pr1
          = (e.hom ≫ isoR.hom ≫ isoB.hom ≫ isoPW.inv) ≫ R0.isomToBase ≫
              yoneda.map pr1 := rfl
        _ = e.hom ≫ isoR.hom ≫ isoB.hom ≫ (isoPW.inv ≫ R0.isomToBase) ≫
              yoneda.map pr1 := by aesop_cat
        _ = e.hom ≫ isoR.hom ≫ isoB.hom ≫ StacksBridge.isomPointwiseToBase a' b' ≫
              yoneda.map pr1 :=
            congrArg (fun q => e.hom ≫ isoR.hom ≫ isoB.hom ≫ q ≫ yoneda.map pr1)
              hisoPWcompat
        _ = e.hom ≫ isoR.hom ≫ Rsib.toSource := by
            simp only [hisoBsource']
        _ = e.hom ≫ R.toSource := by
            rw [hisoRsource]
        _ = yoneda.map h := hh.symm
        _ = yoneda.map g ≫ yoneda.map pr1 := by rw [← yoneda.map_comp, hg1]
    have key2 : (eT.hom ≫ R0.isomToBase) ≫ yoneda.map pr2 =
        yoneda.map g ≫ yoneda.map pr2 := by
      calc (eT.hom ≫ R0.isomToBase) ≫ yoneda.map pr2
          = (e.hom ≫ isoR.hom ≫ isoB.hom ≫ isoPW.inv) ≫ R0.isomToBase ≫
              yoneda.map pr2 := rfl
        _ = e.hom ≫ isoR.hom ≫ isoB.hom ≫ (isoPW.inv ≫ R0.isomToBase) ≫
              yoneda.map pr2 := by aesop_cat
        _ = e.hom ≫ isoR.hom ≫ isoB.hom ≫ StacksBridge.isomPointwiseToBase a' b' ≫
              yoneda.map pr2 :=
            congrArg (fun q => e.hom ≫ isoR.hom ≫ isoB.hom ≫ q ≫ yoneda.map pr2)
              hisoPWcompat
        _ = e.hom ≫ isoR.hom ≫ Rsib.toBase := by
            simp only [hisoBbase']
        _ = e.hom ≫ R.toBase := by
            rw [hisoRbase]
        _ = yoneda.map second := (yoneda.map_preimage _).symm
        _ = yoneda.map g ≫ yoneda.map pr2 := by rw [← yoneda.map_comp, hg2]
    have hpre : yoneda.preimage (eT.hom ≫ R0.isomToBase) = g := by
      apply Limits.pullback.hom_ext
      · apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage]
        exact key1
      · apply yoneda.map_injective
        rw [yoneda.map_comp, yoneda.map_comp, yoneda.map_preimage]
        exact key2
    calc eT.hom ≫ R0.isomToBase
        = yoneda.map (yoneda.preimage (eT.hom ≫ R0.isomToBase)) :=
          (yoneda.map_preimage _).symm
      _ = yoneda.map g := congrArg yoneda.map hpre
  -- The presentation scheme maps to `T` by an étale surjection over `W'`.
  let tmap : π.U ⟶ T := yoneda.preimage (π.a ≫ eT.inv)
  have htmap : yoneda.map tmap = π.a ≫ eT.inv := yoneda.map_preimage _
  have htEtaleSurj : Etale tmap ∧ Surjective tmap := by
    have hAtlas : TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas (yoneda.map tmap) := by
      rw [htmap]
      exact π.isEtaleAtlas.comp_iso eT.symm
    exact (TauCeti.AlgebraicGeometry.Spaces.etaleAtlas_yoneda_map_iff tmap).mp hAtlas
  have htcomp : tmap ≫ g = yoneda.preimage (π.a ≫ R0.isomToBase) := by
    apply yoneda.map_injective
    rw [yoneda.map_comp, htmap, yoneda.map_preimage, ← heTbase]
    rw [← Category.assoc (π.a ≫ eT.inv) eT.hom R0.isomToBase,
      Category.assoc π.a eT.inv eT.hom, Iso.inv_hom_id, Category.comp_id]
  have hLFTg : LocallyOfFiniteType g := by
    apply Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale tmap g
      htEtaleSurj.2 htEtaleSurj.1
    rw [htcomp]
    exact hLFTπ
  have hFUg : FormallyUnramified g := by
    haveI : Etale tmap := htEtaleSurj.1
    haveI : Surjective tmap := htEtaleSurj.2
    haveI : LocallyOfFiniteType g := hLFTg
    haveI : LocallyOfFiniteType (tmap ≫ g) := by
      rw [htcomp]
      exact hLFTπ
    haveI : FormallyUnramified (tmap ≫ g) := by
      rw [htcomp]
      exact hFUπ
    exact AlgebraicGeometry.FormallyUnramified.of_comp_surjective tmap g
  exact ⟨g, hg1, hg2, hFUg, hLFTg⟩

end HodgeAtoms.Stack
