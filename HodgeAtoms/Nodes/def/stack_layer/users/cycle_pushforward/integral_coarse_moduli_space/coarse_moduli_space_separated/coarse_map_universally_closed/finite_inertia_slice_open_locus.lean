module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.rel_trans
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The open locus of a test scheme `T` cut out by the saturated open `U` of the atlas
`a0`, surjective on point spaces and flat and locally of finite presentation on some
etale presentation: there is an open subscheme `U' → T`, and a map `S → T` factors
through `U'` exactly when every lift of the pulled-back point to `U0`, over every
`S' → S`, factors through `o`. -/
@[blueprint "finite_inertia_slice_open_locus"]
theorem finiteInertia_sliceOpenLocus (W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (ha0flat : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (U : Scheme.{u}) (o : U ⟶ U0) (ho : AlgebraicGeometry.IsOpenImmersion o)
    (hsat : ∀ (T : Scheme.{u}) (u₁ u₂ : T ⟶ U0),
      Nonempty ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₁)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
        (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u₂)).vcomp a0).app
          ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ U, w ≫ o = u₁) ↔ ∃ w : T ⟶ U, w ≫ o = u₂))
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W0) :
    ∃ (U' : Scheme.{u}) (ιU : U' ⟶ T), AlgebraicGeometry.IsOpenImmersion ιU ∧
      ∀ (S : Scheme.{u}) (g : S ⟶ T),
        (∃ f : S ⟶ U', f ≫ ιU = g) ↔
          ∀ (S' : Scheme.{u}) (g' : S' ⟶ S) (u : S' ⟶ U0),
            Nonempty
              (((W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
                  ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
                (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
                  ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
            ∃ w : S' ⟶ U, w ≫ o = u := by
  classical
  haveI := ho
  obtain ⟨hgF, hgG, hrep⟩ := (isRepresentableWith_iff a0).mp ha0flat
  obtain ⟨R, hR⟩ := hrep T t
  obtain ⟨π, hπ⟩ := (holdsViaSome_iff_exists R.toBase).mp hR
  set Q : Scheme.{u} := π.U with hQ
  set p : Q ⟶ T := yoneda.preimage (π.a ≫ R.toBase) with hpdef
  have hep : π.a ≫ R.toBase = yoneda.map p :=
    (yoneda.map_preimage (π.a ≫ R.toBase)).symm
  obtain ⟨hflat, hlfp⟩ := hπ
  haveI : AlgebraicGeometry.Flat p := hflat
  haveI : AlgebraicGeometry.LocallyOfFinitePresentation p := hlfp
  let qP : Q ⟶ U0 := yoneda.preimage (π.a ≫ R.toSource)
  have hqP_eq : π.a ≫ R.toSource = yoneda.map qP :=
    (yoneda.map_preimage (π.a ≫ R.toSource)).symm
  -- A `Q`-point gives an isomorphism in `W0` between the points of its two components.
  have hB : ∀ (L : Scheme.{u}) (h : L ⟶ Q),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h ≫ qP))).vcomp a0).app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L))) ≅
          ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (h ≫ p))))) := by
    intro L h
    let y : R.space.obj (op L) := π.a.app (op L) h
    have hyP : R.toSource.app (op L) y = h ≫ qP := by
      have h2 := congrArg (fun ν => ν.app (op L) h) hqP_eq
      simpa [y] using h2
    have hyT : R.toBase.app (op L) y = h ≫ p := by
      have h2 := congrArg (fun ν => ν.app (op L) h) hep
      simpa [y] using h2
    have hfsteq : (R.objOf y).fst = ULift.up (Discrete.mk (h ≫ qP)) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op L)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj U0) (op L) (R.objOf y).fst = _
      have hfst : (R.objOf y).fst =
          ((R.equiv (op L)).obj (ULift.up (Discrete.mk y))).fst := by rw [R.objOf_eq]
      rw [hfst, ← R.toSource_app, hyP]
      rfl
    have hsandeq : (R.objOf y).snd = ULift.up (Discrete.mk (h ≫ p)) := by
      apply (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L)).injective
      show Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op L) (R.objOf y).snd = _
      rw [← R.toBase_app, hyT]
      rfl
    refine ⟨?_⟩
    have hiso := (R.objOf y).iso
    rw [hfsteq, hsandeq] at hiso
    exact hiso
  -- Conversely, compatible `U0`- and `T`-points come from a `Q`-point after a surjective
  -- base change (the base change of the étale presentation).
  have hC : ∀ (L : Scheme.{u}) (u : L ⟶ U0) (v : L ⟶ T),
      Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map u)).vcomp a0).app
            ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 L))) ≅
          ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk v)))) →
      ∃ (W : Scheme.{u}) (σ : W ⟶ L), AlgebraicGeometry.Surjective σ ∧
        ∃ h : W ⟶ Q, h ≫ qP = σ ≫ u ∧ h ≫ p = σ ≫ v := by
    intro L u v ⟨θ⟩
    have θ' : ((a0.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk u)) ≅
        ((t.app ⟨op L⟩).toFunctor.obj (ULift.up (Discrete.mk v)))) := θ
    let c : Limits.CategoricalPullback (a0.app ⟨op L⟩).toFunctor (t.app ⟨op L⟩).toFunctor :=
      { fst := ULift.up (Discrete.mk u), snd := ULift.up (Discrete.mk v), iso := θ' }
    let y : R.space.obj (op L) := R.pointOf c
    obtain ⟨ec⟩ : Nonempty (R.objOf y ≅ c) := by
      apply R.pointOf_eq_iff.mp
      rw [R.pointOf_objOf]
    have hfstobj : (R.objOf y).fst = ULift.up (Discrete.mk u) := by
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom ec.hom.fst
    have hsndobj : (R.objOf y).snd = ULift.up (Discrete.mk v) := by
      apply ULift.ext
      apply Discrete.ext
      exact Discrete.eq_of_hom ec.hom.snd
    have hyP : R.toSource.app (op L) y = u := by
      rw [R.toSource_app, ← R.objOf_eq, hfstobj]
      rfl
    have hyT : R.toBase.app (op L) y = v := by
      rw [R.toBase_app, hsndobj]
      rfl
    -- The base change of the étale presentation along the point `y`.
    let g : yoneda.obj L ⟶ R.space := yonedaEquiv.symm y
    have hg_eq : yonedaEquiv g = y := Equiv.apply_symm_apply _ _
    have hgP : g ≫ R.toSource = yoneda.map u := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hg_eq]
      exact hyP
    have hgT : g ≫ R.toBase = yoneda.map v := by
      apply yonedaEquiv.injective
      rw [yonedaEquiv_comp, yonedaEquiv_yoneda_map, hg_eq]
      exact hyT
    let W : Scheme.{u} := π.isEtaleAtlas.relativelyRepresentable.pullback g
    let σ : W ⟶ L := π.isEtaleAtlas.relativelyRepresentable.snd g
    let h : W ⟶ Q := π.isEtaleAtlas.relativelyRepresentable.fst' g
    have hpb : IsPullback (yoneda.map h) (yoneda.map σ) π.a g :=
      π.isEtaleAtlas.relativelyRepresentable.isPullback' g
    refine ⟨W, σ, π.isEtaleAtlas.surjective_snd g, h, ?_, ?_⟩
    · apply yoneda.map_injective
      calc yoneda.map (h ≫ qP) = (yoneda.map h ≫ π.a) ≫ R.toSource := by
            rw [Functor.map_comp, ← hqP_eq, Category.assoc]
        _ = yoneda.map σ ≫ (g ≫ R.toSource) := by
            rw [hpb.w, Category.assoc]
        _ = yoneda.map (σ ≫ u) := by rw [hgP, Functor.map_comp]
    · apply yoneda.map_injective
      calc yoneda.map (h ≫ p) = (yoneda.map h ≫ π.a) ≫ R.toBase := by
            rw [Functor.map_comp, ← hep, Category.assoc]
        _ = yoneda.map σ ≫ (g ≫ R.toBase) := by
            rw [hpb.w, Category.assoc]
        _ = yoneda.map (σ ≫ v) := by rw [hgT, Functor.map_comp]
  -- The projection `p : Q ⟶ T` is surjective: a point of `T` gives a field point of `W0`,
  -- which lifts through `a0` by surjectivity on point spaces, and then through `hC` and
  -- the surjectivity of the base change `W ⟶ L`.
  have hpSurj : AlgebraicGeometry.Surjective p := by
    refine ⟨fun y => ?_⟩
    -- The field point of `W0` at `y`, and its lift to `U0` from point-space surjectivity.
    let c : Spec (T.residueField y) ⟶ T := T.fromSpecResidueField y
    let a_t : StackFieldPoint W0.toSchPseudofunctor :=
      ⟨Spec (T.residueField y), ⟨T.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (t.app ⟨op (Spec (T.residueField y))⟩).toFunctor.obj
          (ULift.up (Discrete.mk c))⟩
    let f0 := Classical.choose (stackPoints_map_continuous a0)
    have hf0 := (Classical.choose_spec (stackPoints_map_continuous a0)).2
    obtain ⟨Xpt, hXpt⟩ := ha0surj (Quot.mk _ a_t : StackPoints W0)
    obtain ⟨a_u, ha_u⟩ := StackPoints.exists_rep Xpt
    let a_a0 : StackFieldPoint W0.toSchPseudofunctor :=
      ⟨a_u.S, a_u.isSpecOfField,
        (a0.app ⟨op a_u.S⟩).toFunctor.obj a_u.x⟩
    have hquot : StackPoints.mk a_a0 = StackPoints.mk a_t := by
      have h1 : (f0 Xpt : StackPoints W0) = StackPoints.mk a_t := hXpt
      have h2 : StackPoints.mk a_a0 = (f0 Xpt : StackPoints W0) := by
        rw [← ha_u]
        exact (hf0 a_u).symm
      exact h2.trans h1
    -- Equality of stack points is witnessed over a single common field.
    have hcommon : ∀ {a b : StackFieldPoint W0.toSchPseudofunctor},
        Relation.EqvGen StackPoints.Rel a b →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (j : L ⟶ b.S),
          Nonempty ((W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj a.x ≅
            (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj b.x) := by
      intro a b hab
      induction hab with
      | rel a b hab => exact StackPoints.rel_iff.mp hab
      | refl a =>
          exact ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, ⟨Iso.refl _⟩⟩
      | symm a b hab ih =>
          obtain ⟨L, hL, i, j, ⟨e⟩⟩ := ih
          exact ⟨L, hL, j, i, ⟨e.symm⟩⟩
      | trans a b c hab hbc ih1 ih2 =>
          exact StackPoints.rel_trans ih1 ih2
    obtain ⟨L, hL, i, j, ⟨e⟩⟩ :=
      hcommon (StackPoints.mk_eq_mk.mp hquot)
    -- The point of the scheme stack `U0` underlying `a_u`, and its restriction to `L`.
    let u0 : a_u.S ⟶ U0 := a_u.x.down.as
    have hobjU : ((schemeStack U0).toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        a_u.x = ULift.up (Discrete.mk (i ≫ u0)) := by
      apply ULift.ext
      apply Discrete.ext
      show (yoneda.obj U0).map i.op u0 = i ≫ u0
      simp
    have hobjT : ((schemeStack T).toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk c)) = ULift.up (Discrete.mk (j ≫ c)) := by
      apply ULift.ext
      apply Discrete.ext
      show (yoneda.obj T).map j.op c = j ≫ c
      simp
    have e1 := a0.naturalityObjIso i.op.toLoc a_u.x
    rw [hobjU] at e1
    have e2 := t.naturalityObjIso j.op.toLoc (ULift.up (Discrete.mk c))
    rw [hobjT] at e2
    have e' : (W0.toSchPseudofunctor.map i.op.toLoc).toFunctor.obj
        ((a0.app ⟨op a_u.S⟩).toFunctor.obj a_u.x) ≅
        (W0.toSchPseudofunctor.map j.op.toLoc).toFunctor.obj
          ((t.app ⟨op (Spec (T.residueField y))⟩).toFunctor.obj
            (ULift.up (Discrete.mk c))) := e
    obtain ⟨Wσ, σ, hσ, hW, hhP, hhT⟩ :=
      hC L (i ≫ u0) (j ≫ c) ⟨e1 ≪≫ e' ≪≫ e2.symm⟩
    haveI : AlgebraicGeometry.Surjective σ := hσ
    -- A point of `L`, and a point of `Wσ` over it, mapping to `y` in `T`.
    obtain ⟨K, hK, ⟨eL⟩⟩ := hL
    letI : Field K := hK.toField
    obtain ⟨sK⟩ : Nonempty (Spec K) := inferInstance
    let ℓ0 : L := eL.inv sK
    obtain ⟨w, hw⟩ := AlgebraicGeometry.Surjective.surj (f := σ) ℓ0
    refine ⟨hW w, ?_⟩
    have h1 : p (hW w) = (j ≫ c) ℓ0 := by
      have h2 : (hW ≫ p) w = (σ ≫ (j ≫ c)) w := by rw [hhT]
      simp only [Scheme.Hom.comp_apply] at h2
      rw [hw] at h2
      exact h2
    rw [h1]
    show c (j ℓ0) = y
    exact T.fromSpecResidueField_apply y (j ℓ0)
  haveI : AlgebraicGeometry.Surjective p := hpSurj
  -- Pulling the `t`-point back along `g'` is the `t`-point of `g' ≫ g`.
  have hT : ∀ (S S' : Scheme.{u}) (g : S ⟶ T) (g' : S' ⟶ S),
      Nonempty
        (((W0.toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
            ((t.app ⟨op S⟩).toFunctor.obj (ULift.up (Discrete.mk g)))) ≅
          ((t.app ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (g' ≫ g))))) := by
    intro S S' g g'
    have hobj : (((schemeStack T).toSchPseudofunctor.map g'.op.toLoc).toFunctor.obj
        (ULift.up (Discrete.mk g))) = ULift.up (Discrete.mk (g' ≫ g)) := by
      apply ULift.ext
      apply Discrete.ext
      show ((yoneda.obj T).map g'.op g) = g' ≫ g
      simp
    have hnat := t.naturalityObjIso g'.op.toLoc (ULift.up (Discrete.mk g))
    rw [hobj] at hnat
    exact ⟨hnat.symm⟩
  -- The open `Q0 = Q ×_U0 U` of `Q`, and its image open `U'` in `T`.
  let Q0 : Scheme.{u} := Limits.pullback qP o
  let jQ : Q0 ⟶ Q := Limits.pullback.fst qP o
  let jV : Q0 ⟶ U := Limits.pullback.snd qP o
  have hj : jV ≫ o = jQ ≫ qP := by
    show Limits.pullback.snd qP o ≫ o = Limits.pullback.fst qP o ≫ qP
    exact Limits.pullback.condition.symm
  haveI : AlgebraicGeometry.IsOpenImmersion jQ := inferInstance
  let r : Q0 ⟶ T := jQ ≫ p
  have hrOpen : IsOpen (Set.range ⇑r) := r.isOpenMap.isOpen_range
  let Uo : T.Opens := ⟨Set.range ⇑r, hrOpen⟩
  let ιU : (Uo : Scheme.{u}) ⟶ T := Uo.ι
  have hιU : AlgebraicGeometry.IsOpenImmersion ιU := inferInstance
  let rU : Q0 ⟶ (Uo : Scheme.{u}) :=
    AlgebraicGeometry.IsOpenImmersion.lift ιU r (by
      have hιrange : Set.range ⇑ιU = Set.range ⇑r := Scheme.Opens.range_ι Uo
      exact hιrange.ge)
  have hrU : rU ≫ ιU = r := AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _
  have hrUsurj : AlgebraicGeometry.Surjective rU := by
    refine ⟨fun y => ?_⟩
    have hy : ιU y ∈ Set.range ⇑r := by
      have h2 : ιU y ∈ (Uo : Set T) := y.2
      exact h2
    obtain ⟨q0, hq0⟩ := hy
    refine ⟨q0, ?_⟩
    apply ιU.isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, hrU]
    exact hq0
  haveI : AlgebraicGeometry.Surjective rU := hrUsurj
  refine ⟨(Uo : Scheme.{u}), ιU, hιU, fun S g => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩ S' g' u ⟨θ⟩
    obtain ⟨htpull⟩ := hT S S' g g'
    obtain ⟨Wσ, σ, hσsurj, hSh, hhP, hhT⟩ :=
      hC S' u (g' ≫ g) ⟨θ.symm ≪≫ htpull⟩
    haveI : AlgebraicGeometry.Surjective σ := hσsurj
    let PB : Scheme.{u} := Limits.pullback rU (σ ≫ g' ≫ f)
    let πQ0 : PB ⟶ Q0 := Limits.pullback.fst rU (σ ≫ g' ≫ f)
    let πW : PB ⟶ Wσ := Limits.pullback.snd rU (σ ≫ g' ≫ f)
    have hπcond : πQ0 ≫ rU = πW ≫ (σ ≫ g' ≫ f) := Limits.pullback.condition
    haveI : AlgebraicGeometry.Surjective πW := inferInstance
    let τ : PB ⟶ S' := πW ≫ σ
    haveI : AlgebraicGeometry.Surjective τ := inferInstance
    let h2 : PB ⟶ Q := πQ0 ≫ jQ
    have hu2fac : ∃ w : PB ⟶ U, w ≫ o = h2 ≫ qP :=
      ⟨πQ0 ≫ jV, by simp only [h2, Category.assoc, hj]⟩
    have hp_eq : h2 ≫ p = τ ≫ (g' ≫ g) := by
      calc h2 ≫ p = πQ0 ≫ rU ≫ ιU := by rw [hrU]; rfl
        _ = πW ≫ (σ ≫ g' ≫ f) ≫ ιU := by simp only [← Category.assoc, hπcond]
        _ = πW ≫ σ ≫ (g' ≫ g) := by simp only [Category.assoc, hf]
        _ = τ ≫ (g' ≫ g) := rfl
    obtain ⟨iso_a⟩ := hB PB (πW ≫ hSh)
    obtain ⟨iso_b⟩ := hB PB h2
    have hiso : Nonempty
        ((((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (τ ≫ u))).vcomp a0).app
            ⟨op PB⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 PB))) ≅
          (((HodgeAtoms.Stack.ofPresheafHom (yoneda.map (h2 ≫ qP))).vcomp a0).app
            ⟨op PB⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 PB)))) := by
      refine ⟨?_⟩
      have eP : (πW ≫ hSh) ≫ qP = τ ≫ u := by
        rw [Category.assoc, hhP]; rfl
      have eT : (πW ≫ hSh) ≫ p = h2 ≫ p := by
        rw [hp_eq]
        show (πW ≫ hSh) ≫ p = (πW ≫ σ) ≫ (g' ≫ g)
        rw [Category.assoc, Category.assoc, hhT]
      rw [eP, eT] at iso_a
      exact iso_a ≪≫ iso_b.symm
    obtain ⟨wπ, hwπ⟩ := (hsat PB (τ ≫ u) (h2 ≫ qP) hiso).mpr hu2fac
    have hrange : Set.range ⇑(τ ≫ u) ⊆ Set.range ⇑o := by
      rintro _ ⟨x, rfl⟩
      refine ⟨wπ x, ?_⟩
      rw [← Scheme.Hom.comp_apply, hwπ]
    have hrangeu : Set.range ⇑u ⊆ Set.range ⇑o := by
      rintro _ ⟨s', rfl⟩
      obtain ⟨x, hx⟩ := AlgebraicGeometry.Surjective.surj (f := τ) s'
      have hux : u s' = (τ ≫ u) x := by rw [Scheme.Hom.comp_apply, hx]
      rw [hux]
      exact hrange ⟨x, rfl⟩
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift o u hrangeu,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩
  · intro hcond
    let PB : Scheme.{u} := Limits.pullback p g
    let πQ : PB ⟶ Q := Limits.pullback.fst p g
    let πS : PB ⟶ S := Limits.pullback.snd p g
    have hcondPB : πQ ≫ p = πS ≫ g := Limits.pullback.condition
    haveI : AlgebraicGeometry.Surjective πS := inferInstance
    obtain ⟨w, hw⟩ := hcond PB πS (πQ ≫ qP) (by
      obtain ⟨isoB⟩ := hB PB πQ
      obtain ⟨isoT⟩ := hT S PB g πS
      rw [hcondPB] at isoB
      exact ⟨isoT ≪≫ isoB.symm⟩)
    let l : PB ⟶ Q0 := Limits.pullback.lift πQ w hw.symm
    have hl : l ≫ jQ = πQ := Limits.pullback.lift_fst _ _ _
    have hrangeg : Set.range ⇑g ⊆ Set.range ⇑ιU := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨s, rfl⟩
      obtain ⟨x, hx⟩ := AlgebraicGeometry.Surjective.surj (f := πS) s
      have hmem : r (l x) ∈ Set.range ⇑r := ⟨l x, rfl⟩
      have heq : r (l x) = g s := by
        have h1 : (l ≫ jQ) x = πQ x := by rw [hl]
        have h2 : (πQ ≫ p) x = (πS ≫ g) x := by rw [hcondPB]
        simp only [Scheme.Hom.comp_apply] at h1 h2
        show p (jQ (l x)) = g s
        rw [h1, h2, hx]
      exact heq ▸ hmem
    exact ⟨AlgebraicGeometry.IsOpenImmersion.lift ιU g hrangeg,
      AlgebraicGeometry.IsOpenImmersion.lift_fac _ _ _⟩

end HodgeAtoms.Stack
