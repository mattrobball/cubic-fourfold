module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_dualizing_line_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_derived_flat_base_change_comparison
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change
public import HodgeAtoms.Nodes.«def».SchemeModuleDerivedPullbackComposition_public.derivedPullbackComp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalDirectImageBaseChange
import HodgeAtoms.Nodes.«def».SchemeDerivedStructureSheafUnit.api.derivedPullbackSquareStructureSheafIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedHomExtOfEtaleCover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.derivedHomOfEtaleCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.nodalTraceBijectiveOfEtaleCharts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceExists
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBijective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceIndependent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_trace_base_change_public.projectiveNodalTraceBaseChange

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SymmetricAlgebra (homogeneousSubmodule projToSpec)
open _root_.AlgebraicGeometry.Scheme.Modules (derivedPushforwardBaseChange derivedPullbackComp
  derivedStructureSheaf derivedPullbackStructureSheafIso pullback)

namespace HodgeAtoms

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] _root_.HodgeAtoms.nodalTracePullbackHasLeftDerivedFunctor

local notation "L[" f "]" => Functor.totalLeftDerived
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
local notation "α[" f "]" => Functor.totalLeftDerivedCounit
  (Functor.mapHomologicalComplex (Scheme.Modules.pullback f) (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q) DerivedCategory.Q (HomologicalComplex.quasiIso _ (ComplexShape.up ℤ))
set_option quotPrecheck false
local notation "R[" f "]" => Stacks.Duality.derivedPushforward f
local notation "OneTerm[" C "]" => CochainComplex.singleFunctor (Scheme.Modules C) (-1)
local notation "DualizingLine[" f "]" => schemeNodalDualizingLine (𝟙 _) f f (Category.comp_id f)
/-- `E[C, f]`: the direct image of the nodal line placed in degree `-1`. -/
local notation "E[" C ", " f "]" =>
  (R[f]).obj ((DerivedCategory.singleFunctor (Scheme.Modules C) (-1)).obj DualizingLine[f])
local notation "can[" g "]" => Iso.hom (derivedPullbackStructureSheafIso g)

local notation "Rel[" sq ", " g ", " τ ", " τ' "]" =>
  nodalDirectImageBaseChange sq ≫ τ' = (L[g]).map τ ≫ can[g]

/-- Composition of base changes of traces. -/
theorem nodalTraceBaseChange_trans
    (hcomp : ∀ {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
      {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''} [PrestableFamily f]
      [PrestableFamily f'] [PrestableFamily f''] (sq : IsPullback g' f' f g)
      (sq' : IsPullback h' f'' f' h),
      L[h].map (nodalDirectImageBaseChange sq) ≫ nodalDirectImageBaseChange sq' =
        (derivedPullbackComp h g).hom.app E[C, f] ≫
          nodalDirectImageBaseChange (sq'.paste_horiz sq))
    {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
    {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''} [PrestableFamily f]
    [PrestableFamily f'] [PrestableFamily f''] (sq : IsPullback g' f' f g)
    (sq' : IsPullback h' f'' f' h) {m : S'' ⟶ S} {k : C'' ⟶ C} (sq'' : IsPullback k f'' f m)
    (hm : h ≫ g = m) (hk : h' ≫ g' = k)
    (τ : E[C, f] ⟶ derivedStructureSheaf S) (τ' : E[C', f'] ⟶ derivedStructureSheaf S')
    (τ'' : E[C'', f''] ⟶ derivedStructureSheaf S'') (h₁ : Rel[sq, g, τ, τ']) :
    (Rel[sq', h, τ', τ''] → Rel[sq'', m, τ, τ'']) ∧
      (IsIso (nodalDirectImageBaseChange sq) → Rel[sq'', m, τ, τ''] → Rel[sq', h, τ', τ'']) := by
  subst hm hk
  have hc := hcomp sq sq'
  have hu := Scheme.Modules.derivedPullbackStructureSheafIso_comp h g
  have hn := (derivedPullbackComp h g).hom.naturality τ
  simp only [Functor.comp_map] at hn
  -- both relations, transported to the iterated pullback
  have key : L[h].map (nodalDirectImageBaseChange sq) ≫ L[h].map τ' ≫ can[h] =
      (derivedPullbackComp h g).hom.app E[C, f] ≫ L[h ≫ g].map τ ≫ can[h ≫ g] := by
    rw [← Category.assoc, ← Functor.map_comp, h₁, Functor.map_comp, Category.assoc,
      ← reassoc_of% hn, hu]
  refine ⟨fun h₂ => ?_, fun _ h₂ => ?_⟩
  · rw [← cancel_epi ((derivedPullbackComp h g).hom.app E[C, f]), ← key, ← h₂,
      ← Category.assoc, ← hc, Category.assoc]
  · rw [← cancel_epi (L[h].map (nodalDirectImageBaseChange sq)), key, ← h₂,
      ← Category.assoc, hc, Category.assoc]

/-- A trace on a family over an affine base which is normalized for some projective embedding. -/
def IsEmbeddedNodalTrace {R : CommRingCat.{u}} {C : Scheme.{u}} (f : C ⟶ Spec R)
    [PrestableFamily f] (τ : E[C, f] ⟶ derivedStructureSheaf (Spec R)) : Prop :=
  ∃ (c : ℕ) (i : C ⟶ Proj (homogeneousSubmodule R (ULift.{u} (Fin (c + 1 + 1)) → R))) (_ : IsClosedImmersion i)
    (hi : i ≫ projToSpec R (ULift.{u} (Fin (c + 1 + 1)) → R) = f),
    IsProjectiveNodalTrace c (Pi.basisFun R _) f i hi τ

/-- The family over an affine base has a projective embedding. -/
def HasNodalEmbedding {R : CommRingCat.{u}} {C : Scheme.{u}} (f : C ⟶ Spec R) : Prop :=
  ∃ (c : ℕ) (i : C ⟶ Proj (homogeneousSubmodule R (ULift.{u} (Fin (c + 1 + 1)) → R))), IsClosedImmersion i ∧
    i ≫ projToSpec R (ULift.{u} (Fin (c + 1 + 1)) → R) = f

/-- A closed embedding into a projective space over the base is a nodal embedding. -/
theorem HasNodalEmbedding.of_closedImmersion {R : CommRingCat.{u}} {C : Scheme.{u}}
    {f : C ⟶ Spec R} (c : ℕ) (i : C ⟶ Proj (homogeneousSubmodule R
      (ULift.{u} (Fin (c + 1 + 1)) → R))) (hi : IsClosedImmersion i)
    (hf : i ≫ projToSpec R (ULift.{u} (Fin (c + 1 + 1)) → R) = f) : HasNodalEmbedding f :=
  ⟨c, i, hi, hf⟩

theorem HasNodalEmbedding.exists_trace {R : CommRingCat.{u}} {C : Scheme.{u}} {f : C ⟶ Spec R}
    [PrestableFamily f] (h : HasNodalEmbedding f) :
    ∃ τ : E[C, f] ⟶ derivedStructureSheaf (Spec R), IsEmbeddedNodalTrace f τ := by
  obtain ⟨c, i, hi, hf⟩ := h
  obtain ⟨τ, hτ⟩ := exists_isProjectiveNodalTrace c (Pi.basisFun R _) f i hf
  exact ⟨τ, c, i, hi, hf, hτ⟩

theorem IsEmbeddedNodalTrace.unique {R : CommRingCat.{u}} {C : Scheme.{u}} {f : C ⟶ Spec R}
    [PrestableFamily f] {τ τ' : E[C, f] ⟶ derivedStructureSheaf (Spec R)}
    (h : IsEmbeddedNodalTrace f τ) (h' : IsEmbeddedNodalTrace f τ') : τ = τ' := by
  obtain ⟨c, i, hi, hf, hτ⟩ := h
  obtain ⟨c', i', hi', hf', hτ'⟩ := h'
  exact IsProjectiveNodalTrace.eq_of_embeddings c c' _ _ f i hf i' hf' τ τ' hτ hτ'

theorem HasNodalEmbedding.baseChange {R R' : CommRingCat.{u}} {C C' : Scheme.{u}}
    {f : C ⟶ Spec R} [PrestableFamily f] (h : HasNodalEmbedding f) {g : Spec R' ⟶ Spec R}
    {g' : C' ⟶ C} {f' : C' ⟶ Spec R'} (sq : IsPullback g' f' f g) : HasNodalEmbedding f' := by
  obtain ⟨c, i, hi, hf⟩ := h
  haveI : PrestableFamily f' := PrestableFamily.of_isPullback sq
  obtain ⟨i', hi', hf', -⟩ :=
    IsProjectiveNodalTrace.exists_baseChange c (Pi.basisFun R _) f i hf g g' f' sq
  exact ⟨c, i', hi', hf'⟩

theorem IsEmbeddedNodalTrace.baseChange {R R' : CommRingCat.{u}} {C C' : Scheme.{u}}
    {f : C ⟶ Spec R} [PrestableFamily f] {g : Spec R' ⟶ Spec R}
    {g' : C' ⟶ C} {f' : C' ⟶ Spec R'} [PrestableFamily f'] (sq : IsPullback g' f' f g)
    {τ : E[C, f] ⟶ derivedStructureSheaf (Spec R)}
    {τ' : E[C', f'] ⟶ derivedStructureSheaf (Spec R')} (hr : Rel[sq, g, τ, τ'])
    (h : IsEmbeddedNodalTrace f τ) : IsEmbeddedNodalTrace f' τ' := by
  obtain ⟨c, i, hi, hf, hτ⟩ := h
  obtain ⟨i', hi', hf', H⟩ :=
    IsProjectiveNodalTrace.exists_baseChange c (Pi.basisFun R _) f i hf g g' f' sq
  exact ⟨c, i', hi', hf', H τ τ' hr hτ⟩

/-- The trace restricts to the projectively normalized traces on all embedded affine charts. -/
def IsChartwiseNodalTrace {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
    (τ : E[C, f] ⟶ derivedStructureSheaf S) : Prop :=
  ∀ (R : CommRingCat.{u}) (C' : Scheme.{u}) (q : Spec R ⟶ S) (g' : C' ⟶ C) (f' : C' ⟶ Spec R)
    [PrestableFamily f'] (sq : IsPullback g' f' f q)
    (τ' : E[C', f'] ⟶ derivedStructureSheaf (Spec R)),
    HasNodalEmbedding f' → Rel[sq, q, τ, τ'] → IsEmbeddedNodalTrace f' τ'

/-- Assembly of the traces. -/
theorem exists_nodalTrace_of_baseChange
    (hiso : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
      {f' : C' ⟶ S'} [PrestableFamily f] [PrestableFamily f'] [CompactSpace S]
      [QuasiSeparatedSpace S] [CompactSpace S'] [QuasiSeparatedSpace S']
      (sq : IsPullback g' f' f g), IsIso (nodalDirectImageBaseChange sq))
    (hid : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f]
      (τ : E[C, f] ⟶ derivedStructureSheaf S), Rel[IsPullback.id_horiz f, 𝟙 S, τ, τ])
    (hcomp : ∀ {S C S' C' S'' C'' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
      {f' : C' ⟶ S'} {h : S'' ⟶ S'} {h' : C'' ⟶ C'} {f'' : C'' ⟶ S''} [PrestableFamily f]
      [PrestableFamily f'] [PrestableFamily f''] (sq : IsPullback g' f' f g)
      (sq' : IsPullback h' f'' f' h),
      L[h].map (nodalDirectImageBaseChange sq) ≫ nodalDirectImageBaseChange sq' =
        (derivedPullbackComp h g).hom.app E[C, f] ≫
          nodalDirectImageBaseChange (sq'.paste_horiz sq))
    (hamp : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
      [PrestableFamily f],
      ((DerivedCategory.homologyFunctor S.Modules 0).obj E[C, f]).IsQuasicoherent ∧
        (E[C, f]).IsLE 0)
    (hchart : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
      [PrestableFamily f] (s : S), ∃ (R : CommRingCat.{u}) (q : Spec R ⟶ S) (v : Spec R),
        Etale q ∧ q v = s ∧ HasNodalEmbedding (Limits.pullback.snd f q)) :
    ∃ tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
        E[C, f] ⟶ derivedStructureSheaf S,
      (∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
        [PrestableFamily f] (K : DerivedCategory C.Modules),
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor C.Modules i).obj K).IsQuasicoherent) →
        Function.Bijective (fun t : K ⟶
          (DerivedCategory.singleFunctor C.Modules (-1)).obj DualizingLine[f] =>
            R[f].map t ≫ tr f)) ∧
      (∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C} {f' : C' ⟶ S'}
        [PrestableFamily f] [PrestableFamily f'] [CompactSpace S] [QuasiSeparatedSpace S]
        [CompactSpace S'] [QuasiSeparatedSpace S'] (sq : IsPullback g' f' f g),
        Rel[sq, g, tr f, tr f']) ∧
      (∀ {R M : Type u} [CommRing R] [AddCommGroup M] [Module R M] (c : ℕ)
        (basis : Module.Basis (ULift.{u} (Fin (c + 1 + 1))) R M)
        {C : Scheme.{u}} (f : C ⟶ Spec (CommRingCat.of R)) [PrestableFamily f]
        (i : C ⟶ Proj (homogeneousSubmodule R M)) [IsClosedImmersion i]
        (hi : i ≫ projToSpec R M = f) (τ : E[C, f] ⟶ derivedStructureSheaf _),
        IsProjectiveNodalTrace c basis f i hi τ ↔ τ = tr f) := by
  classical
  -- the pulled-back trace exists
  have hex : ∀ {S C S' C' : Scheme.{u}} {f : C ⟶ S} {g : S' ⟶ S} {g' : C' ⟶ C}
      {f' : C' ⟶ S'} [PrestableFamily f] [PrestableFamily f'] [CompactSpace S]
      [QuasiSeparatedSpace S] [CompactSpace S'] [QuasiSeparatedSpace S']
      (sq : IsPullback g' f' f g) (τ : E[C, f] ⟶ derivedStructureSheaf S),
      ∃ τ' : E[C', f'] ⟶ derivedStructureSheaf S', Rel[sq, g, τ, τ'] := by
    intro S C S' C' f g g' f' _ _ _ _ _ _ sq τ
    haveI := hiso sq
    exact ⟨inv (nodalDirectImageBaseChange sq) ≫ L[g].map τ ≫ can[g], by simp⟩
  -- the glued trace of one family
  have hglue : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
      [PrestableFamily f], ∃ τ : E[C, f] ⟶ derivedStructureSheaf S,
        IsChartwiseNodalTrace f τ := by
    intro S C f _ _ _
    have hP : ∀ {R : CommRingCat.{u}} (q : Spec R ⟶ S),
        PrestableFamily (Limits.pullback.snd f q) := fun q =>
      PrestableFamily.of_isPullback (IsPullback.of_hasPullback f q)
    -- comparison of the canonical squares
    have hsq : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S),
        ∃ (k : Limits.pullback f (r ≫ q) ⟶ Limits.pullback f q)
          (_ : IsPullback k (Limits.pullback.snd f (r ≫ q)) (Limits.pullback.snd f q) r),
          k ≫ Limits.pullback.fst f q = Limits.pullback.fst f (r ≫ q) := by
      intro R R' r q
      let k : Limits.pullback f (r ≫ q) ⟶ Limits.pullback f q :=
        Limits.pullback.lift (Limits.pullback.fst f (r ≫ q))
          (Limits.pullback.snd f (r ≫ q) ≫ r) (by
            rw [Limits.pullback.condition, Category.assoc])
      have hk : k ≫ Limits.pullback.fst f q = Limits.pullback.fst f (r ≫ q) :=
        Limits.pullback.lift_fst _ _ _
      refine ⟨k, IsPullback.of_right (h₁₂ := Limits.pullback.fst f q) (h₂₂ := q) (v₁₃ := f) ?_
        (Limits.pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f q), hk⟩
      rw [hk]
      exact IsPullback.of_hasPullback f (r ≫ q)
    let P : ∀ {R : CommRingCat.{u}}, (Spec R ⟶ S) → Prop := fun q =>
      HasNodalEmbedding (Limits.pullback.snd f q)
    have hPbc : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S),
        P q → P (r ≫ q) := fun r q h => by
      obtain ⟨k, sq, -⟩ := hsq r q
      exact HasNodalEmbedding.baseChange h sq
    choose t ht using fun (R : CommRingCat.{u}) (q : Spec R ⟶ S) (h : P q) =>
      HasNodalEmbedding.exists_trace h
    haveI : (E[C, f]).IsLE 0 := (hamp f).2
    have hglu : ∀ {R R' : CommRingCat.{u}} (r : Spec R' ⟶ Spec R) (q : Spec R ⟶ S) (h : P q),
        L[r].map (nodalDirectImageBaseChange (IsPullback.of_hasPullback f q) ≫ t R q h ≫
            (derivedPullbackStructureSheafIso q).inv) ≫
          (derivedPullbackComp r q).hom.app (derivedStructureSheaf S) =
        (derivedPullbackComp r q).hom.app E[C, f] ≫
          nodalDirectImageBaseChange (IsPullback.of_hasPullback f (r ≫ q)) ≫
            t R' (r ≫ q) (hPbc r q h) ≫ (derivedPullbackStructureSheafIso (r ≫ q)).inv := by
      intro R R' r q h
      obtain ⟨k, sq, hk⟩ := hsq r q
      obtain ⟨t', ht'⟩ := hex sq (t R q h)
      have e : t' = t R' (r ≫ q) (hPbc r q h) :=
        (IsEmbeddedNodalTrace.baseChange sq ht' (ht R q h)).unique (ht _ _ _)
      rw [e] at ht'
      have hc := hcomp (IsPullback.of_hasPullback f q) sq
      have hu := Scheme.Modules.derivedPullbackStructureSheafIso_comp r q
      have hgen : ∀ {k' : Limits.pullback f (r ≫ q) ⟶ C}
          (s₁ : IsPullback k' (Limits.pullback.snd f (r ≫ q)) f (r ≫ q))
          (s₂ : IsPullback (Limits.pullback.fst f (r ≫ q)) (Limits.pullback.snd f (r ≫ q)) f
            (r ≫ q)), k' = Limits.pullback.fst f (r ≫ q) →
          nodalDirectImageBaseChange s₁ = nodalDirectImageBaseChange s₂ := by
        intro k' s₁ s₂ e
        subst e
        rfl
      rw [hgen _ (IsPullback.of_hasPullback f (r ≫ q)) hk] at hc
      rw [← cancel_mono can[r ≫ q]]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp]
      have hi : L[r].map (derivedPullbackStructureSheafIso q).inv ≫ L[r].map can[q] = 𝟙 _ := by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      rw [hu, reassoc_of% hi, ← ht', reassoc_of% hc]
    obtain ⟨τ, hτ⟩ := exists_derivedHom_of_etale_charts E[C, f] (hamp f).1 P hPbc (hchart f)
      (fun {R} q h => nodalDirectImageBaseChange (IsPullback.of_hasPullback f q) ≫ t R q h ≫
        (derivedPullbackStructureSheafIso q).inv) hglu
    refine ⟨τ, ?_⟩
    intro R C' q g' f' _ sq τ' hE hr
    -- compare the given model with the canonical one
    let k : C' ⟶ Limits.pullback f q := Limits.pullback.lift g' f' sq.w
    have hk : k ≫ Limits.pullback.fst f q = g' := Limits.pullback.lift_fst _ _ _
    have hk' : k ≫ Limits.pullback.snd f q = f' := Limits.pullback.lift_snd _ _ _
    have sq₁ : IsPullback k f' (Limits.pullback.snd f q) (𝟙 (Spec R)) := by
      refine IsPullback.of_right (h₁₂ := Limits.pullback.fst f q) (h₂₂ := q) (v₁₃ := f) ?_
        (by rw [hk', Category.comp_id]) (IsPullback.of_hasPullback f q)
      rw [hk, Category.id_comp]
      exact sq
    have sq₂ : IsPullback (inv k (I := sq₁.isIso_fst_of_isIso)) (Limits.pullback.snd f q) f'
        (𝟙 (Spec R)) := by
      haveI : IsIso k := sq₁.isIso_fst_of_isIso
      exact IsPullback.of_horiz_isIso ⟨by rw [IsIso.inv_comp_eq, Category.comp_id, hk']⟩
    have hq : P q := HasNodalEmbedding.baseChange hE sq₂
    have h₁ : Rel[IsPullback.of_hasPullback f q, q, τ, t R q hq] := by
      rw [hτ q hq]
      simp
    exact IsEmbeddedNodalTrace.baseChange sq₁
      ((nodalTraceBaseChange_trans hcomp (IsPullback.of_hasPullback f q) sq₁ sq
        (Category.id_comp q) hk τ (t R q hq) τ' h₁).2 (hiso _) hr) (ht R q hq)
  let tr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [PrestableFamily f],
      E[C, f] ⟶ derivedStructureSheaf S := fun {S C} f _ =>
    if h : CompactSpace S ∧ QuasiSeparatedSpace S then
      haveI := h.1
      haveI := h.2
      (hglue f).choose
    else 0
  have htr : ∀ {S C : Scheme.{u}} (f : C ⟶ S) [CompactSpace S] [QuasiSeparatedSpace S]
      [PrestableFamily f], IsChartwiseNodalTrace f (tr f) := by
    intro S C f h₁ h₂ _
    have he : tr f = (hglue f).choose := dif_pos ⟨h₁, h₂⟩
    rw [he]
    exact (hglue f).choose_spec
  refine ⟨tr, ?_, ?_, ?_⟩
  · intro S C f _ _ _ K hK
    refine nodalTrace_bijective_of_etale_charts f (tr f) (fun s => ?_) K hK
    obtain ⟨R, q, v, hq, hv, hE⟩ := hchart f s
    haveI : PrestableFamily (Limits.pullback.snd f q) :=
      PrestableFamily.of_isPullback (IsPullback.of_hasPullback f q)
    obtain ⟨τ', hr⟩ := hex (IsPullback.of_hasPullback f q) (tr f)
    obtain ⟨c, i, hi, hf, hN⟩ := htr f _ _ q _ _ (IsPullback.of_hasPullback f q) τ' hE hr
    exact ⟨R, q, v, hq, hv, _, _, _, inferInstance, IsPullback.of_hasPullback f q, τ', hr,
      IsProjectiveNodalTrace.bijective c _ _ i hf τ' hN⟩
  · intro S C S' C' f g g' f' _ _ _ _ _ _ sq
    obtain ⟨τ', hr⟩ := hex sq (tr f)
    haveI : (E[C', f']).IsLE 0 := (hamp f').2
    show Rel[sq, g, tr f, tr f']
    suffices h : τ' = tr f' by rw [← h]; exact hr
    refine derivedHom_ext_of_etale_cover _ (hamp f').1 _ _ fun s => ?_
    obtain ⟨R, q, v, hq, hv, hE⟩ := hchart f' s
    refine ⟨R, q, v, hq, hv, ?_⟩
    haveI : PrestableFamily (Limits.pullback.snd f' q) :=
      PrestableFamily.of_isPullback (IsPullback.of_hasPullback f' q)
    have sq' := IsPullback.of_hasPullback f' q
    obtain ⟨t₁, h₁⟩ := hex sq' τ'
    obtain ⟨t₂, h₂⟩ := hex sq' (tr f')
    have n₁ := htr f _ _ (q ≫ g) _ _ (sq'.paste_horiz sq) t₁ hE
      ((nodalTraceBaseChange_trans hcomp sq sq' (sq'.paste_horiz sq) rfl rfl _ _ _ hr).1 h₁)
    have n₂ := htr f' _ _ q _ _ sq' t₂ hE h₂
    rw [← cancel_mono can[q], ← h₁, ← h₂, n₁.unique n₂]
  · intro R M _ _ _ c basis C f _ i _ hi τ
    have hE : HasNodalEmbedding (R := CommRingCat.of R) f := by
      obtain ⟨i', hi', hf', -⟩ := IsProjectiveNodalTrace.exists_baseChange c basis f i hi
        (𝟙 _) (𝟙 C) f (IsPullback.id_horiz f)
      exact ⟨c, i', hi', hf'⟩
    obtain ⟨c', i', hi', hf', hN⟩ := htr f _ _ (𝟙 _) _ _ (IsPullback.id_horiz f) (tr f) hE (hid f _)
    have hu : ∀ υ, IsProjectiveNodalTrace c basis f i hi υ → υ = tr f := fun υ hυ =>
      IsProjectiveNodalTrace.eq_of_embeddings c c' basis _ f i hi i' hf' υ (tr f) hυ hN
    refine ⟨hu τ, fun h => ?_⟩
    obtain ⟨υ, hυ⟩ := exists_isProjectiveNodalTrace c basis f i hi
    have h' : υ = τ := (hu υ hυ).trans h.symm
    exact h' ▸ hυ

end HodgeAtoms
