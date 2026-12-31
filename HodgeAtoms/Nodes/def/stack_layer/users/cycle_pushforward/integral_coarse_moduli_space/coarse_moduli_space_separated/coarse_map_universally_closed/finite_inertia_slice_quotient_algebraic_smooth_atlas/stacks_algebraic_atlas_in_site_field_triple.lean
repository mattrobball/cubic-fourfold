module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_algebraic_smooth_atlas.stacks_algebraic_atlas_in_site_field_triple_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.quasi_compact_toYoneda_id
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points

/-!
# Field sections of a representing space inject into triples

Step of `finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site`
(Stacks Project, Criteria for Algebraic Stacks, Theorem Tag 06DC (bootstrap)): a section of the
representing algebraic space `R` for `a0 ×_W0 h_V` over the spectrum of a field `K` is determined
by its two scheme components and by the point of the fixed atlas scheme of `R₀`, over a separably
closed field extension `Ksep` of `K`, representing the base change of the automorphism by which
its isomorphism differs from a fixed reference isomorphism with the same two components. The
atlas coordinate cannot in general be taken over `K` itself: an etale surjective atlas need not
be surjective on `K`-sections (e.g. `Spec F₄ ⟶ Spec F₂` has no `F₂`-point). Over the separably
closed `Ksep` the etale surjective base change of the atlas has a point, and equality over
`Ksep` recovers equality over `K` because restriction of sections of an algebraic space
along `Spec Ksep ⟶ Spec K` is injective for every field extension (no fppf assumption on
`Spec Ksep ⟶ Spec K` is made). Hence sections
over `K` inject into triples of morphisms into `V`, into `U'` (over `K`) and into the atlas
scheme of `R₀` (over `Ksep`).
-/

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Let `a0 : h_U' ⟶ W0` be a morphism of stacks, `R₀` a representing algebraic space for
`a0 ×_W0 h_U'` with an etale presentation `π₀`, `y` a morphism from `h_V` to `W0`, and `R` a
representing algebraic space for `a0 ×_W0 h_V`. Let `K` be a field in universe `u`, `Ksep` a
separably closed field in universe `u`, and `ι : K →+* Ksep` a ring morphism. Then the sections
of `R` over `Spec K` inject into the triples of morphisms `Spec K ⟶ V`, `Spec K ⟶ U'` and
`Spec Ksep ⟶ π₀.U`. -/
@[blueprint "finite_inertia_slice_quotient_algebraic_smooth_atlas_stacks_algebraic_atlas_in_site_field_triple"]
theorem finiteInertia_sliceQuotientAlgebraic_smoothAtlas_stacksAlgebraic_atlasInSite_fieldTriple
    (U' : Scheme.{u}) (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0 : SpaceRep a0 a0) (π0 : EtalePresentation R0.space)
    (V : Scheme.{u})
    (y : (schemeStack V).toSchPseudofunctor.StrongTrans W0.toSchPseudofunctor)
    (R : SpaceRep a0 y)
    (K : Type u) [Field K] (Ksep : Type u) [Field Ksep] [IsSepClosed Ksep]
    (ι : K →+* Ksep) :
    ∃ f : R.space.obj (Opposite.op (Spec (.of K))) →
        ((Spec (.of K) ⟶ V) × (Spec (.of K) ⟶ U') × (Spec (.of Ksep) ⟶ π0.U)),
      Function.Injective f := by
  classical
  -- Objects of a scheme-stack fibre are determined by their underlying scheme morphism.
  have objEq : ∀ {W : Scheme.{u}}
      {x1 x2 : (schemeStack W).toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of K))⟩},
      x1.down.as = x2.down.as → x1 = x2 := by
    intro W x1 x2 h
    obtain ⟨⟨m1⟩⟩ := x1
    obtain ⟨⟨m2⟩⟩ := x2
    cases h
    rfl
  -- A reference object for every realised pair of scheme-stack objects.
  have hexref : ∀ p : {p : ((schemeStack U').toSchPseudofunctor.obj
        ⟨Opposite.op (Spec (.of K))⟩) ×
        ((schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of K))⟩) //
        ∃ s : R.space.obj (Opposite.op (Spec (.of K))),
          (R.objOf s).fst = p.1 ∧ (R.objOf s).snd = p.2},
      ∃ c : CategoricalPullback (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor
          (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor, c.fst = p.1.1 ∧ c.snd = p.1.2 := by
    intro p
    obtain ⟨s, hs1, hs2⟩ := p.2
    exact ⟨R.objOf s, hs1, hs2⟩
  choose refObj hrefFst hrefSnd using hexref
  -- The difference automorphism, as a section of `R0`, for every section of `R`.
  have hexdiff : ∀ s : R.space.obj (Opposite.op (Spec (.of K))),
      ∃ d : R0.space.obj (Opposite.op (Spec (.of K))),
        d = R0.pointOf ⟨(R.objOf s).fst, (R.objOf s).fst,
          (R.objOf s).iso ≪≫
            eqToIso (congrArg ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj)
              (hrefSnd ⟨((R.objOf s).fst, (R.objOf s).snd), s, rfl, rfl⟩).symm) ≪≫
            (refObj ⟨((R.objOf s).fst, (R.objOf s).snd), s, rfl, rfl⟩).iso.symm ≪≫
            eqToIso (congrArg ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj)
              (hrefFst ⟨((R.objOf s).fst, (R.objOf s).snd), s, rfl, rfl⟩))⟩ := by
    intro s
    exact ⟨_, rfl⟩
  choose diff hdiff using hexdiff
  -- Lift the base-changed difference section through the atlas over `Ksep`.
  have hexlift : ∀ s : R.space.obj (Opposite.op (Spec (.of K))),
      ∃ l : Spec (.of Ksep) ⟶ π0.U,
        π0.a.app (Opposite.op (Spec (.of Ksep))) l =
          R0.space.map (Spec.map (CommRingCat.ofHom ι)).op (diff s) := by
    intro s
    exact fieldTriple_atlasLift π0 Ksep
      (R0.space.map (Spec.map (CommRingCat.ofHom ι)).op (diff s))
  choose lift hlift using hexlift
  refine ⟨fun s => ((R.objOf s).snd.down.as, (R.objOf s).fst.down.as, lift s), ?_⟩
  intro s1 s2 hEq
  have hv : (R.objOf s1).snd.down.as = (R.objOf s2).snd.down.as :=
    congrArg Prod.fst hEq
  have hu : (R.objOf s1).fst.down.as = (R.objOf s2).fst.down.as :=
    congrArg (fun t => t.2.1) hEq
  have hl : lift s1 = lift s2 := congrArg (fun t => t.2.2) hEq
  have hfobj : (R.objOf s1).fst = (R.objOf s2).fst := objEq hu
  have hsobj : (R.objOf s1).snd = (R.objOf s2).snd := objEq hv
  have hcref : refObj ⟨((R.objOf s1).fst, (R.objOf s1).snd), s1, rfl, rfl⟩ =
      refObj ⟨((R.objOf s2).fst, (R.objOf s2).snd), s2, rfl, rfl⟩ := by
    congr 1
    exact Subtype.ext (Prod.ext hfobj hsobj)
  have hdiffSep : R0.space.map (Spec.map (CommRingCat.ofHom ι)).op (diff s1) =
      R0.space.map (Spec.map (CommRingCat.ofHom ι)).op (diff s2) := by
    rw [← hlift s1, ← hlift s2, hl]
  have hdiffEq : diff s1 = diff s2 :=
    StacksBridge.injective_map_specMap_of_isAlgebraicSpace R0.isAlgebraicSpace π0 ι hdiffSep
  rw [hdiff s1, hdiff s2] at hdiffEq
  -- Recovery: equality of the difference sections gives an isomorphism of the two
  -- representing objects, hence equality of the sections of `R`.
  have recover : ∀ {x1 x2 : (schemeStack U').toSchPseudofunctor.obj
        ⟨Opposite.op (Spec (.of K))⟩}
      {y1 y2 : (schemeStack V).toSchPseudofunctor.obj ⟨Opposite.op (Spec (.of K))⟩}
      (hx : x1 = x2) (hy : y1 = y2)
      (φ1 : (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj x1 ≅
        (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj y1)
      (φ2 : (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj x2 ≅
        (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj y2)
      (cref1 cref2 : CategoricalPullback (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor
        (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor)
      (hf1 : cref1.fst = x1) (hs1 : cref1.snd = y1)
      (hf2 : cref2.fst = x2) (hs2 : cref2.snd = y2)
      (hcref : cref1 = cref2),
      R0.pointOf ⟨x1, x1, φ1 ≪≫
          eqToIso (congrArg ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hs1.symm) ≪≫
          cref1.iso.symm ≪≫
          eqToIso (congrArg ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hf1)⟩ =
        R0.pointOf ⟨x2, x2, φ2 ≪≫
          eqToIso (congrArg ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hs2.symm) ≪≫
          cref2.iso.symm ≪≫
          eqToIso (congrArg ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hf2)⟩ →
      Nonempty ((⟨x1, y1, φ1⟩ : CategoricalPullback
          (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor
          (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor) ≅
        (⟨x2, y2, φ2⟩ : CategoricalPullback
          (a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor
          (y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor)) := by
    intro x1 x2 y1 y2 hx hy φ1 φ2 cref1 cref2 hf1 hs1 hf2 hs2 hcref hdiff
    subst hx
    subst hy
    subst hcref
    obtain ⟨e⟩ := (R0.pointOf_eq_iff).mp hdiff
    have hαhom : (φ1 ≪≫
          eqToIso (congrArg ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hs1.symm) ≪≫
          cref1.iso.symm ≪≫
          eqToIso (congrArg ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hf1)).hom =
        (φ2 ≪≫
          eqToIso (congrArg ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hs2.symm) ≪≫
          cref1.iso.symm ≪≫
          eqToIso (congrArg ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hf2)).hom := by
      have hw := e.hom.w
      rw [show e.hom.fst = 𝟙 _ from Discrete.hom_eq,
        show e.hom.snd = 𝟙 _ from Discrete.hom_eq] at hw
      simpa using hw.symm
    have hφ : φ1 = φ2 := by
      apply Iso.ext
      apply (cancel_mono ((eqToIso (congrArg
          ((y.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hs1.symm)).hom ≫
        cref1.iso.inv ≫
        (eqToIso (congrArg
          ((a0.app ⟨Opposite.op (Spec (.of K))⟩).toFunctor.obj) hf1)).hom)).mp
      simp only [Iso.trans_hom, Iso.symm_hom] at hαhom
      exact hαhom
    refine ⟨CategoricalPullback.mkIso (Iso.refl _) (Iso.refl _) ?_⟩
    simp [hφ]
  obtain ⟨eobj⟩ := recover hfobj hsobj (R.objOf s1).iso (R.objOf s2).iso
    (refObj ⟨((R.objOf s1).fst, (R.objOf s1).snd), s1, rfl, rfl⟩)
    (refObj ⟨((R.objOf s2).fst, (R.objOf s2).snd), s2, rfl, rfl⟩)
    (hrefFst ⟨((R.objOf s1).fst, (R.objOf s1).snd), s1, rfl, rfl⟩)
    (hrefSnd ⟨((R.objOf s1).fst, (R.objOf s1).snd), s1, rfl, rfl⟩)
    (hrefFst ⟨((R.objOf s2).fst, (R.objOf s2).snd), s2, rfl, rfl⟩)
    (hrefSnd ⟨((R.objOf s2).fst, (R.objOf s2).snd), s2, rfl, rfl⟩)
    hcref hdiffEq
  have hpt : R.pointOf (R.objOf s1) = R.pointOf (R.objOf s2) :=
    (R.pointOf_eq_iff).mpr ⟨eobj⟩
  rw [R.pointOf_objOf, R.pointOf_objOf] at hpt
  exact hpt

end HodgeAtoms.Stack
