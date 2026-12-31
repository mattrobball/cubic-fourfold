module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.SpaceRepGroupoidMatch
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.well_nigh_affine_coarse_mod_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_ff_groupoid_invariants_integral
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_affines
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_spaces_modification_pointwise
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_groupoid_laws
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_self_rep
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import StacksFrontier.AlgebraicGeometry.Morphisms.Flat.FaithfullyFlatSections
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation
import TauCeti.Topology.Sheaves.Presheaf

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Identification of the coarse scheme of a well-nigh affine piece with the spectrum
of the invariant ring of its finite flat presentation groupoid: given the finite flat
simultaneously representable atlas `a k` and the initial coarse morphism `w k`
characterised by `qq k` at the tautological point, the scheme `U k` is affine,
isomorphic to `Spec` of the equaliser subring of the groupoid `G` presenting `O k`,
and `qq k` corresponds to the canonical quotient map, hence is integral and
surjective with injective maps on sections over every open. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open_coarse_spec"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenCoarseSpec
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
    (O : K → StackInGroupoids.{u})
    (hW : ∀ k, IsAlgebraicStack (O k))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k) :
    ∀ k, ∃ (R : Scheme.{u}) (G : AffineSchemeGroupoid (A k) R)
      (d : U k ≅ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))),
      qq k ≫ d.hom =
        (A k).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) ∧
      IsIntegralHom (qq k) ∧ Surjective (qq k) ∧
      (∀ O : (U k).Opens, Function.Injective ((qq k).app O)) ∧
      IsAffine (U k) ∧
      IsFinite G.source ∧ Flat G.source ∧ LocallyOfFinitePresentation G.source ∧
      Surjective G.source ∧
      IsFinite G.target ∧ Flat G.target ∧ LocallyOfFinitePresentation G.target ∧
      Surjective G.target ∧ IsAffine R ∧
      ∃ (Rrep : SpaceRep (a k) (a k)) (ε : yoneda.obj R ≅ Rrep.space),
        ε.hom ≫ Rrep.toSource = yoneda.map G.source ∧
        ε.hom ≫ Rrep.toBase = yoneda.map G.target ∧
        SpaceRepGroupoidMatch Rrep ε G ∧
        (∀ x : (A k).carrier, Function.Injective ((qq k).stalkMap x)) := by
  intro k
  haveI := hA k
  -- The atlas in representable form, in both shapes used by the coarse-space lemmas.
  have hvrep : IsRepresentableWith
      (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
        e.hom ≫ q = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (a k) :=
    ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, h⟩ := hfin k T t
      exact ⟨R, Z, e, p, h⟩⟩
  have hvMap : IsRepresentableWith
      (fun _ _ q => MorphismProperty.map
        ((@IsFinite ⊓ @Flat ⊓ @LocallyOfFinitePresentation ⊓ @Surjective) :
          MorphismProperty Scheme.{u}) yoneda q) (a k) :=
    ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hcomm, hFin, hFlat, hLfp, hSurj⟩ := hfin k T t
      exact ⟨R, ⟨Z, T, p, ⟨⟨⟨hFin, hFlat⟩, hLfp⟩, hSurj⟩,
        ⟨Arrow.isoMk e (Iso.refl _) (by simp [hcomm])⟩⟩⟩⟩
  -- The finite flat groupoid presenting `O k`, and the candidate coarse scheme.
  obtain ⟨Rrep, R, hR, ε, t, ht, htfin, htflat, htlFP, htsurj⟩ :=
    wellNighAffine_self_rep (O k) (hW k) (A k) (a k) hvMap
  let s : R ⟶ A k := yoneda.preimage (ε.hom ≫ Rrep.toSource)
  have hs : ε.hom ≫ Rrep.toSource = yoneda.map s := by simp [s]
  obtain ⟨G, hGs, hGt, hii, hmatch⟩ :=
    wellNighAffine_groupoid_laws (O k) (A k) (a k) Rrep R ε s t hs ht
  have hit : G.inverse ≫ t = s := by rw [← hGs, ← hGt]; exact G.inverse_target
  haveI : IsIso G.inverse := ⟨⟨G.inverse, hii, hii⟩⟩
  haveI := htfin
  haveI := htflat
  haveI := htlFP
  haveI := htsurj
  have ht_id : ε.hom ≫ Rrep.toBase = yoneda.map G.target := by rw [hGt]; exact ht
  have hs_id : ε.hom ≫ Rrep.toSource = yoneda.map G.source := by rw [hGs]; exact hs
  have hsFin : IsFinite G.source := by rw [hGs, ← hit]; exact inferInstance
  have hsFlat : Flat G.source := by rw [hGs, ← hit]; exact inferInstance
  have hsLfp : LocallyOfFinitePresentation G.source := by rw [hGs, ← hit]; exact inferInstance
  have hsSurj : Surjective G.source := by rw [hGs, ← hit]; exact inferInstance
  have htFin : IsFinite G.target := by rw [hGt]; exact htfin
  have htFlat : Flat G.target := by rw [hGt]; exact htflat
  have htLfp : LocallyOfFinitePresentation G.target := by rw [hGt]; exact htlFP
  have htSurj : Surjective G.target := by rw [hGt]; exact htsurj
  haveI := hR
  set U0 : Scheme.{u} :=
    Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)) with hU0def
  set q0 : A k ⟶ U0 := (A k).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
    (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) with hq0def
  have hq0int : IsIntegralHom q0 :=
    finite_ff_groupoid_invariants_integral G hsFin hsFlat hsLfp htFin htFlat htLfp
  obtain ⟨w0, hmod0, haff0⟩ :=
    wellNighAffine_coarse_among_affines (O k) (hW k) (A k) (hA k) (a k) hvrep
      Rrep R ε G.source G.target G.unit ht_id hs_id G.unit_source G.unit_target hR
      hsFin hsFlat hsLfp hsSurj htFin htFlat htLfp htSurj
      U0 q0 rfl (by
        change q0 ≫ 𝟙 _ = _
        rw [Category.comp_id]
        show (A k).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
            (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) =
          G.source.affineCoequalizerπ G.target
        rw [Scheme.Hom.affineCoequalizerπ_def]
        simp only [Scheme.isoSpec_hom, Subring.subtype])
  have hU0aff : IsAffine U0 := by rw [hU0def]; infer_instance
  have hInit0 : ∀ (A' : AlgSpace.{u}) (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj U0 ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h) :=
    fun A' hh => wellNighAffine_coarse_among_spaces (O k) (hW k) (A k) (hA k) (a k) (hfin k)
      U0 w0 q0 hU0aff hq0int hmod0 haff0 A' hh
  -- The comparison morphism of `well_nigh_affine_coarse_mod_map` is `qq k`.
  obtain ⟨q, hint, hsurj, happ, hmodq⟩ :=
    wellNighAffine_coarse_mod_map (W := ⟨O k, w k⟩) (hW k) (A k) (hA k) (a k) (hfin k)
      (U k) (w k) (hwinit k)
  have hqeq : q = qq k := by
    have hm := modification_pointwise_iff.mp hmodq (A k)
      (ULift.up (Discrete.mk (𝟙 (A k))))
    have h2 : pt (yoneda.obj (U k))
        ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (A k))))) = q :=
      hm.trans (Category.id_comp q)
    rw [← hqq k]
    exact h2.symm
  subst hqeq
  -- The two initial coarse schemes are isomorphic (transport along uniqueness).
  let FF := Functor.FullyFaithful.ofFullyFaithful AlgSpace.ofScheme
  obtain ⟨d₀, hd₀, -⟩ := hInit0 (AlgSpace.ofScheme.obj (U k)) (w k)
  let d : U0 ⟶ U k := FF.preimage d₀
  have hd₀map : AlgSpace.ofScheme.map d = d₀ := FF.map_preimage d₀
  have hd₀hom : d₀.hom = yoneda.map d := by
    rw [← hd₀map]
    simpa using AlgSpace.ofScheme_map_hom d
  obtain ⟨e₀, he₀, -⟩ := hwinit k (AlgSpace.ofScheme.obj U0) w0
  let e : U k ⟶ U0 := FF.preimage e₀
  have he₀map : AlgSpace.ofScheme.map e = e₀ := FF.map_preimage e₀
  have he₀hom : e₀.hom = yoneda.map e := by
    rw [← he₀map]
    simpa using AlgSpace.ofScheme_map_hom e
  have hpointd : ∀ (T : Scheme.{u})
      (x : (O k).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d =
        pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := hd₀
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj (U k)))
      ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt :
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj (U k)))
            (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom d₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj x) =
          d₀.hom.app (Opposite.op T)
            (pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)) := by rfl
    rw [hpt] at heq
    have hdapp : d₀.hom.app (Opposite.op T)
        (pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)) =
      pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ d := by
      rw [hd₀hom]
      rfl
    rw [hdapp] at heq
    exact heq
  have hpointE : ∀ (T : Scheme.{u})
      (x : (O k).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ e =
        pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
    intro T x
    obtain ⟨m⟩ := he₀
    have heq := hom_eq (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
      ((m.app ⟨Opposite.op T⟩).toNatTrans.app x)
    have hpt :
        pt (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj U0))
            ((((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom e₀.hom)).app
              ⟨Opposite.op T⟩).toFunctor.obj x) =
          e₀.hom.app (Opposite.op T)
            (pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x)) := by rfl
    rw [hpt] at heq
    have heapp : e₀.hom.app (Opposite.op T)
        (pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x)) =
      pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ e := by
      rw [he₀hom]
      rfl
    rw [heapp] at heq
    exact heq
  have mapPointwise : ∀ {A B : Scheme.{u}} (f : A ⟶ B)
      (z : StackInGroupoids.Hom (O k) (schemeStack A)) (T : Scheme.{u})
      (x : (O k).toSchPseudofunctor.obj ⟨Opposite.op T⟩),
      pt (yoneda.obj B) (((z.vcomp (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f))).app
        ⟨Opposite.op T⟩).toFunctor.obj x) =
        pt (yoneda.obj A) ((z.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ f := by
    intro A B f z T x
    rfl
  have hcomp₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (d ≫ e)).hom)) w0) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U0)
        (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (d ≫ e)).hom)).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)
    calc
      _ = pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ (d ≫ e) := by
        change pt (yoneda.obj U0)
            (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (d ≫ e)))).app ⟨Opposite.op T⟩).toFunctor.obj x) = _
        exact mapPointwise (d ≫ e) w0 T x
      _ = pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        rw [← Category.assoc, hpointd T x, hpointE T x]
  have hid₀ : Nonempty (Pseudofunctor.StrongTrans.Modification
      (w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (𝟙 U0)).hom)) w0) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj U0)
        (((w0.vcomp (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (𝟙 U0)))).app ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj U0) ((w0.app ⟨Opposite.op T⟩).toFunctor.obj x)
    simpa only [Category.comp_id] using
      mapPointwise (𝟙 U0) w0 T x
  have hcomp : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (e ≫ d)).hom)) (w k)) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj (U k))
        ((((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
          (AlgSpace.ofScheme.map (e ≫ d)).hom)).app
          ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x)
    calc
      _ = pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x) ≫ (e ≫ d) := by
        change pt (yoneda.obj (U k))
            ((((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map (e ≫ d)))).app ⟨Opposite.op T⟩).toFunctor.obj x) = _
        exact mapPointwise (e ≫ d) (w k) T x
      _ = pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x) := by
        rw [← Category.assoc, hpointE T x, hpointd T x]
  have hid : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
        (AlgSpace.ofScheme.map (𝟙 (U k))).hom)) (w k)) := by
    apply HodgeAtoms.Stack.modification_pointwise_iff.mpr
    intro T x
    change pt (yoneda.obj (U k))
        ((((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (𝟙 (U k))))).app ⟨Opposite.op T⟩).toFunctor.obj x) =
      pt (yoneda.obj (U k)) (((w k).app ⟨Opposite.op T⟩).toFunctor.obj x)
    simpa only [Category.comp_id] using
      mapPointwise (𝟙 (U k)) (w k) T x
  obtain ⟨_, _, huniq₀⟩ := hInit0 (AlgSpace.ofScheme.obj U0) w0
  have hdeAlg : AlgSpace.ofScheme.map (d ≫ e) = 𝟙 (AlgSpace.ofScheme.obj U0) :=
    (huniq₀ (AlgSpace.ofScheme.map (d ≫ e)) hcomp₀).trans
      (huniq₀ (𝟙 (AlgSpace.ofScheme.obj U0)) hid₀).symm
  obtain ⟨_, _, huniq⟩ := hwinit k (AlgSpace.ofScheme.obj (U k)) (w k)
  have hedAlg : AlgSpace.ofScheme.map (e ≫ d) = 𝟙 (AlgSpace.ofScheme.obj (U k)) :=
    (huniq (AlgSpace.ofScheme.map (e ≫ d)) hcomp).trans
      (huniq (𝟙 (AlgSpace.ofScheme.obj (U k))) hid).symm
  have hde : d ≫ e = 𝟙 U0 := by
    apply FF.map_injective
    simpa using hdeAlg
  have hed : e ≫ d = 𝟙 (U k) := by
    apply FF.map_injective
    simpa using hedAlg
  haveI : IsIso e := ⟨⟨d, hed, hde⟩⟩
  -- The quotient map through the isomorphism is `qq k`.
  have hqqd : q0 ≫ d = qq k := by
    have hptw0 : pt (yoneda.obj U0)
        (((w0).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = q0 := by
      have hm := modification_pointwise_iff.mp hmod0 (A k)
        (ULift.up (Discrete.mk (𝟙 (A k))))
      exact hm.trans (Category.id_comp q0)
    have hpd := hpointd (A k)
      (((a k).app ⟨op (A k)⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 (A k)))))
    rw [hptw0, hqq k] at hpd
    exact hpd
  -- Stalk injectivity of `qq k`, transported from the quotient map `q0`.
  have hptq0 : ∀ (T : Scheme.{u}) (t : T ⟶ A k),
      pt (yoneda.obj U0) (((w0).app ⟨op T⟩).toFunctor.obj
          (((a k).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) =
        t ≫ q0 := by
    intro T t
    have h := modification_pointwise_iff.mp hmod0 T (ULift.up (Discrete.mk t))
    exact h
  have hgermtop : ∀ {X Y : Scheme.{u}} (f : X ⟶ Y) (z : X) (s : Γ(Y, ⊤)),
      (X).presheaf.germ (f ⁻¹ᵁ ⊤) z (Set.mem_univ z) (f.app ⊤ s) =
        (X).presheaf.germ ⊤ z trivial (f.appTop.hom s) := by
    intro X Y f z s
    rfl
  have hstalkq0 : ∀ x : (A k).carrier, Function.Injective (q0.stalkMap x) := by
    intro x
    haveI := hU0aff
    apply AlgebraicGeometry.stalkMap_injective_of_isAffine
    intro g hg
    have hgerm : (A k).presheaf.germ ⊤ x trivial (q0.appTop.hom g) = 0 := by
      calc (A k).presheaf.germ ⊤ x trivial (q0.appTop.hom g)
          = (A k).presheaf.germ (q0 ⁻¹ᵁ ⊤) x (Set.mem_univ x) (q0.app ⊤ g) :=
            (hgermtop q0 x g).symm
        _ = q0.stalkMap x ((U0).presheaf.germ ⊤ (q0.base x) trivial g) :=
            (Scheme.Hom.germ_stalkMap_apply (f := q0) (U := ⊤) (x := x)
              (hx := trivial) (y := g)).symm
        _ = 0 := hg
    obtain ⟨W, hWmem, iW, iW2, heqW⟩ := (A k).presheaf.germ_eq x
      (show x ∈ (⊤ : (A k).Opens) from trivial) (show x ∈ (⊤ : (A k).Opens) from trivial)
      (q0.appTop.hom g) 0 (by rw [hgerm]; simp)
    simp only [map_zero] at heqW
    have hq0π : q0 = G.source.affineCoequalizerπ G.target := by
      rw [hq0def, Scheme.Hom.affineCoequalizerπ_def]
      simp only [Scheme.isoSpec_hom, Subring.subtype]
    have hsqq : G.source ≫ q0 = G.target ≫ q0 := by
      rw [hq0π]
      exact Scheme.Hom.affineCoequalizer_condition G.source G.target
    have hinv : ∀ c : Γ(U0, ⊤), G.source.appTop.hom (q0.appTop.hom c) =
        G.target.appTop.hom (q0.appTop.hom c) := by
      intro c
      have h := congrArg (fun f : R ⟶ U0 => f.appTop.hom c) hsqq
      simpa only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] using h
    have hzero : ∀ (Uo : (A k).Opens) (s : Γ(A k, Uo)),
        (∀ y (hy : y ∈ Uo), (A k).presheaf.germ Uo y hy s = 0) → s = 0 := by
      intro Uo s hs
      have hF : (A k).presheaf.IsSheaf := (A k).IsSheaf
      refine TopCat.Presheaf.IsSheaf.section_ext hF fun y hy => ?_
      obtain ⟨W, hyW, iW, _, heq⟩ := (A k).presheaf.germ_eq y hy hy s 0
        (by rw [hs y hy, map_zero])
      exact ⟨W, iW.le, hyW, by
        rw [show homOfLE iW.le = iW from Subsingleton.elim _ _]
        simpa using heq⟩
    haveI := htFlat
    haveI := htLfp
    have htopen : IsOpenMap G.target.base := AlgebraicGeometry.Scheme.Hom.isOpenMap G.target
    set W' : (A k).Opens := ⟨G.target.base '' (G.source.base ⁻¹' ↑W),
      htopen _ (W.isOpen.preimage G.source.continuous)⟩ with hW'def
    have hΦW' : ∀ y ∈ W', (A k).presheaf.germ ⊤ y trivial (q0.appTop.hom g) = 0 := by
      intro y hy
      obtain ⟨r, hrW, hrt⟩ := hy
      have ht_inj : Function.Injective (G.target.stalkMap r) := by
        have := htFlat
        exact Stacks.AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_flat G.target r
      have hs_inj : Function.Injective (G.source.stalkMap r) := by
        have := hsFlat
        exact Stacks.AlgebraicGeometry.Scheme.Hom.stalkMap_injective_of_flat G.source r
      have hmem : G.source.base r ∈ W := hrW
      have hg0 : (A k).presheaf.germ ⊤ (G.source.base r) trivial (q0.appTop.hom g) = 0 := by
        rw [← (A k).presheaf.germ_res_apply iW (G.source.base r) hmem (q0.appTop.hom g),
          heqW]
        simp
      rw [← hrt]
      apply ht_inj
      calc G.target.stalkMap r
            ((A k).presheaf.germ ⊤ (G.target.base r) trivial (q0.appTop.hom g))
          = (R).presheaf.germ (G.target ⁻¹ᵁ ⊤) r (Set.mem_univ r)
              (G.target.app ⊤ (q0.appTop.hom g)) :=
            Scheme.Hom.germ_stalkMap_apply (f := G.target) (U := ⊤) (x := r)
              (hx := trivial) (y := q0.appTop.hom g)
        _ = (R).presheaf.germ ⊤ r trivial (G.target.appTop.hom (q0.appTop.hom g)) :=
            hgermtop G.target r _
        _ = (R).presheaf.germ ⊤ r trivial (G.source.appTop.hom (q0.appTop.hom g)) := by
            rw [hinv g]
        _ = (R).presheaf.germ (G.source ⁻¹ᵁ ⊤) r (Set.mem_univ r)
              (G.source.app ⊤ (q0.appTop.hom g)) := (hgermtop G.source r _).symm
        _ = G.source.stalkMap r
              ((A k).presheaf.germ ⊤ (G.source.base r) trivial (q0.appTop.hom g)) :=
            (Scheme.Hom.germ_stalkMap_apply (f := G.source) (U := ⊤) (x := r)
              (hx := trivial) (y := q0.appTop.hom g)).symm
        _ = G.target.stalkMap r 0 := by simp [hg0]
    have hfiber : ∀ x' : (A k).carrier, q0.base x' = q0.base x → x' ∈ W' := by
      intro x' hx'
      obtain ⟨t0, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback x' x hx'
      set γ0 : Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))) ⟶
          pullback q0 q0 :=
        Spec.map (CommRingCat.ofHom
          (algebraMap ↥((pullback q0 q0).residueField t0)
            (AlgebraicClosure ↥((pullback q0 q0).residueField t0)))) ≫
        (pullback q0 q0).fromSpecResidueField t0 with hγ0def
      have hγ0base : ∀ p : (Spec (.of (AlgebraicClosure
            ↥((pullback q0 q0).residueField t0)))).carrier, γ0.base p = t0 := by
        intro p
        rw [Subsingleton.elim p ⟨⊥, inferInstance⟩]
        show (Spec.map (CommRingCat.ofHom
            (algebraMap ↥((pullback q0 q0).residueField t0)
              (AlgebraicClosure ↥((pullback q0 q0).residueField t0)))) ≫
          (pullback q0 q0).fromSpecResidueField t0).base ⟨⊥, inferInstance⟩ = t0
        have hmap : (Spec.map (CommRingCat.ofHom
              (algebraMap ↥((pullback q0 q0).residueField t0)
                (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))).base
              ⟨⊥, inferInstance⟩ = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
        calc (Spec.map (CommRingCat.ofHom
                (algebraMap ↥((pullback q0 q0).residueField t0)
                  (AlgebraicClosure ↥((pullback q0 q0).residueField t0)))) ≫
              (pullback q0 q0).fromSpecResidueField t0).base ⟨⊥, inferInstance⟩
            = ((pullback q0 q0).fromSpecResidueField t0).base
                ((Spec.map (CommRingCat.ofHom
                  (algebraMap ↥((pullback q0 q0).residueField t0)
                    (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))).base
                  ⟨⊥, inferInstance⟩) := rfl
          _ = ((pullback q0 q0).fromSpecResidueField t0).base
                ⟨⊥, inferInstance⟩ := by rw [hmap]
          _ = t0 := Scheme.fromSpecResidueField_apply t0 _
      set α : Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))) ⟶ A k :=
        γ0 ≫ pullback.snd q0 q0 with hαdef
      set β : Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))) ⟶ A k :=
        γ0 ≫ pullback.fst q0 q0 with hβdef
      have hαbase : ∀ p, α.base p = x := by
        intro p
        simp only [hαdef, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
          hγ0base p, ht2]
      have hβbase : ∀ p, β.base p = x' := by
        intro p
        simp only [hβdef, Scheme.Hom.comp_base, TopCat.coe_comp, Function.comp_apply,
          hγ0base p, ht1]
      have hαβqq : α ≫ q0 = β ≫ q0 := by
        simp only [hαdef, hβdef, Category.assoc]
        exact congrArg (γ0 ≫ ·) (pullback.condition (f := q0) (g := q0)).symm
      obtain ⟨eiso⟩ := wellNighAffine_coarse_geometric_injective (O k) (hW k) (A k) (hA k)
        (a k) hvrep U0 hU0aff w0 hInit0
        (AlgebraicClosure ↥((pullback q0 q0).residueField t0))
        (((a k).app ⟨op (Spec (.of (AlgebraicClosure
          ↥((pullback q0 q0).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk α)))
        (((a k).app ⟨op (Spec (.of (AlgebraicClosure
          ↥((pullback q0 q0).residueField t0))))⟩).toFunctor.obj
          (ULift.up (Discrete.mk β)))
        (by rw [hptq0 _ α, hptq0 _ β]; exact hαβqq)
      have htoSource_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
          (c : CategoricalPullback ((a k).app ⟨b⟩).toFunctor
            ((a k).app ⟨b⟩).toFunctor),
          Rrep.toSource.app b (Rrep.pointOf c) =
            Pseudofunctor.ofPresheaf.objEquiv b c.fst := by
        intro b c
        rw [Rrep.toSource_app]
        obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (A k)) e.hom.fst
      have htoBase_pointOf : ∀ {b : Scheme.{u}ᵒᵖ}
          (c : CategoricalPullback ((a k).app ⟨b⟩).toFunctor
            ((a k).app ⟨b⟩).toFunctor),
          Rrep.toBase.app b (Rrep.pointOf c) =
            Pseudofunctor.ofPresheaf.objEquiv b c.snd := by
        intro b c
        rw [Rrep.toBase_app]
        obtain ⟨e⟩ := Rrep.pointOf_eq_iff.mp (Rrep.pointOf_objOf (Rrep.pointOf c))
        exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj (A k)) e.hom.snd
      let c : CategoricalPullback
          ((a k).app ⟨op (Spec (.of (AlgebraicClosure
            ↥((pullback q0 q0).residueField t0))))⟩).toFunctor
          ((a k).app ⟨op (Spec (.of (AlgebraicClosure
            ↥((pullback q0 q0).residueField t0))))⟩).toFunctor :=
        ⟨ULift.up (Discrete.mk α), ULift.up (Discrete.mk β), eiso⟩
      set rK : Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))) ⟶ R :=
        ε.inv.app (op (Spec (.of (AlgebraicClosure
          ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) with hrKdef
      have hinvapp : ∀ (x : Rrep.space.obj (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0)))))),
          ε.hom.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (ε.inv.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) x) = x := by
        intro x
        have h : ((ε.inv ≫ ε.hom).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0)))))) x = x := by
          rw [ε.inv_hom_id]
          rfl
        exact h
      have hrKsource : rK ≫ G.source = α := by
        have h1 : (yoneda.map G.source).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK =
            Rrep.toSource.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) := by
          calc (yoneda.map G.source).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK =
                (ε.hom ≫ Rrep.toSource).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK := by rw [hs_id]
            _ = Rrep.toSource.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (ε.hom.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK) := rfl
            _ = Rrep.toSource.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) := by
                rw [show rK = ε.inv.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) from rfl, hinvapp]
        have h2 : (yoneda.map G.source).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK = rK ≫ G.source := by simp
        rw [h2] at h1
        rw [h1, htoSource_pointOf]
        rfl
      have hrKtarget : rK ≫ G.target = β := by
        have h1 : (yoneda.map G.target).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK =
            Rrep.toBase.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) := by
          calc (yoneda.map G.target).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK =
                (ε.hom ≫ Rrep.toBase).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK := by rw [ht_id]
            _ = Rrep.toBase.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (ε.hom.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK) := rfl
            _ = Rrep.toBase.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) := by
                rw [show rK = ε.inv.app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) (Rrep.pointOf c) from rfl, hinvapp]
        have h2 : (yoneda.map G.target).app (op (Spec (.of (AlgebraicClosure ↥((pullback q0 q0).residueField t0))))) rK = rK ≫ G.target := by simp
        rw [h2] at h1
        rw [h1, htoBase_pointOf]
        rfl
      refine ⟨rK.base ⟨⊥, inferInstance⟩, ?_, ?_⟩
      · have h2 : G.source.base (rK.base ⟨⊥, inferInstance⟩) = x := by
          have h := congrArg (fun f : Spec (.of (AlgebraicClosure
              ↥((pullback q0 q0).residueField t0))) ⟶ A k =>
            f.base ⟨⊥, inferInstance⟩) hrKsource
          rw [Scheme.Hom.comp_base] at h
          exact h.trans (hαbase _)
        show G.source.base (rK.base ⟨⊥, inferInstance⟩) ∈ W
        rw [h2]
        exact hWmem
      · have h2 : G.target.base (rK.base ⟨⊥, inferInstance⟩) = x' := by
          have h := congrArg (fun f : Spec (.of (AlgebraicClosure
              ↥((pullback q0 q0).residueField t0))) ⟶ A k =>
            f.base ⟨⊥, inferInstance⟩) hrKtarget
          rw [Scheme.Hom.comp_base] at h
          exact h.trans (hβbase _)
        exact h2
    set W'' : (A k).Opens := W ⊔ W' with hW''def
    have hW''open : IsOpen (W'' : Set (A k)) :=
      W.isOpen.union (W').isOpen
    have hΦW'' : ∀ y ∈ W'', (A k).presheaf.germ ⊤ y trivial (q0.appTop.hom g) = 0 := by
      intro y hy
      rcases TopologicalSpace.Opens.mem_sup.mp hy with hyW | hyW'
      · rw [← (A k).presheaf.germ_res_apply iW y hyW (q0.appTop.hom g), heqW]
        simp
      · exact hΦW' y hyW'
    have hsurjqq : IsClosedMap q0.base := by
      haveI := hq0int
      haveI : UniversallyClosed q0 := inferInstance
      exact q0.isClosedMap
    set U' : U0.Opens := ⊤ ⊓ ⟨(q0.base '' (↑W'')ᶜ)ᶜ,
      (hsurjqq _ hW''open.isClosed_compl).isOpen_compl⟩ with hU'def
    have hqqxU' : q0.base x ∈ U' := by
      simp only [hU'def, TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_mk,
        Set.mem_compl_iff, Set.mem_image]
      constructor
      · exact Set.mem_univ _
      · rintro ⟨y, hyW'', hyeq⟩
        exact hyW'' (TopologicalSpace.Opens.mem_sup.mpr (Or.inr (hfiber y hyeq)))
    have hpreU' : q0 ⁻¹ᵁ U' ≤ W'' := by
      intro z hz
      by_contra hzW
      have hzU' : q0.base z ∈ U' := hz
      simp only [hU'def, TopologicalSpace.Opens.mem_inf, TopologicalSpace.Opens.mem_mk,
        Set.mem_compl_iff] at hzU'
      exact hzU'.2 ⟨z, hzW, rfl⟩
    have happ0 : ∀ O : U0.Opens, Function.Injective (q0.app O) := by
      haveI : IsIso d := ⟨⟨e, hde, hed⟩⟩
      have hq0eq : q0 = qq k ≫ (asIso d).inv := by
        calc q0 = q0 ≫ 𝟙 U0 := (Category.comp_id q0).symm
          _ = q0 ≫ (d ≫ (asIso d).inv) := by
            rw [show d ≫ (asIso d).inv = 𝟙 U0 from Iso.hom_inv_id (asIso d)]
          _ = qq k ≫ (asIso d).inv := by rw [← Category.assoc, hqqd]
      intro O
      rw [hq0eq]
      intro a b hab
      change ((qq k).app ((asIso d).inv ⁻¹ᵁ O)) ((asIso d).inv.app O a) =
        ((qq k).app ((asIso d).inv ⁻¹ᵁ O)) ((asIso d).inv.app O b) at hab
      haveI : IsIso ((asIso d).inv.app O) := inferInstance
      exact (ConcreteCategory.bijective_of_isIso ((asIso d).inv.app O)).1
        ((happ ((asIso d).inv ⁻¹ᵁ O)) hab)
    have happ0U' : q0.app U' ((U0).presheaf.map (homOfLE le_top).op g) = 0 := by
      apply hzero (q0 ⁻¹ᵁ U') _
      intro z hz
      calc (A k).presheaf.germ (q0 ⁻¹ᵁ U') z hz
            (q0.app U' ((U0).presheaf.map (homOfLE le_top).op g))
          = q0.stalkMap z ((U0).presheaf.germ U' (q0.base z) hz ((U0).presheaf.map (homOfLE le_top).op g)) :=
            (Scheme.Hom.germ_stalkMap_apply (f := q0) (U := U') (x := z) (hx := hz)
              (y := (U0).presheaf.map (homOfLE le_top).op g)).symm
        _ = q0.stalkMap z ((U0).presheaf.germ ⊤ (q0.base z) trivial g) := by
            rw [(U0).presheaf.germ_res_apply (homOfLE le_top) (q0.base z) hz g]
        _ = (A k).presheaf.germ ⊤ z trivial (q0.appTop.hom g) :=
            (Scheme.Hom.germ_stalkMap_apply (f := q0) (U := ⊤) (x := z)
              (hx := trivial) (y := g)).trans (hgermtop q0 z g)
        _ = 0 := hΦW'' z (hpreU' hz)
    have hgU' : (U0).presheaf.map (homOfLE le_top).op g = 0 :=
      (happ0 U') (by simpa using happ0U')
    show (U0).presheaf.germ ⊤ (q0.base x) trivial g = 0
    rw [← (U0).presheaf.germ_res_apply (homOfLE le_top) (q0.base x) hqqxU' g, hgU']
    simp
  have hstalkqq : ∀ x : (A k).carrier, Function.Injective ((qq k).stalkMap x) := by
    haveI : IsIso d := ⟨⟨e, hde, hed⟩⟩
    have hq0eq : q0 = qq k ≫ (asIso d).inv := by
      calc q0 = q0 ≫ 𝟙 U0 := (Category.comp_id q0).symm
        _ = q0 ≫ (d ≫ (asIso d).inv) := by
          rw [show d ≫ (asIso d).inv = 𝟙 U0 from Iso.hom_inv_id (asIso d)]
        _ = qq k ≫ (asIso d).inv := by rw [← Category.assoc, hqqd]
    have hqq_eq : qq k = q0 ≫ d := hqqd.symm
    intro x
    rw [hqq_eq, Scheme.Hom.stalkMap_comp]
    intro a b hab
    haveI : IsIso (d.stalkMap (q0.base x)) :=
      ((isIso_iff_isIso_stalkMap d).mp inferInstance).2 (q0.base x)
    exact (ConcreteCategory.bijective_of_isIso (d.stalkMap (q0.base x))).1
      (hstalkq0 x hab)
  refine ⟨R, G, ⟨e, d, hed, hde⟩, ?_, hint, hsurj, happ, ?_,
    hsFin, hsFlat, hsLfp, hsSurj, htFin, htFlat, htLfp, htSurj, hR, Rrep, ε, hs_id, ht_id,
    hmatch, hstalkqq⟩
  · calc qq k ≫ e = (q0 ≫ d) ≫ e := by rw [hqqd]
      _ = q0 ≫ (d ≫ e) := Category.assoc _ _ _
      _ = q0 := by rw [hde, Category.comp_id]
  · exact (IsAffine.iff_of_isIso e).mpr hU0aff
