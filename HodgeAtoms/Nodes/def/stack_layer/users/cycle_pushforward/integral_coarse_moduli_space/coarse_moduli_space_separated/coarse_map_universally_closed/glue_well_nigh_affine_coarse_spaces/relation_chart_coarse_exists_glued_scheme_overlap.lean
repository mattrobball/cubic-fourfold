module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import HodgeAtoms.Nodes.«def».stack_layer.points.map
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.homOfEq
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_triple
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_diagonal
import TauCeti.AlgebraicGeometry.Morphisms.Epi
import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

/-- The overlaps of the affine coarse schemes `U k`: for each pair `i, j` there is a scheme
`V i j`, an open subscheme of both `U i` and `U j`, representing the pairs consisting of an
object of `O i` and a morphism to `U j` that come from a common object of the double chart,
with transition maps `t i j : V i j ⟶ V j i`, diagonal isomorphisms, and the triple-overlap
cocycle maps of scheme glueing data. This is the overlap step of Stacks Project, Theorem
106.13.9 (Tag 0DUT), for
`glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedScheme`: the overlap
`O i × O j` over the double chart is an open substack of `O i` saturated for the presentation
by `A i ×_S A j`, so its coarse scheme is the open subscheme of `U i` cut out by saturation,
identified by the initiality of the `w k`. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlap
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h)) :
    ∃ (V : K → K → Scheme.{u})
      (f : ∀ i j, V i j ⟶ U i) (g : ∀ i j, V i j ⟶ U j),
      (∀ i j, IsOpenImmersion (f i j) ∧ IsOpenImmersion (g i j)) ∧
      (∀ (i j : K) (T : Scheme.{u}) (zᵢ : (O i).toSchPseudofunctor.obj ⟨op T⟩)
        (uⱼ : T ⟶ U j),
        (∃ (zⱼ : (O j).toSchPseudofunctor.obj ⟨op T⟩)
          (_e : ((o i).app ⟨op T⟩).toFunctor.obj zᵢ ≅
            ((o j).app ⟨op T⟩).toFunctor.obj zⱼ),
          pt (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.obj zⱼ) = uⱼ) ↔
        ∃ v : T ⟶ V i j,
          v ≫ f i j = pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj zᵢ) ∧
          v ≫ g i j = uⱼ) ∧
      ∃ (t : ∀ i j, V i j ⟶ V j i),
        (∀ i j, t i j ≫ f j i = g i j) ∧
        (∀ i j, t i j ≫ g j i = f i j) ∧
        (∀ i, IsIso (f i i)) ∧
        (∀ i, t i i = 𝟙 _) ∧
        ∃ (t' : ∀ i j k, pullback (f i j) (f i k) ⟶ pullback (f j k) (f j i)),
          (∀ i j k, t' i j k ≫ pullback.snd _ _ = pullback.fst _ _ ≫ t i j) ∧
          (∀ i j k, t' i j k ≫ t' j k i ≫ t' k i j = 𝟙 _) := by
  obtain ⟨V, f, g, wV, hVopen, hinit, hcompatf, hcompatg, hrep, huni⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPair
      X W' W'' f' f'' S s hsrep K A hA ι hιopen hιcov hsat O o a hcart hopen hfin U w
      hwinit
  -- The diagonal overlaps: f i i is an isomorphism and f i i = g i i.
  have hdiag : ∀ i, IsIso (f i i) ∧ f i i = g i i := by
    intro i
    have hrepMono : ∀ (T : Scheme.{u})
        (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
        ∃ R : SpaceRep (o i) t, Mono R.toBase := by
      intro T t
      obtain ⟨R, Z, e, p, he, hp⟩ := hopen i T t
      refine ⟨R, ?_⟩
      have hbase : R.toBase = e.inv ≫ yoneda.map p := by
        rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
      rw [hbase]
      haveI : Mono p := by
        haveI := hp
        infer_instance
      haveI : Mono (yoneda.map p) := by infer_instance
      infer_instance
    have hpt_i : ∀ (T : Scheme.{u}) (z z' : (O i).toSchPseudofunctor.obj ⟨op T⟩),
        Nonempty (((o i).app ⟨op T⟩).toFunctor.obj z ≅
          ((o i).app ⟨op T⟩).toFunctor.obj z') →
        pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z) =
          pt (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.obj z') := by
      intro T z z' ⟨e⟩
      haveI : ((o i).app ⟨op T⟩).toFunctor.Full :=
        (representedMono_fibrewise_fullyFaithful (o i) hrepMono T).2
      exact hom_eq (yoneda.obj (U i))
        (((w i).app ⟨op T⟩).toFunctor.map
          (((o i).app ⟨op T⟩).toFunctor.preimage e.hom))
    haveI : Mono (f i i) := by
      haveI := (hVopen i i).1
      infer_instance
    exact glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapDiagonal
      (o i) (w i) (f i i) (g i i) inferInstance (wV i i) (hwinit i) (hinit i i)
      (hcompatf i i) (hcompatg i i) hpt_i
  -- Factor through an open immersion by range inclusion along a surjective cover.
  have hfactor : ∀ {T V V' U' : Scheme.{u}} {q : T ⟶ V} {a : V ⟶ U'} {h : V' ⟶ U'}
      {v : T ⟶ V'}, Surjective q → IsOpenImmersion h → v ≫ h = q ≫ a →
      ∃ t : V ⟶ V', t ≫ h = a ∧ q ≫ t = v := by
    intro T V V' U' q a h v hq hh hv
    haveI := hh
    haveI := hq
    have hrange : Set.range a ⊆ Set.range h := by
      rintro y ⟨x, rfl⟩
      obtain ⟨t, ht⟩ := hq.surj x
      refine ⟨v t, ?_⟩
      have hpt : (v ≫ h) t = (q ≫ a) t := by rw [hv]
      rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, ht] at hpt
      exact hpt
    refine ⟨IsOpenImmersion.lift h a hrange, IsOpenImmersion.lift_fac h a hrange, ?_⟩
    apply (cancel_mono h).mp
    simp [hv]
  -- Transition maps from the representing property applied over the epi cover of V i j:
  -- the first equation is the factorization through the open immersion f j i, the second
  -- follows after precomposing with the epimorphism q.
  have ht_exists : ∀ i j, ∃ t : V i j ⟶ V j i,
      t ≫ f j i = g i j ∧ t ≫ g j i = f i j := by
    intro i j
    obtain ⟨T, q, hqSurj, hqStalk, zi, zj, e, hzi, hzj⟩ := huni i j
    haveI := hqSurj
    haveI : Epi q := Scheme.Hom.epi_of_surjective_of_stalkMap_injective q hqStalk
    obtain ⟨v, hv1, hv2⟩ := (hrep j i T zj (q ≫ f i j)).mp ⟨zi, e.symm, hzi⟩
    rw [hzj] at hv1
    obtain ⟨t, ht1, hqt⟩ := hfactor (q := q) (a := g i j) (h := f j i) (v := v)
      hqSurj (hVopen j i).1 hv1
    refine ⟨t, ht1, ?_⟩
    apply (cancel_epi q).mp
    rw [← Category.assoc, hqt, hv2]
  choose t ht1 ht2 using ht_exists
  -- Triple-overlap maps and the cocycle.
  have htriple := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapTriple
    o hVopen hrep huni
  choose c hc1 hc2 using htriple
  refine ⟨V, f, g, hVopen, hrep, t, ht1, ht2, fun i => (hdiag i).1, ?_, ?_⟩
  · intro i
    haveI : Mono (f i i) := by
      haveI := (hVopen i i).1
      infer_instance
    apply (CategoryTheory.cancel_mono (f i i)).mp
    rw [ht1 i i, ← (hdiag i).2, Category.id_comp]
  · refine ⟨fun i j k =>
      pullback.lift (c i j k) (pullback.fst (f i j) (f i k) ≫ t i j)
        (by rw [hc1 i j k, Category.assoc, ht1 i j]), ?_, ?_⟩
    · intro i j k
      simp
    · intro i j k
      haveI : Mono (f i j) := by
        haveI := (hVopen i j).1
        infer_instance
      haveI : Mono (g i k) := by
        haveI := (hVopen i k).2
        infer_instance
      apply pullback.hom_ext
      · apply (CategoryTheory.cancel_mono (f i j)).mp
        simp only [Category.id_comp, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_snd_assoc, hc1, hc2, ht2]
      · apply (CategoryTheory.cancel_mono (g i k)).mp
        simp only [Category.id_comp, Category.assoc, pullback.lift_fst_assoc,
          pullback.lift_snd_assoc, hc1, hc2, ht2]

end HodgeAtoms.Stack
