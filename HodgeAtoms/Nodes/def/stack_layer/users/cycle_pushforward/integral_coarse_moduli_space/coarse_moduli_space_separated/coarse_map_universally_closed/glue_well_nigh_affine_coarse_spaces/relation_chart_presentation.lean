module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stabilizer_preserving
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.EtaleEquivRel
public import TauCeti.CategoryTheory.EquivalenceRelation
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_alg_space_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_presentation_groupoid
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_presentation_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_closed
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.q_v0
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_data.cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_open_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_among_spaces_local_factorization.invariant_affine_open_substack_presentation
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import StacksFrontier.AlgebraicGeometry.Groupoids.Stabilizer.InvariantAffineOpenQuasiFinite
import StacksFrontier.AlgebraicGeometry.Groupoids.More.Properties.FiniteGroupoidThickening
import StacksFrontier.AlgebraicGeometry.Quot.NumericalSubstackLocus

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

universe u

/-- The double chart `W i ×_X W j` of two well-nigh affine charts along representable étale
separated maps to `X` is covered by well-nigh affine open substacks (Stacks Project, Tag 0DUS,
in the proof of Tag 0DUT): the base change `S` of `V i` along the first projection
`W i ×_X W j → W i` is a scheme, étale and separated over the affine `V i`, its map
`s : h_S → W i ×_X W j` has 2-fibre product with every `t : h_T → W i ×_X W j` represented by a
scheme finite, flat, locally of finite presentation and surjective over `T`, and `S` is covered
by affine opens `A k` saturated for `s`, each cutting out an open substack `O k` of
`W i ×_X W j` in a 2-cartesian square over `s` so that `h_{A k} → O k` is finite, flat, locally
of finite presentation and surjective. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_presentation"]
theorem glue_wellNighAffine_coarseSpaces_relationChartPresentation (X : StackInGroupoids.{u})
    {I : Type u}
    (W : I → StackInGroupoids.{u})
    (V : I → Scheme.{u})
    (hV : ∀ i, IsAffine (V i))
    (v : ∀ i, StackInGroupoids.Hom (schemeStack (V i)) (W i))
    (hv : ∀ i (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (W i)),
      ∃ (R : SpaceRep (v i) t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (f : ∀ i, StackInGroupoids.Hom (W i) X)
    (hf_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (f i))
    (hf_sep : ∀ i, IsRepresentableWith IsSeparatedHom (f i)) :
    ∀ i j, ∃ (S : Scheme.{u}) (q : S ⟶ V i), Etale q ∧ IsSeparated q ∧
      ∃ (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack (f i) (f j))),
        Nonempty (Pseudofunctor.StrongTrans.Modification
          (s.vcomp (TauCeti.Stack.twoFiberProduct.fst (f i) (f j)))
          ((ofPresheafHom (yoneda.map q)).vcomp (v i))) ∧
        (∀ (T : Scheme.{u})
          (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
          ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) ∧
        ∃ (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k))
          (ι : ∀ k, A k ⟶ S),
          (∀ k, IsOpenImmersion (ι k)) ∧
          (∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x) ∧
          (∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
            Nonempty
              ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
                (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
                  ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
            ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂)) ∧
          ∃ (O : K → StackInGroupoids.{u})
            (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack (f i) (f j)))
            (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k)),
            (∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
              (ofPresheafHom (yoneda.map (ι k))) (o k) s) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack (f i) (f j))),
              ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
            (∀ k (T : Scheme.{u})
              (t : StackInGroupoids.Hom (schemeStack T) (O k)),
              ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
                (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
                e.hom ≫ R.toBase = yoneda.map p ∧
                IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) := by
  classical
  intro i j
  let Wij : StackInGroupoids.{u} := twoFibreProductStack (f i) (f j)
  let fst : StackInGroupoids.Hom Wij (W i) := TauCeti.Stack.twoFiberProduct.fst (f i) (f j)
  have hv_rep : IsRepresentableWith
      (fun Y T (q : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack (V i)).toSchPseudofunctor) (G := (W i).toSchPseudofunctor) (v i) :=
    ⟨(schemeStack (V i)).isGroupoid, (W i).isGroupoid, fun T t => by
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := hv i T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩⟩
  -- Step 1: Base change of `v i` along `fst : W i ×_X W j → W i` is represented by a scheme `S`
  -- étale and separated over `V i`, forming a 2-cartesian square.
  obtain ⟨R₁, hR₁_et⟩ := (hf_et j).2.2 (V i) ((v i).vcomp (f i))
  obtain ⟨R₂, hR₂_sep⟩ := (hf_sep j).2.2 (V i) ((v i).vcomp (f i))
  obtain ⟨eR, heR⟩ := space_representation_iso_over_base R₁ R₂
  have hR₂_et : HoldsViaSome @Etale R₂.toBase := by
    obtain ⟨π, hπ⟩ := hR₁_et
    refine ⟨⟨π.U, π.a ≫ eR.hom, π.isEtaleAtlas.comp_iso eR⟩, ?_⟩
    simpa [Category.assoc, heR] using hπ
  obtain ⟨S, eS, q, hq, hq_et, hq_sep⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_algSpaceScheme
      (V i) R₂.space R₂.isAlgebraicSpace R₂.toBase hR₂_et hR₂_sep
  obtain ⟨s, hCart⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_baseChange
      X (W i) (W j) (f i) (f j) (V i) (v i) R₂ S eS q hq
  have hmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      (s.vcomp fst) ((ofPresheafHom (yoneda.map q)).vcomp (v i))) := by
    obtain ⟨e⟩ := hCart.twoCell
    exact ⟨e.hom.as⟩
  have hs_rep : IsRepresentableWith
      (fun Y T (r : Y ⟶ yoneda.obj T) =>
        ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ r = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
      (F := (schemeStack S).toSchPseudofunctor) (G := Wij.toSchPseudofunctor) s :=
    wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_presentationProperties
      (W i) (V i) (hV i) (v i) hv_rep Wij fst S q s hCart
  -- Step 2: Finite locally free groupoid scheme `G` on `S` representing `s`-isomorphisms.
  obtain ⟨B, G, eU, hfin_source, hfin_target, hrep⟩ :=
    glue_wellNighAffine_coarseSpaces_relationChartPresentation_groupoid Wij S s (fun T t => by
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, _⟩ := hs_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp⟩)
  have : Stacks.Morphisms.IsFiniteLocallyFree G.source.left := hfin_source
  have : Stacks.Morphisms.IsFiniteLocallyFree G.target.left := hfin_target
  have : IsAffine (V i) := hV i
  have : Etale q := hq_et
  have : IsSeparated q := hq_sep
  have : Etale (eU.hom ≫ q) := inferInstance
  have : IsSeparated (eU.hom ≫ q) := inferInstance
  have : LocallyQuasiFinite (eU.hom ≫ q) := inferInstance
  have : LocallyOfFiniteType (eU.hom ≫ q) := inferInstance
  -- Step 3: Cover `S` by `s`-saturated affine opens indexed by `K = S.carrier`.
  have hcover : ∀ x : S.carrier,
      ∃ Wopen : G.objects.left.Opens,
        Stacks.Groupoids.IsInvariantOpen G Wopen ∧
        IsAffineOpen Wopen ∧
        eU.inv.base x ∈ Wopen := fun x =>
    Stacks.AlgebraicGeometry.GroupoidScheme.exists_isInvariantOpen_isAffineOpen_mem_of_quasiFinite
      G (eU.hom ≫ q) (eU.inv.base x)
  choose Wopen hWinv hWaff hxW using hcover
  let K : Type u := S.carrier
  let A : K → Scheme.{u} := fun k => (Wopen k).toScheme
  let hA : ∀ k, IsAffine (A k) := fun k => hWaff k
  let ι : ∀ k, A k ⟶ S := fun k => (Wopen k).ι ≫ eU.hom
  have hι_open : ∀ k, IsOpenImmersion (ι k) := fun k => inferInstance
  have hι_cov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x := by
    intro x
    refine ⟨x, ⟨eU.inv.base x, hxW x⟩, ?_⟩
    change eU.hom.base (eU.inv.base x) = x
    have hcomp : (eU.inv ≫ eU.hom).base x = x := by
      rw [eU.inv_hom_id]
      rfl
    exact hcomp
  have hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂) := by
    intro k T u₁ u₂ hiso
    have key : ∀ u : T ⟶ S,
        (∃ w : T ⟶ A k, w ≫ ι k = u) ↔
          Set.range ⇑(u ≫ eU.inv) ⊆ ↑(Wopen k) := by
      intro u
      rw [← Stacks.AlgebraicGeometry.Scheme.Opens.exists_comp_ι_eq_iff_range_subset (Wopen k)
        (u ≫ eU.inv)]
      constructor
      · rintro ⟨w, hw⟩
        exact ⟨w, by rw [← hw]; simp [ι, Category.assoc]⟩
      · rintro ⟨l, hl⟩
        exact ⟨l, by rw [← Category.assoc, hl]; simp [Category.assoc]⟩
    rw [key u₁, key u₂]
    obtain ⟨wR, hw1, hw2⟩ := hrep T u₁ u₂ hiso
    have hinv := fun r => Stacks.AlgebraicGeometry.mem_invariantSet_source_iff_target G (hWinv k) r
    have e1 : ∀ θ : T, (u₁ ≫ eU.inv).base θ = G.source.left.base (wR.base θ) := by
      intro θ; rw [← hw1]; rfl
    have e2 : ∀ θ : T, (u₂ ≫ eU.inv).base θ = G.target.left.base (wR.base θ) := by
      intro θ; rw [← hw2]; rfl
    constructor
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e2 θ]
      exact (hinv (wR.base θ)).mp (hsub ⟨θ, by rw [e1 θ]⟩)
    · intro hsub x hx
      obtain ⟨θ, hθ⟩ := hx
      rw [← hθ, e1 θ]
      exact (hinv (wR.base θ)).mpr (hsub ⟨θ, by rw [e2 θ]⟩)
  -- Step 4: Construct the open substacks `O k` of `Wij` for each saturated affine open `A k`.
  have hsubstack : ∀ k : K,
      ∃ (Ok : StackInGroupoids.{u})
        (ok : StackInGroupoids.Hom Ok Wij)
        (ak : StackInGroupoids.Hom (schemeStack (A k)) Ok),
        HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) ak
          (ofPresheafHom (yoneda.map (ι k))) ok s ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Wij),
          ∃ (R : SpaceRep ok t) (Z : Scheme.{u})
            (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p) ∧
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Ok),
          ∃ (R : SpaceRep ak t) (Z : Scheme.{u})
            (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
            e.hom ≫ R.toBase = yoneda.map p ∧
            IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) := by
    intro k
    have : (invariantAffineOpenQ Wij S s (A k) (ι k)).IsClosedUnderMapObj :=
      invariantAffineOpenQ_isClosedUnderMapObj Wij S s (A k) (ι k)
    have hStack := invariantAffineOpenQ_fullsubcategory_isStack Wij S s (A k) (ι k) (hι_open k)
    have hV0 : ∀ (a : LocallyDiscrete Scheme.{u}ᵒᵖ)
        (y : (schemeStack (A k)).toSchPseudofunctor.obj a),
        (invariantAffineOpenQ Wij S s (A k) (ι k)).prop a
          ((((ofPresheafHom (yoneda.map (ι k))).vcomp s).app a).toFunctor.obj y) :=
      fun a y => invariantAffineOpenQ_of_v0 Wij S s (A k) (ι k) (hsat k) a y
    let Ok : StackInGroupoids.{u} :=
      ⟨(invariantAffineOpenQ Wij S s (A k) (ι k)).fullsubcategory,
        objectProperty_fullsubcategory_isGroupoid Wij (invariantAffineOpenQ Wij S s (A k) (ι k)),
        hStack⟩
    let ok : StackInGroupoids.Hom Ok Wij := (invariantAffineOpenQ Wij S s (A k) (ι k)).ι
    let ak : StackInGroupoids.Hom (schemeStack (A k)) Ok :=
      HodgeAtoms.Stack.IntegralSubstack.fullSubstackLift (G := schemeStack (A k))
        (invariantAffineOpenQ Wij S s (A k) (ι k)) hStack
        ((ofPresheafHom (yoneda.map (ι k))).vcomp s) hV0
    have hcart_k : HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) ak
        (ofPresheafHom (yoneda.map (ι k))) ok s := by
      have : AlgebraicGeometry.IsOpenImmersion (ι k) := hι_open k
      have : Mono (ι k) := AlgebraicGeometry.IsOpenImmersion.mono (ι k)
      exact invariantAffineOpenSubstackData_cartesian Wij S s (A k) (ι k) hStack hV0
    have hfac : ∀ (T : Scheme.{u}) (y : Ok.toSchPseudofunctor.obj ⟨op T⟩)
        (S' : Scheme.{u}) (g : S' ⟶ T) (u : S' ⟶ S),
        Nonempty (((ok.app ⟨op S'⟩).toFunctor.obj
            ((Ok.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y)) ≅
          (((ofPresheafHom (yoneda.map u)).vcomp s).app
            ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
        ∃ w : S' ⟶ A k, w ≫ ι k = u := by
      intro T y S' g u hIso
      have h2 : Nonempty (((Wij.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj y.obj) ≅
          (((ofPresheafHom (yoneda.map u)).vcomp s).app
            ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) := hIso
      exact (invariantAffineOpenQ_prop.mp y.property) S' g u h2
    have hlift : ∀ (T : Scheme.{u}) (x : Wij.toSchPseudofunctor.obj ⟨op T⟩),
        (∀ (S' : Scheme.{u}) (g : S' ⟶ T) (u : S' ⟶ S),
          Nonempty (((Wij.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x) ≅
            (((ofPresheafHom (yoneda.map u)).vcomp s).app
              ⟨op S'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 S')))) →
          ∃ w : S' ⟶ A k, w ≫ ι k = u) →
        ∃ y : Ok.toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((ok.app ⟨op T⟩).toFunctor.obj y) ≅ x) := by
      intro T x hx
      exact ⟨⟨x, invariantAffineOpenQ_prop.mpr hx⟩, ⟨Iso.refl _⟩⟩
    have ho_rep :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_openImmersion
        Wij S s hs_rep (A k) (ι k) (hι_open k) (hsat k) Ok ok ak hcart_k hfac hlift
    have ha_rep :=
      wellNighAffine_coarse_among_spaces_factorization_atPoint_pullback_invariantAffine_openSubstack_presentation
        Wij S s hs_rep (A k) (ι k) Ok ok ak hcart_k
    refine ⟨Ok, ok, ak, hcart_k, ?_, ?_⟩
    · intro T t
      obtain ⟨R, Z, e, p, hp, hopen⟩ := ho_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hopen⟩
    · intro T t
      obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := ha_rep.2.2 T t
      exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩
  choose O o a hcart_O ho_O ha_O using hsubstack
  refine ⟨S, q, hq_et, hq_sep, s, hmod, ?_, K, A, hA, ι, hι_open, hι_cov, hsat,
    O, o, a, hcart_O, ho_O, ha_O⟩
  intro T t
  obtain ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩ := hs_rep.2.2 T t
  exact ⟨R, Z, e, p, hp, hfin, hflat, hlfp, hsurj⟩

end HodgeAtoms.Stack
