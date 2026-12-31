module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.fin_indexed_product_step
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation.api
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.closed_substack_point_generic_of_atlas_closure
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.dimension_over_field
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_component_generic_witness
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.dm_integral_substack_generic_point_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Cycle.Support
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.points_map_of_scheme
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle.api
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_surjective.nonnegative_cycle_trivial_bundle_rank_one_cover_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.cycle_basis_unique_substack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.etale_chart_stalk_length_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.scheme_prerequisites.generic_component_cycle_public.genericComponentLengthCycle.api
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.NumberTheory.NumberField.Basic

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Order TauCeti.AlgebraicGeometry HodgeAtoms.Chow
open TauCeti.AlgebraicGeometry.Chow TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

/-- Reassociate a composite and whisker an isomorphism on its right-hand part. -/
private theorem assocWhiskerIso {C : Type*} [Bicategory C] {A B D E : C}
    (p : A ⟶ B) (q : B ⟶ D) (r : D ⟶ E) (s : B ⟶ E) (e : q ≫ r ≅ s) :
    Nonempty ((p ≫ q) ≫ r ≅ p ≫ s) :=
  ⟨Bicategory.associator p q r ≪≫ Bicategory.whiskerLeftIso p e⟩

/-- A scheme pullback presents the stack pullback after replacing one factor by an equivalent stack. -/
private theorem schemePullbackChart {U V D : Scheme.{u}} (f : U ⟶ V) (j : D ⟶ V)
    {W : StackInGroupoids.{u}} (q : StackInGroupoids.Hom (schemeStack D) W)
    (hq : q.IsFiberwiseEquiv) (v : StackInGroupoids.Hom W (schemeStack V))
    (hqv : q.vcomp v = HodgeAtoms.schemeStackMap j) :
    let S := pullback f j
    ∃ (p : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} (HodgeAtoms.schemeStackMap f) v)),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor) (G := (schemeStack U).toSchPseudofunctor))
        (HodgeAtoms.schemeStackMap (pullback.fst f j))
        (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (HodgeAtoms.schemeStackMap f) v))) := by
  classical
  intro S
  let i : S ⟶ U := pullback.fst f j
  let fM := HodgeAtoms.schemeStackMap f
  haveI : ∀ a : LocallyDiscrete Scheme.{u}ᵒᵖ, (q.app a).toFunctor.IsEquivalence := by
    intro ⟨a⟩
    exact (StackInGroupoids.Hom.isFiberwiseEquiv_iff q).mp hq a.unop
  let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence q
  have he : e.hom ≫ v ≅ HodgeAtoms.schemeStackMap j := by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom]
    exact eqToIso hqv
  have hsq := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback f j)
  obtain ⟨cell, hcell⟩ := hsq.exists_lift_isEquivalence
  let p := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} fM
    (HodgeAtoms.schemeStackMap j) (HodgeAtoms.schemeStackMap i)
    (HodgeAtoms.schemeStackMap (pullback.snd f j)) cell
  obtain ⟨eP, _hfst, hsnd, _hcompat⟩ := twoFibreProductLeftEquiv
    (HodgeAtoms.schemeStackMap j) v fM e he
  let a := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} fM (HodgeAtoms.schemeStackMap j)
  let b := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} v fM
  let P : StackInGroupoids.{u} := StackInGroupoids.twoFiberProduct fM v
  let qP : StackInGroupoids.Hom (schemeStack S) P := ((p.vcomp a).vcomp eP.hom).vcomp b
  have hPE : ∀ T : Scheme.{u}, ((eP.hom.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence := by
    intro T
    exact (CategoryTheory.Equivalence.mk
      (eP.hom.app ⟨Opposite.op T⟩).toFunctor (eP.inv.app ⟨Opposite.op T⟩).toFunctor
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eP.unit ⟨Opposite.op T⟩))
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eP.counit ⟨Opposite.op T⟩))).isEquivalence_functor
  have hqP : qP.IsFiberwiseEquiv := by
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff qP).2
    intro T
    letI : ((p.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence := hcell (Opposite.op T)
    letI : ((a.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app fM (HodgeAtoms.schemeStackMap j) _
    letI : ((eP.hom.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence := hPE T
    letI : ((b.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence :=
      TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app v fM _
    change (((p.app ⟨Opposite.op T⟩).toFunctor ⋙ (a.app ⟨Opposite.op T⟩).toFunctor) ⋙
      (eP.hom.app ⟨Opposite.op T⟩).toFunctor ⋙ (b.app ⟨Opposite.op T⟩).toFunctor).IsEquivalence
    exact ((((p.app ⟨Opposite.op T⟩).toFunctor.asEquivalence.trans
      (a.app ⟨Opposite.op T⟩).toFunctor.asEquivalence).trans
      (eP.hom.app ⟨Opposite.op T⟩).toFunctor.asEquivalence).trans
      (b.app ⟨Opposite.op T⟩).toFunctor.asEquivalence).isEquivalence_functor
  have hIdE : ∀ T : Scheme.{u}, HoldsViaSome @Etale (𝟙 (yoneda.obj T)) := by
    intro T
    apply (holdsViaSome_iff_exists _).mpr
    refine ⟨⟨T, 𝟙 _, EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))⟩, ?_⟩
    simpa using (inferInstance : Etale (𝟙 T))
  have hIdS : ∀ T : Scheme.{u}, HoldsViaSome @Surjective (𝟙 (yoneda.obj T)) := by
    intro T
    apply (holdsViaSome_iff_exists _).mpr
    refine ⟨⟨T, 𝟙 _, EtaleAtlas.of_isIso (𝟙 (yoneda.obj T))⟩, ?_⟩
    simpa using (inferInstance : Surjective (𝟙 T))
  have hqe := IsRepresentableWith.of_fiberwiseEquiv qP hqP (HoldsViaSome @Etale) hIdE
  have hqs := IsRepresentableWith.of_fiberwiseEquiv qP hqP (HoldsViaSome @Surjective) hIdS
  have thin : ∀ (z : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (x y : (schemeStack U).toSchPseudofunctor.obj z) (k l : x ⟶ y), k = l := by
    intro ⟨z⟩ x y k l
    exact Subsingleton.elim (α := x.down ⟶ y.down) k l
  have hproj : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack S).toSchPseudofunctor) (G := (schemeStack U).toSchPseudofunctor))
      (HodgeAtoms.schemeStackMap i)
      (qP.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fM v)) := by
    refine Pseudofunctor.StrongTrans.isoMk ?_ ?_
    · intro z
      let A : Cat.{u, u + 1} := (schemeStack S).toSchPseudofunctor.obj z
      let C : Cat.{u, u + 1} := (schemeStack U).toSchPseudofunctor.obj z
      letI : Category.{u} A := Cat.str A
      letI : Category.{u} C := Cat.str C
      let F : A ⥤ C := ((HodgeAtoms.schemeStackMap i).app z).toFunctor
      let G : A ⥤ C := ((qP.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} fM v)).app z).toFunctor
      have eFG : F ≅ G := by
        refine NatIso.ofComponents (fun x => ?_) ?_
        · have h := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp hsnd z)).app
            ((a.app z).toFunctor.obj ((p.app z).toFunctor.obj x))
          exact h.symm
        · intro x y k
          exact thin z _ _ _ _
      exact @Cat.Hom.isoMk A C (Cat.str A) (Cat.str C) F G eFG
    · intro z z' w
      ext x
      exact thin z' _ _ _ _
  exact ⟨qP, hqe, hqs, ⟨hproj⟩⟩

/-- For a flat morphism of schemes `f : U ⟶ V` over a field, of pure relative dimension `r`,
whose stacks are separated finite-type Deligne–Mumford stacks: let `W` be an integral closed
substack of `h_V` of dimension `k` whose generic point is the point of `y : V`, and `Z` an
integral closed substack of `h_U` whose generic point is the point of `x : U`. Every generic
length `m` of the stack inverse image of `W` along `Z` (`HasFlatPullbackLength`) equals the
coefficient at `x` of the cycle `[f⁻¹(closure {y})]_{k+r}` of the scheme-theoretic inverse
image. -/
@[blueprint "stack_rational_flat_pullback_scheme_lengths"]
theorem rationalChowFlatPullback_scheme_lengths (K : Type u) [Field K] {U V : Scheme.{u}}
    [U.Over (Spec (.of K))] [V.Over (Spec (.of K))]
    [LocallyOfFiniteType (U ↘ Spec (.of K))] [LocallyOfFiniteType (V ↘ Spec (.of K))]
    [IsLocallyNoetherian U] [IsLocallyNoetherian V]
    (f : U ⟶ V) [f.IsOver (Spec (.of K))] [Flat f] (r : ℕ) [PureRelativeDimension r f]
    (k : ℤ) :
    let B := Spec (.of K)
    let X : StackOver B := ⟨schemeStack U,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (U ↘ B))⟩
    let Y : StackOver B := ⟨schemeStack V,
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map (V ↘ B))⟩
    ∀ (_hX : IsDeligneMumford X.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
      (_hY : IsDeligneMumford Y.X ∧
        dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
      (g : StackOver.Hom X Y),
      g.left = HodgeAtoms.Stack.ofPresheafHom (yoneda.map f) →
      ∀ (_hg : IsFlatMorphismDMStacks g.left) (_hr : IsPureRelativeDimensionDMStacks g.left r)
        (W : IntegralClosedSubstack Y), W.dimension = WithBot.some (Int.toNat k : ℕ∞) → 0 ≤ k →
      ∀ y : V, (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) W.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t →
          IsRepresentableWith (HoldsViaSome @Surjective) t →
          closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) y)} =
            Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver Y W.W).left))) →
      ∀ (Z : IntegralClosedSubstack X) (x : U),
        (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z.W.toStack),
          IsRepresentableWith (HoldsViaSome @Etale) t →
          IsRepresentableWith (HoldsViaSome @Surjective) t →
          closure {(StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)} =
            Set.range (StackPoints.ofScheme
              (t.vcomp (ClosedSubstack.inclusionOver X Z.W).left))) →
      ∀ m : ℚ, HasFlatPullbackLength g W Z m →
        m = ((closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι V y))
          (k + r) : AlgebraicCycle U ℤ) x : ℚ) := by
  classical
  intro B X Y hX hY g hg hgflat hgr W hW hk y hy Z x hx m hm
  obtain ⟨hcomp, A, hA, p, hp, hpsurj, a, ha, hgen, hlength⟩ :=
    (HasFlatPullbackLength_iff g W Z m).mp hm
  letI : IsLocallyNoetherian A := hA
  have hlength' : m =
      (((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) : ℚ) := by
    simpa only [SchemeFundamentalCyclePreparation.genericComponentLengthCycle_apply A a ha] using hlength
  let S := pullback f (AlgebraicGeometry.cycleComponentι V y)
  let i : S ⟶ U := pullback.fst f (AlgebraicGeometry.cycleComponentι V y)
  haveI : IsLocallyNoetherian S := LocallyOfFiniteType.isLocallyNoetherian i
  obtain ⟨W', eW', hW'dim, hW'map⟩ :=
    exists_integralClosedSubstack_of_closedSubscheme (K := K) hY (AlgebraicGeometry.cycleComponentι V y)
  let D := AlgebraicGeometry.cycleComponent V y
  let j : D ⟶ V := AlgebraicGeometry.cycleComponentι V y
  let q : StackInGroupoids.Hom (schemeStack D) W'.W.toStack := eW'.inv.left
  have hqequiv : q.IsFiberwiseEquiv := by
    apply (StackInGroupoids.Hom.isFiberwiseEquiv_iff q).2
    intro Q
    have h1 : q.vcomp eW'.hom.left =
        Pseudofunctor.StrongTrans.id (schemeStack D).toSchPseudofunctor :=
      congrArg (fun z => z.left) eW'.inv_hom_id
    have h2 : eW'.hom.left.vcomp q =
        Pseudofunctor.StrongTrans.id W'.W.toStack.toSchPseudofunctor :=
      congrArg (fun z => z.left) eW'.hom_inv_id
    have h1' : (q.app ⟨Opposite.op Q⟩).toFunctor ⋙
        (eW'.hom.left.app ⟨Opposite.op Q⟩).toFunctor = 𝟭 _ :=
      congrArg (fun z => (z.app ⟨Opposite.op Q⟩).toFunctor) h1
    have h2' : (eW'.hom.left.app ⟨Opposite.op Q⟩).toFunctor ⋙
        (q.app ⟨Opposite.op Q⟩).toFunctor = 𝟭 _ :=
      congrArg (fun z => (z.app ⟨Opposite.op Q⟩).toFunctor) h2
    exact (CategoryTheory.Equivalence.mk _ _ (eqToIso h1'.symm) (eqToIso h2')).isEquivalence_functor
  have hW'eq : W = W' := by
    apply rationalCycleBasisUniqueSubstack Y hY W W'
      (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) y) hy
    intro T t ht hs
    let φ := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor)
    have hqsurj : Function.Surjective (StackPoints.ofScheme q) :=
      stackPoints_ofScheme_surjective_of_isFiberwiseEquiv q hqequiv
    have htsmooth : IsRepresentableWith (HoldsViaSome @Smooth) t :=
      ⟨ht.1, ht.2.1, fun T a => (ht.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        infer_instance⟩
    have htsurj : Function.Surjective (StackPoints.ofScheme t) :=
      smoothAtlas_pointOfScheme_surjective W'.W.toStack ⟨T, t, htsmooth, hs⟩
    have hqpoint : ∀ d : D,
        StackPoints.ofScheme (q.vcomp (W'.W.inclusionOver Y).left) d = φ (j d) := by
      intro d
      rw [show q.vcomp (W'.W.inclusionOver Y).left = HodgeAtoms.schemeStackMap j from hW'map]
      calc
        StackPoints.ofScheme (HodgeAtoms.schemeStackMap j) d =
            StackPoints.ofScheme ((HodgeAtoms.schemeStackMap j).vcomp
              (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor)) d :=
          StackPoints.ofScheme_eq_of_modification
            (Pseudofunctor.StrongTrans.rightUnitor (HodgeAtoms.schemeStackMap j)).inv.as d
        _ = φ (j d) := StackPoints.ofScheme_precomp
          (Pseudofunctor.StrongTrans.id (schemeStack V).toSchPseudofunctor) j d
    have hrange : Set.range (StackPoints.ofScheme (t.vcomp (W'.W.inclusionOver Y).left)) =
        Set.range (StackPoints.ofScheme (q.vcomp (W'.W.inclusionOver Y).left)) := by
      ext z
      constructor
      · rintro ⟨a, rfl⟩
        obtain ⟨b, hb⟩ := hqsurj (StackPoints.ofScheme t a)
        refine ⟨b, ?_⟩
        rw [← ClosedSubstack.pointsMap_ofScheme Y W'.W D q b,
          ← ClosedSubstack.pointsMap_ofScheme Y W'.W T t a, hb]
      · rintro ⟨b, rfl⟩
        obtain ⟨a, ha⟩ := htsurj (StackPoints.ofScheme q b)
        refine ⟨a, ?_⟩
        rw [← ClosedSubstack.pointsMap_ofScheme Y W'.W T t a,
          ← ClosedSubstack.pointsMap_ofScheme Y W'.W D q b, ha]
    rw [hrange]
    have himage : Set.range (StackPoints.ofScheme (q.vcomp (W'.W.inclusionOver Y).left)) =
        φ '' closure ({y} : Set V) := by
      ext z
      constructor
      · rintro ⟨d, rfl⟩
        exact ⟨j d, (AlgebraicGeometry.range_cycleComponentι V y) ▸ ⟨d, rfl⟩, (hqpoint d).symm⟩
      · rintro ⟨v, hv, rfl⟩
        obtain ⟨d, hd⟩ : v ∈ Set.range j := (AlgebraicGeometry.range_cycleComponentι V y).symm ▸ hv
        exact ⟨d, (hqpoint d).trans (congrArg φ hd)⟩
    rw [himage, (isHomeomorph_stackPointsOfScheme_id V).image_closure]
    simp [φ]
  have hZdim := flat_pullback_dimension_over_field K hX hY g hgflat r hgr k W hW hk Z hcomp
  have hnonneg : 0 ≤ k + (r : ℤ) := by omega
  obtain ⟨Tz, tz, htz, hsz⟩ := Z.etaleAtlas_exists
  have hheight := (pointHeight_iff_substackDimension X hX (k + r)
    (StackPoints.ofScheme (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x)).2
      ⟨Z, Tz, tz, by simpa [hnonneg] using hZdim, htz, hsz, hx Tz tz htz hsz⟩
  obtain ⟨d, hdheight, hd⟩ := hheight
  have hxdim : x ∈ pointsOfDimension U (k + r) := by
    apply mem_pointsOfDimension.mpr
    refine ⟨d, ?_, hd⟩
    have hφ := (isHomeomorph_stackPointsOfScheme_id U).isClosedEmbedding.height_apply_eq_height x
    exact hφ.symm.trans hdheight
  have hchart : ∃ (b : S)
      (q : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (W.W.inclusionOver Y).left)),
      i b = x ∧ b ∈ genericPoints S ∧
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsSubstackGenericPointImage X.X Z.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X S
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (W.W.inclusionOver Y).left)) b) := by
    have hqdata : ∃ (q : (schemeStack S).toSchPseudofunctor.StrongTrans
        (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (W.W.inclusionOver Y).left)),
        IsRepresentableWith (HoldsViaSome @Etale) q ∧
        IsRepresentableWith (HoldsViaSome @Surjective) q ∧
        Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
          (F := (schemeStack S).toSchPseudofunctor) (G := X.X.toSchPseudofunctor))
          (HodgeAtoms.schemeStackMap i)
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (W.W.inclusionOver Y).left))) := by
      rw [hW'eq]
      have hg' : g.left = HodgeAtoms.schemeStackMap f := by
        rw [HodgeAtoms.schemeStackMap_def]
        exact hg
      rw [hg']
      exact schemePullbackChart f j q hqequiv (W'.W.inclusionOver Y).left hW'map

    obtain ⟨q, hqe, hqs, ⟨hqi⟩⟩ := hqdata
    obtain ⟨b, hb, Tb, tb, ab, hbg, hbi⟩ := atlas_generic_point hX hY g W Z hcomp S q hqe hqs
    let ξ := StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) x
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
      dmFiniteTypeProperStacks.pointsTopology X.X
    letI : TopologicalSpace (StackPoints Z.W.toStack) :=
      dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
    have htsmooth : IsRepresentableWith (HoldsViaSome @Smooth) tz :=
      ⟨htz.1, htz.2.1, fun T a => (htz.2.2 T a).imp fun R hR => hR.imp fun π hπ => by
        have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
        infer_instance⟩
    have htsurj : Function.Surjective (StackPoints.ofScheme tz) :=
      smoothAtlas_pointOfScheme_surjective Z.W.toStack ⟨Tz, tz, htsmooth, hsz⟩
    obtain ⟨w, hw⟩ : ξ ∈ Set.range
        (StackPoints.ofScheme (tz.vcomp (Z.W.inclusionOver X).left)) := by
      rw [← hx Tz tz htz hsz]
      exact subset_closure (Set.mem_singleton ξ)
    have hwobj : StackPoints.ofObj
        (((Z.W.inclusionOver X).left.app ⟨Opposite.op Tz⟩).toFunctor.obj
          ((tz.app ⟨Opposite.op Tz⟩).toFunctor.obj ⟨⟨𝟙 Tz⟩⟩)) w = ξ := by
      change StackPoints.ofObj (((tz.vcomp (Z.W.inclusionOver X).left).app
        ⟨Opposite.op Tz⟩).toFunctor.obj ⟨⟨𝟙 Tz⟩⟩) w = ξ
      rw [← StackPoints.ofScheme_eq_ofObj]
      exact hw
    have hwgen : IsGenericPoint (StackPoints.ofScheme tz w) Set.univ := by
      rw [StackPoints.ofScheme_eq_ofObj]
      exact ClosedSubstack.point_generic_of_atlas_closure X Z.W ξ tz htz hsz
        (hx Tz tz htz hsz) _ w hwobj
    have hbpred : IsSubstackGenericPointImage X.X Z.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X S
          (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
            (W.W.inclusionOver Y).left)) b) :=
      (isSubstackGenericPointImage_iff X.X Z.W _).mpr ⟨Tb, tb, ab, hbg, hbi⟩
    have hpts : StackPoints.ofScheme tb ab = StackPoints.ofScheme tz w :=
      integralSubstack_genericPoint_eq X Z tb ab
        (by
          have hbg' := hbg
          rw [dmFiniteTypeProperStacks_pointsTopology] at hbg'
          simpa only [dmFiniteTypeProperStacks_points_eq_stackPoints,
            dmFiniteTypeProperStacks_pointOfScheme] using hbg') tz w
        (by
          have hwgen' := hwgen
          change @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
            (StackPoints.ofScheme tz w) Set.univ at hwgen'
          rw [dmFiniteTypeProperStacks_pointsTopology] at hwgen'
          exact hwgen')
    have hpoint : dmFiniteTypeProperStacks.pointOfScheme X.X S
        (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
          (W.W.inclusionOver Y).left)) b = ξ := by
      have hmap : StackPoints.ofScheme (tb.vcomp (Z.W.inclusionOver X).left) ab = ξ :=
        (ClosedSubstack.pointsMap_ofScheme X Z.W Tb tb ab).symm.trans
          ((congrArg Z.W.pointsMap hpts).trans
            ((ClosedSubstack.pointsMap_ofScheme X Z.W Tz tz w).trans hw))
      exact hbi.symm.trans ((dmFiniteTypeProperStacks_pointOfScheme _ _).trans hmap)
    have hbx : i b = x := by
      apply (isHomeomorph_stackPointsOfScheme_id U).injective
      have hiPt : StackPoints.ofScheme (HodgeAtoms.schemeStackMap i) b =
          StackPoints.ofScheme (Pseudofunctor.StrongTrans.id
            (schemeStack U).toSchPseudofunctor) (i b) := by
        calc
          StackPoints.ofScheme (HodgeAtoms.schemeStackMap i) b =
              StackPoints.ofScheme ((HodgeAtoms.schemeStackMap i).vcomp
                (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor)) b :=
            StackPoints.ofScheme_eq_of_modification
              (Pseudofunctor.StrongTrans.rightUnitor (HodgeAtoms.schemeStackMap i)).inv.as b
          _ = _ := StackPoints.ofScheme_precomp
            (Pseudofunctor.StrongTrans.id (schemeStack U).toSchPseudofunctor) i b
      have hqPt : StackPoints.ofScheme (HodgeAtoms.schemeStackMap i) b =
          StackPoints.ofScheme (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
            g.left (W.W.inclusionOver Y).left)) b :=
        StackPoints.ofScheme_eq_of_modification hqi.hom.as b
      exact hiPt.symm.trans (hqPt.trans ((dmFiniteTypeProperStacks_pointOfScheme _ _).symm.trans hpoint))
    exact ⟨b, q, hbx, hb, hqe, hbpred⟩
  obtain ⟨b, q, hbx, hb, hq, hbgen⟩ := hchart
  have hbdim : b ∈ pointsOfDimension S (k + r) := by
    obtain ⟨d, hdheight, hd⟩ := mem_pointsOfDimension.mp hxdim
    apply mem_pointsOfDimension.mpr
    refine ⟨d, ?_, hd⟩
    rw [← i.height_apply_eq_height b, hbx]
    exact hdheight
  have hlen := etaleChartStalkLengthEq g W Z A hA p hp a ha hgen S
    (inferInstance : IsLocallyNoetherian S) q hq
    (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left (W.W.inclusionOver Y).left))
    ⟨Iso.refl _⟩ b hb hbgen
  have hcoeff := closedSubschemeCycle_apply_of_generic i (k + r) b hb hbdim
  have hcycle :
      (((Module.length (A.presheaf.stalk a) (A.presheaf.stalk a)).toNat : ℤ) : ℚ) =
        ((closedSubschemeCycle (pullback.fst f (AlgebraicGeometry.cycleComponentι V y))
          (k + r) : AlgebraicCycle U ℤ) x : ℚ) := by
    rw [← hbx, hcoeff]
    rw [hlen]
  exact hlength'.trans hcycle

end HodgeAtoms.Stack
