module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
public import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.stack_regular_closed_immersion_codimension.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.codimension_one_open.atlas_base_change
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas.is_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_smooth_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stack_atlas_flat_cover
import HodgeAtoms.Nodes.«def».stack_layer.closed_immersion_stack_hom_descent
import HodgeAtoms.Nodes.«def».stack_layer.regular_immersion_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt

/-! # The mixed quotient map of a regular closed immersion is a regular closed immersion -/

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

set_option backward.isDefEq.respectTransparency false

namespace HodgeAtoms.Stack

/-- The morphism of schemes under a section of the stack of a scheme. -/
local notation "pt" s:max => Pseudofunctor.ofPresheaf.objEquiv _ s

/-- In a 2-Cartesian square, an object of `C` lifts to the apex exactly when its image in `D`
lifts to `B`. -/
private theorem exists_left_iff {A B C D : StackInGroupoids.{u}}
    {top : StackInGroupoids.Hom A B} {left : StackInGroupoids.Hom A C}
    {right : StackInGroupoids.Hom B D} {bottom : StackInGroupoids.Hom C D}
    (hsq : IsTwoCartesian top left right bottom) (T : Scheme.{u})
    (c : C.toSchPseudofunctor.obj ⟨op T⟩) :
    (∃ a : A.toSchPseudofunctor.obj ⟨op T⟩, Nonempty ((left.app ⟨op T⟩).toFunctor.obj a ≅ c)) ↔
      ∃ b : B.toSchPseudofunctor.obj ⟨op T⟩,
        Nonempty ((right.app ⟨op T⟩).toFunctor.obj b ≅ (bottom.app ⟨op T⟩).toFunctor.obj c) := by
  obtain ⟨θ, hθ⟩ := hsq.exists_lift_isEquivalence
  constructor
  · rintro ⟨a, ⟨e⟩⟩
    exact ⟨(top.app ⟨op T⟩).toFunctor.obj a,
      ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp θ ⟨op T⟩)).app a ≪≫
        (bottom.app ⟨op T⟩).toFunctor.mapIso e⟩⟩
  · rintro ⟨b, ⟨e⟩⟩
    let z : CategoricalPullback (right.app ⟨op T⟩).toFunctor (bottom.app ⟨op T⟩).toFunctor :=
      ⟨b, c, e⟩
    let M := ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} right bottom top left θ).app
      ⟨op T⟩).toFunctor
    have : M.IsEquivalence := hθ (op T)
    exact ⟨M.objPreimage z, ⟨(CategoricalPullback.π₂ _ _).mapIso (M.objObjPreimageIso z)⟩⟩

/-- A scheme point lifts along a closed immersion exactly when its pullback of the ideal
vanishes. -/
private theorem comap_eq_comap_of_factor_iff {U P Q UQ V : Scheme.{u}} (j : U ⟶ P)
    [AlgebraicGeometry.IsClosedImmersion j] (i : UQ ⟶ Q) [AlgebraicGeometry.IsClosedImmersion i] (v : V ⟶ P) (w : V ⟶ Q)
    (h : ∀ (T : Scheme.{u}) (t : T ⟶ V),
      (∃ g : T ⟶ U, g ≫ j = t ≫ v) ↔ ∃ g : T ⟶ UQ, g ≫ i = t ≫ w) :
    j.ker.comap v = i.ker.comap w := by
  have factor : ∀ {X Y W : Scheme.{u}} (m : X ⟶ Y) [AlgebraicGeometry.IsClosedImmersion m] (a : W ⟶ Y),
      (∃ b : W ⟶ X, b ≫ m = a) ↔ m.ker ≤ a.ker := by
    intro X Y W m _ a
    constructor
    · rintro ⟨b, rfl⟩
      exact Scheme.Hom.le_ker_comp b m
    · intro h
      exact ⟨IsClosedImmersion.lift m a h, IsClosedImmersion.lift_fac _ _ _⟩
  have ker_le : ∀ {Y W : Scheme.{u}} (J : Y.IdealSheafData) (a : W ⟶ Y),
      J ≤ a.ker ↔ J.comap a = ⊥ := by
    intro Y W J a
    rw [← Scheme.IdealSheafData.map_bot, Scheme.IdealSheafData.le_map_iff_comap_le,
      le_bot_iff]
  have key : ∀ (T : Scheme.{u}) (t : T ⟶ V),
      (j.ker.comap v).comap t = ⊥ ↔ (i.ker.comap w).comap t = ⊥ := by
    intro T t
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, ← ker_le,
      ← ker_le, ← factor, ← factor]
    exact h T t
  have le : ∀ (I J : V.IdealSheafData), (∀ (T : Scheme.{u}) (t : T ⟶ V),
      I.comap t = ⊥ → J.comap t = ⊥) → J ≤ I := by
    intro I J hIJ
    have h₀ : I.comap I.subschemeι = ⊥ := by
      rw [← ker_le, I.ker_subschemeι]
    have h₁ := hIJ _ _ h₀
    rwa [← ker_le, I.ker_subschemeι] at h₁
  exact le_antisymm (le _ _ fun T t => (key T t).2) (le _ _ fun T t => (key T t).1)

/-- The mixed quotient map of a regular closed immersion of codimension `d` is one, when the
torsor is flat over the target and the smooth atlases of the mixed quotient are locally
Noetherian. -/
@[blueprint "stack_action_mixed_regular_immersion"]
theorem isStackRegularClosedImmersion_stackActionMixedQuotientMap {S : Scheme.{u}}
    (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (f : A.action ⟶ D.action)
    (B : Over S) (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hp : IsRepresentableWith (HoldsViaSome @Flat)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase (schemeStackMap P.E.hom)))
    (hnoeth : ∀ a : SmoothAtlas (stackActionMixedQuotient G Y D B P).X.toSchPseudofunctor,
      IsLocallyNoetherian a.U)
    (d : ℕ)
    (hj : IsStackRegularClosedImmersionOfCodimension d
      (coherentActionUnderlyingMap G X A Y D f).left) :
    IsStackRegularClosedImmersionOfCodimension d
      (stackActionMixedQuotientMap G X A B P Y D f).left := by
  rw [isStackRegularClosedImmersionOfCodimension_iff] at hj ⊢
  obtain ⟨k, t, kY, t0, sq, hunit, ht, hkt, hlift⟩ :=
    stackActionQuotientMap_unit_isTwoCartesian_forget G X Y A D f
  have hq := isClosedImmersion_of_isTwoCartesian_of_locallyLiftable sq hlift hj.1
  have hsqm := stackActionMixedQuotientMapAlong_isTwoCartesian G X A
    (Classical.choose (torsor_classifyingMap_exists G.X B P)) Y D f
  have hm : IsClosedImmersion (stackActionMixedQuotientMap G X A B P Y D f).left := by
    rw [stackActionMixedQuotientMap_eq]
    exact (isClosedImmersion_iff_isRepresentableWith _).2
      (isRepresentableWith_fst_of_isTwoCartesian hsqm
        ((isClosedImmersion_iff_isRepresentableWith _).1 hq))
  obtain ⟨b⟩ := hj.2.1
  refine ⟨hm, stackActionMixedQuotient_nonempty_smoothAtlas G Y D B P (SmoothAtlas.isAlgebraicStack _ b),
    fun a U jc _ q' hq' => ?_⟩
  have := hnoeth a
  suffices hreg : jc.ker.IsLocallyRegular d by
    have key : ∀ z : U, ∃ V : a.U.affineOpens, ∃ rs : List Γ(a.U, V),
        jc z ∈ (V : a.U.Opens) ∧ rs.length = d ∧
          RingTheory.Sequence.IsRegular Γ(a.U, V) rs ∧ Ideal.ofList rs = jc.ker.ideal V := by
      intro z
      obtain ⟨V, hz, rs, hlen, hrs, hspan⟩ :=
        Scheme.IdealSheafData.isLocallyRegular_iff.1 hreg (jc z) (Scheme.Hom.range_subset_ker_support jc ⟨z, rfl⟩)
      exact ⟨V, rs, hz, hlen, hrs, hspan.symm⟩
    refine ⟨⟨inferInstance, fun z => ?_⟩, key⟩
    obtain ⟨V, rs, hz, -, hrs, hspan⟩ := key z
    exact ⟨V, hz, rs, hrs, hspan⟩
  -- the trivialization of the mixed quotient
  obtain ⟨e, he, -, jmod, hjmod⟩ :=
    stackActionMixedQuotient_trivializes_of_unit G Y D B P kY t0 hunit ht
  let Y₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
  let mB := stackActionMixedQuotientToBase G Y D B P
  have hcartL := (stackTwoFibreProductCartesianCell mB.left (schemeStackMap P.π.left)).1
  have hflat : Flat P.π.left := P.isTorsor.isFlat
  have hlfp : LocallyOfFinitePresentation P.π.left := P.isTorsor.locallyOfFinitePresentation
  have hsurj : Surjective P.π.left := P.isTorsor.isSurjective
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have hfl : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation))
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} mB.left (schemeStackMap P.π.left)) := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcartL ?_
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left ⟨hflat, hlfp⟩
  have hsu : IsRepresentableWith (HoldsViaSome @Surjective)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} mB.left (schemeStackMap P.π.left)) := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcartL ?_
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left hsurj
  have : ∀ c, (e.app c).toFunctor.IsEquivalence := fun c => he c.as
  let E := CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence e
  let g := E.inv.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} mB.left
    (schemeStackMap P.π.left))
  have hgf := IsRepresentableWith.comp_equivalence E.symm hfl
  have hgs := IsRepresentableWith.comp_equivalence E.symm hsu
  -- the scheme covering `Y ×_S E` over the atlas of `Y`
  let β : b.U ⟶ S := yoneda.preimage (homOfStrongTrans (X := yoneda.obj b.U) (Y := yoneda.obj S)
    (b.map.vcomp Y₀.toBase))
  have hβ : schemeStackMap β = b.map.vcomp Y₀.toBase := by
    rw [schemeStackMap_def, yoneda.map_preimage]
    exact strongTrans_eq_of_pt fun T x => rfl
  let Q' : Scheme.{u} := Limits.pullback β P.E.hom
  let w : Q' ⟶ b.U := Limits.pullback.fst β P.E.hom
  let ε : Q' ⟶ P.E.left := Limits.pullback.snd β P.E.hom
  have hsquare : (schemeStackMap w).vcomp (b.map.vcomp Y₀.toBase) =
      (schemeStackMap ε).vcomp (schemeStackMap P.E.hom) := by
    rw [← hβ, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq]
    exact congrArg schemeStackMap Limits.pullback.condition
  have hassoc : ((schemeStackMap w).vcomp b.map).vcomp Y₀.toBase =
      (schemeStackMap ε).vcomp (schemeStackMap P.E.hom) := by
    refine Eq.trans (strongTrans_eq_of_pt fun T x => ?_) hsquare
    rfl
  have cell : @Iso ((schemeStack Q').toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (((schemeStackMap w).vcomp b.map).vcomp Y₀.toBase)
      ((schemeStackMap ε).vcomp (schemeStackMap P.E.hom)) := eqToIso hassoc
  let ρ := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} Y₀.toBase BP.toBase
    (schemeStackMap w ≫ b.map) (schemeStackMap ε) cell
  have hρ : IsTwoCartesian (A := schemeStack Q') (B := StackInGroupoids.twoFiberProduct Y₀.toBase
      BP.toBase) ρ (schemeStackMap w)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y₀.toBase BP.toBase) b.map := by
    have hO : IsTwoCartesian (schemeStackMap ε) (schemeStackMap w) (schemeStackMap P.E.hom)
        (schemeStackMap β) :=
      schemePullbackIsTwoCartesian (IsPullback.of_hasPullback β P.E.hom).flip
    rw [hβ] at hO
    have htop : schemeStackMap ε =
        ρ.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Y₀.toBase BP.toBase) :=
      strongTrans_eq_of_pt fun T x => rfl
    exact isTwoCartesian_paste_cancel_scheme S htop rfl
      (isTwoCartesian_swap (stackTwoFibreProductCartesianCell Y₀.toBase BP.toBase).1) hO
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} Y₀.toBase BP.toBase
        (schemeStackMap w ≫ b.map) (schemeStackMap ε) cell)
  have hp' : IsRepresentableWith (HoldsViaSome @Flat)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y₀.toBase BP.toBase) := hp
  obtain ⟨V, v, w', hvf, hvl, hvs, hwf, hiso⟩ :=
    exists_flat_cover_of_smoothAtlas g _ hgf hgs hp' b a ρ w hρ
  -- the representation of the closed immersion over the atlas of `Y`
  obtain ⟨R₃, hR₃⟩ := IsClosedImmersion.exists_spaceRep hj.1 b.U b.map
  let UQ := hR₃.1.pullback (𝟙 (yoneda.obj b.U))
  let ιQ : UQ ⟶ b.U := hR₃.1.snd (𝟙 (yoneda.obj b.U))
  have sqp := hR₃.1.isPullback (𝟙 (yoneda.obj b.U))
  have : AlgebraicGeometry.IsClosedImmersion ιQ := hR₃.2 _ _ _ sqp
  have : IsIso (hR₃.1.fst (𝟙 (yoneda.obj b.U))) := sqp.isIso_fst_of_isIso
  let e₀ : yoneda.obj UQ ≅ R₃.space := asIso (hR₃.1.fst (𝟙 (yoneda.obj b.U)))
  have h₀ : yoneda.preimage (e₀.hom ≫ R₃.toBase) = ιQ := by
    apply yoneda.map_injective
    rw [yoneda.map_preimage]
    exact sqp.w.trans (Category.comp_id _)
  have sqQ := spaceRep_isTwoCartesian _ b.map R₃ e₀
  rw [h₀] at sqQ
  have hregQ : ιQ.ker.IsLocallyRegular d := by
    have h := hj.2.2 b UQ ιQ _ sqQ
    rw [Scheme.IdealSheafData.isLocallyRegular_iff]
    intro y hy
    obtain ⟨z, rfl⟩ : y ∈ Set.range ιQ := by
      have : y ∈ closure (Set.range ιQ) := by rwa [← Scheme.Hom.support_ker]
      rwa [ιQ.isClosedEmbedding.isClosed_range.closure_eq] at this
    obtain ⟨V₀, rs, hz, hlen, hrs, hspan⟩ := h.2 z
    exact ⟨V₀, hz, rs, hlen, hrs, hspan.symm⟩
  have hpull := isLocallyRegular_comap_of_flat (w' ≫ w) ιQ.ker d hregQ
  have hideal : jc.ker.comap v = ιQ.ker.comap (w' ≫ w) := by
    refine comap_eq_comap_of_factor_iff jc ιQ v (w' ≫ w) fun T h => ?_
    obtain ⟨i₁⟩ := hiso T h
    let c : (schemeStack a.U).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨h ≫ v⟩⟩
    let cQ : (schemeStack b.U).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨h ≫ w' ≫ w⟩⟩
    have h₁ : (∃ g : T ⟶ U, g ≫ jc = h ≫ v) ↔
        ∃ u : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((schemeStackMap jc).app ⟨op T⟩).toFunctor.obj u ≅ c) := by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨⟨g⟩⟩, ⟨eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hg)⟩⟩
      · rintro ⟨u, ⟨i⟩⟩
        exact ⟨pt u, Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj a.U) i.hom⟩
    have h₂ : (∃ g : T ⟶ UQ, g ≫ ιQ = h ≫ w' ≫ w) ↔
        ∃ u : (schemeStack UQ).toSchPseudofunctor.obj ⟨op T⟩,
          Nonempty (((schemeStackMap ιQ).app ⟨op T⟩).toFunctor.obj u ≅ cQ) := by
      constructor
      · rintro ⟨g, hg⟩
        exact ⟨⟨⟨g⟩⟩, ⟨eqToIso (congrArg (fun m => ULift.up (Discrete.mk m)) hg)⟩⟩
      · rintro ⟨u, ⟨i⟩⟩
        exact ⟨pt u, Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj b.U) i.hom⟩
    have i₂ : Nonempty (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (stackActionQuotientForget G Y D).left
          (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app ⟨op T⟩).toFunctor.obj
          ((a.map.app ⟨op T⟩).toFunctor.obj c) ≅
        (t.app ⟨op T⟩).toFunctor.obj ((b.map.app ⟨op T⟩).toFunctor.obj cQ)) := by
      let z := (ρ.app ⟨op T⟩).toFunctor.obj ⟨⟨h ≫ w'⟩⟩
      let l := (E.inv.app ⟨op T⟩).toFunctor.obj z
      have := hjmod ⟨op T⟩
      let α := (Cat.Hom.toNatIso (asIso (jmod.app ⟨op T⟩))).app l
      let θ := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp E.counit ⟨op T⟩)).app z
      have hz : ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y₀.toBase BP.toBase).app
          ⟨op T⟩).toFunctor.obj z = (b.map.app ⟨op T⟩).toFunctor.obj cQ :=
        congrArg (b.map.app ⟨op T⟩).toFunctor.obj
          (congrArg (fun m => ULift.up (Discrete.mk m)) (Category.assoc h w' w))
      obtain ⟨δ⟩ := hkt T ((b.map.app ⟨op T⟩).toFunctor.obj cQ)
      exact ⟨((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
          (stackActionQuotientForget G Y D).left
          (Classical.choose (torsor_classifyingMap_exists G.X B P)).left).app
            ⟨op T⟩).toFunctor.mapIso i₁ ≪≫ α.symm ≪≫
        (kY.app ⟨op T⟩).toFunctor.mapIso
          (((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Y₀.toBase BP.toBase).app
            ⟨op T⟩).toFunctor.mapIso θ ≪≫ eqToIso hz) ≪≫ δ⟩
    obtain ⟨i₂⟩ := i₂
    have hsqm' : IsTwoCartesian (stackActionMixedQuotientMap G X A B P Y D f).left
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G X A).left
          (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} (stackActionQuotientForget G Y D).left
          (Classical.choose (torsor_classifyingMap_exists G.X B P)).left)
        (stackActionQuotientMap G X Y A D f).left := by
      rw [stackActionMixedQuotientMap_eq]
      exact hsqm
    refine h₁.trans ((exists_left_iff hq' T c).trans (Iff.trans ?_
      ((exists_left_iff sqQ T cQ).symm.trans h₂.symm)))
    refine (exists_left_iff (isTwoCartesian_swap hsqm') T _).trans
      (Iff.trans ?_ (exists_left_iff sq T _).symm)
    exact ⟨fun ⟨z, ⟨i⟩⟩ => ⟨z, ⟨i ≪≫ i₂⟩⟩, fun ⟨z, ⟨i⟩⟩ => ⟨z, ⟨i ≪≫ i₂.symm⟩⟩⟩
  exact isLocallyRegular_of_comap_of_flat v jc.ker d (hideal ▸ hpull)

end HodgeAtoms.Stack
