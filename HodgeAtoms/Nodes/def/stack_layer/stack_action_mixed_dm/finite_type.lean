module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_quotient
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_dm.finite_type_cover
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_atlas
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.primary_correlator.scheme_stack_over_dm_ft
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_of_comp
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.is_representable_with_fst
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.artin_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_common_refinement
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-! # The mixed quotient of a finite type stack is of finite type -/

public section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- The inverse of an equivalence of pseudofunctors is an equivalence on every fibre. -/
private theorem isFiberwiseEquiv_inv_of_equivalence {X Y : StackInGroupoids.{u}}
    (e : X ⟶ Y) (he : ∀ U : Scheme.{u}ᵒᵖ, (e.app ⟨U⟩).toFunctor.IsEquivalence) :
    ∃ e' : Y ⟶ X, StackInGroupoids.Hom.IsFiberwiseEquiv e' ∧
      ∀ (U : Scheme.{u}ᵒᵖ) (y : Y.toSchPseudofunctor.obj ⟨U⟩),
        Nonempty ((e.app ⟨U⟩).toFunctor.obj ((e'.app ⟨U⟩).toFunctor.obj y) ≅ y) := by
  have : ∀ a, (e.app a).toFunctor.IsEquivalence := fun a => he a.as
  let E := CategoryTheory.Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
    (show X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from e)
  let e' : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor := E.inv
  have comp : ∀ {F G : SchPseudofunctor.{u}} {s t : F ⟶ G} (i : s ≅ t) (U : Scheme.{u}ᵒᵖ),
      Nonempty ((s.app ⟨U⟩).toFunctor ≅ (t.app ⟨U⟩).toFunctor) := fun i U =>
    ⟨Cat.Hom.toNatIso
      { hom := i.hom.as.app ⟨U⟩
        inv := i.inv.as.app ⟨U⟩
        hom_inv_id := congrArg (fun m => m.as.app ⟨U⟩) i.hom_inv_id
        inv_hom_id := congrArg (fun m => m.as.app ⟨U⟩) i.inv_hom_id }⟩
  have hunit : 𝟙 X.toSchPseudofunctor ≅ E.hom ≫ e' := E.unit
  have hcounit : e' ≫ E.hom ≅ 𝟙 Y.toSchPseudofunctor := E.counit
  refine ⟨e', (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => ?_, fun U y => ?_⟩
  · obtain ⟨n₁⟩ := comp hcounit.symm (op U)
    obtain ⟨n₂⟩ := comp hunit.symm (op U)
    exact (CategoryTheory.Equivalence.mk (e'.app ⟨op U⟩).toFunctor (e.app ⟨op U⟩).toFunctor
      n₁ n₂).isEquivalence_functor
  · obtain ⟨n₁⟩ := comp hcounit U
    exact ⟨n₁.app y⟩

/-- The mixed quotient of a finite type stack along a torsor over a finite type base scheme is of
finite type. -/
@[blueprint "stack_action_mixed_finite_type"]
theorem stackActionMixedQuotient_isFiniteTypeStack {S : Scheme.{u}} [CompactSpace S]
    [QuasiSeparatedSpace S] (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (B : Over S) [IsSeparated B.hom] [LocallyOfFiniteType B.hom] [QuasiCompact B.hom]
    (P : QuotientStackObj G.X (Over.mk (𝟙 S)) B)
    (hM : IsAlgebraicStack (stackActionMixedQuotient G X A B P).X)
    (hY : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (StackOver.ofSlice X.val X.property.1 X.property.2)) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (stackActionMixedQuotient G X A B P) := by
  let Y := StackOver.ofSlice X.val X.property.1 X.property.2
  let BP := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map P.E.hom))
  let BB := StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B.hom))
  let bp : StackOver.Hom BP BB := StackOver.Hom.mk' (schemeStackMap P.π.left)
    (fun T x => by
      change (pt (yoneda.obj P.E.left) x ≫ P.π.left) ≫ B.hom =
        pt (yoneda.obj P.E.left) x ≫ P.E.hom
      rw [Category.assoc, P.π.w])
  let m := stackActionMixedQuotientToBase G X A B P
  obtain ⟨e, he, i, hi⟩ := stackActionMixedQuotient_trivializes G X A B P
  change StackInGroupoids.Hom (StackOver.twoFibreProduct m bp).X
    (StackInGroupoids.twoFiberProduct Y.toBase BP.toBase) at e
  -- the torsor is of finite type over the base
  have := P.isTorsor
  have : IsAffineHom P.π.left := fppfTorsor_isAffineHom (G := G.X) P.π
  have hflat : Flat P.π.left := P.isTorsor.isFlat
  have hlfp : LocallyOfFinitePresentation P.π.left := P.isTorsor.locallyOfFinitePresentation
  have hsurj : Surjective P.π.left := P.isTorsor.isSurjective
  have hEhom : P.E.hom = P.π.left ≫ B.hom := (Over.w P.π).symm
  have : IsSeparated P.E.hom := by rw [hEhom]; infer_instance
  have : LocallyOfFiniteType P.E.hom := by rw [hEhom]; infer_instance
  have : QuasiCompact P.E.hom := by rw [hEhom]; infer_instance
  let St : StackOver S := ⟨schemeStack (Over.mk (𝟙 S)).left, schemeStackMap (Over.mk (𝟙 S)).hom⟩
  have : IsSeparated (Over.mk (𝟙 S)).hom := by change IsSeparated (𝟙 S); infer_instance
  have : LocallyOfFiniteType (Over.mk (𝟙 S)).hom := by
    change LocallyOfFiniteType (𝟙 S); infer_instance
  have : QuasiCompact (Over.mk (𝟙 S)).hom := by change QuasiCompact (𝟙 S); infer_instance
  have hSt := schemeStackOver_dm_ft (Over.mk (𝟙 S))
  have hE := schemeStackOver_dm_ft P.E
  have hBPeq : (⟨schemeStack P.E.left, schemeStackMap P.E.hom⟩ : StackOver S) = BP := by
    have h : (schemeStackMap P.E.hom : StackInGroupoids.Hom (schemeStack P.E.left)
        (schemeStack S)) = BP.toBase := by
      apply strongTrans_eq_of_pt
      intro T x
      refine Eq.trans ?_ (StackOver.ofAlgSpace_str
        (Over.mk (AlgSpace.ofScheme.map P.E.hom)) x).symm
      rw [schemeStackMap_def]
      rfl
    exact congrArg (StackOver.mk (schemeStack P.E.left)) h
  have hBPft : dmFiniteTypeProperStacks.IsFiniteTypeStack BP := hBPeq ▸ hE.2.2
  have hpt : ∀ {T : Scheme.{u}} (z : (schemeStack S).toSchPseudofunctor.obj (.mk (op T))),
      St.str z = pt (yoneda.obj S) z := by
    intro T z
    change pt (yoneda.obj S) (((schemeStackMap (𝟙 S)).app (.mk (op T))).toFunctor.obj z) = _
    rw [schemeStackMap_def]
    change pt (yoneda.obj S) z ≫ 𝟙 S = _
    rw [Category.comp_id]
  let f : StackOver.Hom Y St := StackOver.Hom.mk' Y.toBase (fun T x => hpt _)
  let g : StackOver.Hom BP St := StackOver.Hom.mk' BP.toBase (fun T x => hpt _)
  obtain ⟨V, hVqc, hVlft⟩ := twoFibreProduct_existsFiniteAtlas f g hSt.1 hSt.2.1 hY hBPft
  have : CompactSpace V.U := by
    have := hVqc
    exact QuasiCompact.compactSpace_of_compactSpace
      ((StackOver.twoFibreProduct f g).str ((V.map.app (.mk (op V.U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (V.U ⟶ V.U)) from ⟨⟨𝟙 V.U⟩⟩)))
  -- transport the atlas of the product to a cover of the mixed quotient
  let L := StackInGroupoids.twoFiberProduct m.left bp.left
  let R := StackInGroupoids.twoFiberProduct Y.toBase BP.toBase
  let e₀ : L ⟶ R := e
  obtain ⟨e', he', hee'⟩ := isFiberwiseEquiv_inv_of_equivalence e₀ he
  let V₀ : (schemeStack V.U).toSchPseudofunctor ⟶ R.toSchPseudofunctor := V.map
  let e₁ : R.toSchPseudofunctor ⟶ L.toSchPseudofunctor := e'
  let a : (schemeStack V.U).toSchPseudofunctor ⟶ L.toSchPseudofunctor := V₀.vcomp e₁
  let p : L.toSchPseudofunctor ⟶ (stackActionMixedQuotient G X A B P).X.toSchPseudofunctor :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m.left bp.left
  have hid : ∀ (Q : MorphismProperty Scheme.{u}) [Q.ContainsIdentities] (Z : Scheme.{u}),
      (∀ h : Q (𝟙 Z), HoldsViaSome Q (yoneda.map (𝟙 Z))) → HoldsViaSome Q (𝟙 (yoneda.obj Z)) := by
    intro Q _ Z h
    rw [← yoneda.map_id]
    exact h (Q.id_mem Z)
  have he'sm : IsRepresentableWith (HoldsViaSome @Smooth) e₁ :=
    IsRepresentableWith.of_fiberwiseEquiv e' he' _ (fun Z => by
      rw [← yoneda.map_id]
      exact (scheme_agreement (𝟙 Z)).1.2 inferInstance)
  have he'su : IsRepresentableWith (HoldsViaSome @Surjective) e₁ :=
    IsRepresentableWith.of_fiberwiseEquiv e' he' _ (fun Z => by
      rw [← yoneda.map_id]
      exact (scheme_agreement (𝟙 Z)).2.1.2 inferInstance)
  have hasm : IsRepresentableWith (HoldsViaSome @Smooth) a :=
    compositionRepresentable_of_comp (fun k l hk hl => by
      have : Smooth k := hk
      have : Smooth l := hl
      exact show Smooth (k ≫ l) by infer_instance) V₀ e₁ V.isSmooth he'sm
  have hasu : IsRepresentableWith (HoldsViaSome @Surjective) a :=
    compositionRepresentable_of_comp (fun k l hk hl => by
      have : Surjective k := hk
      have : Surjective l := hl
      exact show Surjective (k ≫ l) by infer_instance) V₀ e₁ V.isSurjective he'su
  have hcart := (stackTwoFibreProductCartesianCell m.left bp.left).1
  have : (@Flat ⊓ @LocallyOfFinitePresentation : MorphismProperty Scheme.{u}).IsStableUnderBaseChange :=
    MorphismProperty.IsStableUnderBaseChange.inf
  have hfl : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) p := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcart ?_
    change IsRepresentableWith _ (schemeStackMap P.π.left)
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left ⟨hflat, hlfp⟩
  have hsu : IsRepresentableWith (HoldsViaSome @Surjective) p := by
    refine isRepresentableWith_fst_of_isTwoCartesian hcart ?_
    change IsRepresentableWith _ (schemeStackMap P.π.left)
    rw [schemeStackMap_def]
    exact schemeMap_isRepresentableWith P.π.left hsurj
  let q : (schemeStack V.U).toSchPseudofunctor ⟶
      (stackActionMixedQuotient G X A B P).X.toSchPseudofunctor := a.vcomp p
  have hqfl : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) q :=
    compositionRepresentable_of_comp (fun k l hk hl => by
      have : Smooth k := hk
      have : Flat l := hl.1
      have : LocallyOfFinitePresentation l := hl.2
      exact ⟨show Flat (k ≫ l) by infer_instance,
        show LocallyOfFinitePresentation (k ≫ l) by infer_instance⟩) a p hasm hfl
  have hqsu : IsRepresentableWith (HoldsViaSome @Surjective) q :=
    compositionRepresentable_of_comp (fun k l hk hl => by
      have : Surjective k := hk
      have : Surjective l := hl
      exact show Surjective (k ≫ l) by infer_instance) a p hasu hsu
  refine isFiniteTypeStack_of_flat_cover _ hM q hqfl hqsu ?_
  -- the structure map of the cover is that of the atlas of the product
  let o₀ : ULift.{u + 1} (Discrete (V.U ⟶ V.U)) := ⟨⟨𝟙 V.U⟩⟩
  let v := (V₀.app (.mk (op V.U))).toFunctor.obj o₀
  let l := (e₁.app (.mk (op V.U))).toFunctor.obj v
  let r := (e₀.app (.mk (op V.U))).toFunctor.obj l
  obtain ⟨c⟩ := hee' (op V.U) v
  have h1 : Y.str r.fst = Y.str v.fst :=
    hom_eq (yoneda.obj S) ((Y.toBase.app (.mk (op V.U))).toFunctor.map c.hom.fst)
  have h2 : Y.str r.fst = BP.str r.snd := hom_eq (yoneda.obj S) r.iso.hom
  have h3 : BP.str r.snd = BP.str l.snd := by
    have := hi (.mk (op V.U))
    exact hom_eq (yoneda.obj S) ((BP.toBase.app (.mk (op V.U))).toFunctor.map
      (((Cat.Hom.toNatIso (asIso (i.app (.mk (op V.U))))).app l).hom))
  have h4 : (stackActionMixedQuotient G X A B P).str l.fst = BP.str l.snd := by
    rw [← m.str_app _ l.fst, ← bp.str_app _ l.snd]
    exact hom_eq (yoneda.obj S) ((BB.toBase.app (.mk (op V.U))).toFunctor.map l.iso.hom)
  have h5 : (stackActionMixedQuotient G X A B P).str
      ((q.app (.mk (op V.U))).toFunctor.obj o₀) = Y.str v.fst := by
    change (stackActionMixedQuotient G X A B P).str l.fst = _
    rw [h4, ← h3, ← h2, h1]
  change LocallyOfFiniteType ((stackActionMixedQuotient G X A B P).str
    ((q.app (.mk (op V.U))).toFunctor.obj o₀))
  rw [h5]
  exact hVlft

end HodgeAtoms.Stack
