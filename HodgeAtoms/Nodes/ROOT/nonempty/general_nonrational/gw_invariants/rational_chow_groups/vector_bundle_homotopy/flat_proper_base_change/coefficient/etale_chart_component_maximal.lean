module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.substack_generic_point_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order_public.instPartialOrder
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.point_height_substack.etale_atlas_lift_generization
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_separated_dm_stack
import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.product_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.map_mem_of_field_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.integral_points_generic
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_embedding
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import StacksFrontier.AlgebraicGeometry.Properties.Dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_posets.order
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.IsContainedInInverseImage.api
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.two_fiber_product_pi1_fully_faithful
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.closed_substack_mem_of_points_eq

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- Maximality for the closure of the image of a generic point of an etale chart of
the inverse image: a larger integral closed substack contained in the inverse image
would give a proper generization of the chart generic point in the inverse image.
Step of `exists_inverseImageComponent_of_etale_chart_generic_point`. -/
@[blueprint "stack_etale_chart_maximal_of_generic_range"]
theorem le_inverseImageComponent_of_etale_chart_generic_point
    {B : Scheme.{u}} {X' X : StackOver B}
    (hX' : IsDeligneMumford X'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X')
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (f : StackOver.Hom X' X) (hf : IsFlatMorphismDMStacks f.left)
    (W : IntegralClosedSubstack X)
    (S : Scheme.{u}) (hS : IsLocallyNoetherian S)
    (q : (schemeStack S).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left (W.W.inclusionOver X).left))
    (hq : IsRepresentableWith (HoldsViaSome @Etale) q)
    (r : StackInGroupoids.Hom (schemeStack S) X'.X)
    (hr : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack S).toSchPseudofunctor)
        (G := X'.X.toSchPseudofunctor))
      r
      (q.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
        (W.W.inclusionOver X).left))))
    (c : S) (hc : c ∈ genericPoints S)
    (hgen : IsSubstackGenericPointImage X.X W.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X S (r.vcomp f.left) c))
    (Z Z' : IntegralClosedSubstack X')
    (hξ : @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology X'.X)
      (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c)
      (Set.range Z.W.pointsMap))
    (hZ' : IsContainedInInverseImage f.left W.W Z'.W)
    (hle : Z.W ≤ Z'.W) :
    Z'.W ≤ Z.W := by
  classical
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X'.X) :=
    dmFiniteTypeProperStacks.pointsTopology X'.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points X.X) :=
    dmFiniteTypeProperStacks.pointsTopology X.X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Z'.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Z'.W.toStack
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : Z.W.objects.IsClosedUnderMapObj := Z.W.isClosedUnderMapObj
  letI : Z'.W.objects.IsClosedUnderMapObj := Z'.W.isClosedUnderMapObj
  letI : W.W.objects.IsClosedUnderMapObj := W.W.isClosedUnderMapObj
  -- The generic point of `Z'`, and its image in `X'`.
  obtain ⟨η', hη'⟩ := integral_points_generic Z'
  obtain ⟨ιZ', hιZ', hιZ'_mk⟩ := Z'.W.exists_isClosedEmbedding_points
  have hιZ'_eq : ιZ' = Z'.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hιZ'_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hrange' : closure ({Z'.W.pointsMap η'} :
        Set (dmFiniteTypeProperStacks.points X'.X)) =
      Set.range Z'.W.pointsMap := by
    rw [← hιZ'_eq, ← Set.image_singleton, hιZ'.closure_image_eq, hη'.def, Set.image_univ]
  -- The chart point `ξ` lies in `Z'`: pick a point of `Z'` over it.
  have hξZ : dmFiniteTypeProperStacks.pointOfScheme X'.X S r c ∈
      Set.range Z.W.pointsMap := by
    have h := subset_closure (Set.mem_singleton
      (dmFiniteTypeProperStacks.pointOfScheme X'.X S r c))
    rwa [hξ.def] at h
  obtain ⟨ηZ, hηZ⟩ := hξZ
  obtain ⟨⟨SZ, hSZ, xZ⟩, hxZrep⟩ :=
    Quot.exists_rep (show StackPoints Z.W.toStack from ηZ)
  have hxZ' : Z'.W.objects.prop ⟨op SZ⟩ xZ.obj :=
    (ClosedSubstack.le_iff.mp hle) ⟨op SZ⟩ xZ.obj xZ.property
  obtain ⟨ιZ, hιZ, hιZ_mk⟩ := Z.W.exists_isClosedEmbedding_points
  have hιZ_eq : ιZ = Z.W.pointsMap := by
    funext q
    induction q using Quot.ind with
    | _ a => exact hιZ_mk ⟨a.S, a.isSpecOfField, a.x⟩
  have hηξ : Z'.W.pointsMap (show dmFiniteTypeProperStacks.points Z'.W.toStack from
        Quot.mk _ ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩) =
      dmFiniteTypeProperStacks.pointOfScheme X'.X S r c := by
    have e1 := hιZ'_mk ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩
    have e2 := hιZ_mk ⟨SZ, hSZ, xZ⟩
    rw [← hιZ'_eq, e1, ← e2, ← hηZ, hιZ_eq]
    exact congrArg Z.W.pointsMap hxZrep
  -- An étale atlas of `Z'`, a point over `ξ`, and a lifted generization.
  obtain ⟨U', p, hpE, hpS⟩ := Z'.etaleAtlas_exists
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    refine ⟨hpE.1, hpE.2.1, fun U'' u => ?_⟩
    obtain ⟨R, π, hπ⟩ := hpE.2.2 U'' u
    exact ⟨R, π, by have := hπ; infer_instance⟩
  obtain ⟨uξ, huξ⟩ := smoothAtlas_pointOfScheme_surjective Z'.W.toStack
    ⟨U', p, hsm, hpS⟩
    (show dmFiniteTypeProperStacks.points Z'.W.toStack from
      Quot.mk _ ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩)
  obtain ⟨u', hu'sp, hu'eq⟩ := etaleAtlas_lift_generization (Z'.W.toStackOver X')
    (closedSubstack_inherits_stack_properties X' Z') p hpE hpS uξ
    (show StackPoints (Z'.W.toStackOver X').X from η') (by
      have h1 : StackPoints.ofScheme p uξ =
          (show StackPoints (Z'.W.toStackOver X').X from
            Quot.mk _ ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩) := by
        rw [← dmFiniteTypeProperStacks_pointOfScheme]
        exact huξ
      have hmem : (show StackPoints (Z'.W.toStackOver X').X from
            Quot.mk _ ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩) ∈
          closure {(show StackPoints (Z'.W.toStackOver X').X from η')} := by
        have hcl : closure {(show StackPoints (Z'.W.toStackOver X').X from η')} =
            Set.univ := hη'.def
        rw [hcl]
        trivial
      have h2 := specializes_iff_mem_closure.mpr hmem
      exact h1.symm ▸ h2)
  -- The chart of `Z'` in `X'`, by `Z'` being contained in the inverse image.
  have hprop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack U').toSchPseudofunctor.obj T),
      W.W.objects.prop T
        ((((p.vcomp Z'.W.objects.ι).vcomp f.left).app T).toFunctor.obj w) := by
    intro T w
    have hw : Z'.W.objects.prop T
        (((p.vcomp Z'.W.objects.ι).app T).toFunctor.obj w) :=
      ((p.app T).toFunctor.obj w).property
    exact isContainedInInverseImage_apply hZ' T _ hw
  set a2 : StackInGroupoids.Hom (schemeStack U') W.W.toStack :=
    W.W.lift ((p.vcomp Z'.W.objects.ι).vcomp f.left) hprop with ha2
  have ha2ι : a2.vcomp W.W.objects.ι = (p.vcomp Z'.W.objects.ι).vcomp f.left :=
    ClosedSubstack.lift_comp_inclusion W.W _ hprop
  -- The fibre product over `B`, its first projection, and the lift of the atlas.
  set Zover : StackOver B :=
    StackOver.twoFibreProduct f (W.W.inclusionOver X) with hZoverdef
  set fstHom : StackInGroupoids.Hom Zover.X X'.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
      (W.W.inclusionOver X).left with hfstdef
  have ha2ι' : a2 ≫ (W.W.inclusionOver X).left =
      (p.vcomp Z'.W.objects.ι) ≫ f.left := ha2ι
  set b : StackInGroupoids.Hom (schemeStack U') Zover.X :=
    TauCeti.Stack.twoFiberProduct.lift f.left (W.W.inclusionOver X).left
      (p.vcomp Z'.W.objects.ι) a2 (eqToIso ha2ι'.symm) with hb
  -- Points: the first projection of the lifted points is the atlas chart points.
  have hcontb : Continuous (StackPoints.ofScheme b) := by
    rw [continuous_iff_coinduced_le]
    exact le_iSup_of_le U' (le_iSup_of_le b le_rfl)
  have hofObj_iso : ∀ {Y : StackInGroupoids.{u}} {T : Scheme.{u}}
      {x y : Y.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) (s : T),
      StackPoints.ofObj x s = StackPoints.ofObj y s := by
    intro Y T x y e s
    unfold StackPoints.ofObj
    refine Quot.sound ⟨Spec (T.residueField s),
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
      ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.mapIso e) ≪≫
      (Cat.Hom.toNatIso
        (Y.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
  have hof_comp : ∀ {T : Scheme.{u}} {Y Z : StackInGroupoids.{u}}
      (t : StackInGroupoids.Hom (schemeStack T) Y) (φ : StackInGroupoids.Hom Y Z)
      (s : T),
      stackPointsMap φ (StackPoints.ofScheme t s) =
        StackPoints.ofScheme (t.vcomp φ) s := by
    intro T Y Z t φ s
    set z : Y.toSchPseudofunctor.obj (.mk (op T)) :=
      (t.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) with hz
    have e1 : stackPointsMap φ (StackPoints.ofScheme t s) =
        (Quot.mk _
          ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (φ.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
              ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
                z)⟩ : StackPoints Z) :=
      stackPointsMap_mk φ _ _ _
    have e2 : (Quot.mk _
          ⟨Spec (T.residueField s), ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            (φ.app (.mk (op (Spec (T.residueField s))))).toFunctor.obj
              ((Y.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj
                z)⟩ : StackPoints Z) =
        StackPoints.ofScheme (t.vcomp φ) s := by
      refine Quot.sound ⟨Spec (T.residueField s),
        ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
      exact (Cat.Hom.toNatIso
          (Z.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).app _ ≪≫
        (Cat.Hom.toNatIso (φ.naturality (T.fromSpecResidueField s).op.toLoc)).app _ ≪≫
        (Cat.Hom.toNatIso
          (Z.toSchPseudofunctor.mapId (.mk (op (Spec (T.residueField s)))))).symm.app _
    exact e1.trans e2
  have hof_fst_b : ∀ s : U',
      stackPointsMap fstHom (StackPoints.ofScheme b s) =
        StackPoints.ofScheme (p.vcomp Z'.W.objects.ι) s := by
    intro s
    rw [hof_comp b fstHom s, StackPoints.ofScheme_eq_ofObj,
      StackPoints.ofScheme_eq_ofObj]
    apply hofObj_iso
    exact (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} f.left
        (W.W.inclusionOver X).left (p.vcomp Z'.W.objects.ι) a2
        (eqToIso ha2ι'.symm)) ⟨op U'⟩)).app _
  have hof_fst_q : stackPointsMap fstHom (StackPoints.ofScheme q c) =
      dmFiniteTypeProperStacks.pointOfScheme X'.X S r c := by
    obtain ⟨e⟩ := hr
    rw [hof_comp q fstHom c, dmFiniteTypeProperStacks_pointOfScheme,
      StackPoints.ofScheme_eq_ofObj, StackPoints.ofScheme_eq_ofObj]
    apply hofObj_iso
    exact (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp e.symm ⟨op S⟩)).app _
  have hfst_inj : Function.Injective (stackPointsMap fstHom) := by
    apply stackPointsMap_injective_of_fullyFaithful
    intro U
    have hβ : ((W.W.inclusionOver X).left.app ⟨op U⟩).toFunctor.FullyFaithful :=
      (W.W.objects.prop ⟨op U⟩).fullyFaithfulι
    show ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
      (W.W.inclusionOver X).left).app ⟨op U⟩).toFunctor.FullyFaithful
    have hπ := twoFiberProduct_pi1_fullyFaithful
      (f.left.app ⟨op U⟩).toFunctor
      ((W.W.inclusionOver X).left.app ⟨op U⟩).toFunctor hβ
    haveI := hπ.1
    haveI := hπ.2
    rw [TauCeti.Stack.twoFiberProduct.fst_app_toFunctor]
    exact Functor.FullyFaithful.ofFullyFaithful
      (Limits.CategoricalPullback.π₁ (f.left.app ⟨op U⟩).toFunctor
        ((W.W.inclusionOver X).left.app ⟨op U⟩).toFunctor)
  -- The point map of `Z'` composed with the atlas chart is the chart into `X'`.
  have hιZ'_scheme : ∀ s : U', Z'.W.pointsMap (StackPoints.ofScheme p s) =
      StackPoints.ofScheme (p.vcomp Z'.W.objects.ι) s := by
    intro s
    rw [← hιZ'_eq]
    have h1 := hιZ'_mk ⟨Spec (U'.residueField s),
      ⟨U'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      (Z'.W.toStack.toSchPseudofunctor.map
        (U'.fromSpecResidueField s).op.toLoc).toFunctor.obj
        ((p.app (.mk (op U'))).toFunctor.obj ⟨⟨𝟙 U'⟩⟩)⟩
    refine h1.trans ?_
    refine Quot.sound ⟨Spec (U'.residueField s),
      ⟨U'.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    exact (Cat.Hom.toNatIso
        (X'.X.toSchPseudofunctor.mapId (.mk (op (Spec (U'.residueField s)))))).app _ ≪≫
      (Cat.Hom.toNatIso
        (Z'.W.objects.ι.naturality (U'.fromSpecResidueField s).op.toLoc)).app _ ≪≫
      (Cat.Hom.toNatIso
        (X'.X.toSchPseudofunctor.mapId (.mk (op (Spec (U'.residueField s)))))).symm.app _
  -- Hence the specialisation of the lifted atlas point is the chart point.
  have hspec : StackPoints.ofScheme b u' ⤳ StackPoints.ofScheme q c := by
    have h1 : StackPoints.ofScheme b u' ⤳ StackPoints.ofScheme b uξ :=
      hu'sp.map hcontb
    have hauξ : StackPoints.ofScheme (p.vcomp Z'.W.objects.ι) uξ =
        dmFiniteTypeProperStacks.pointOfScheme X'.X S r c := by
      have huξ'' : StackPoints.ofScheme p uξ =
          (show dmFiniteTypeProperStacks.points Z'.W.toStack from
            Quot.mk _ ⟨SZ, hSZ, ⟨xZ.obj, hxZ'⟩⟩) := huξ
      exact (hιZ'_scheme uξ).symm.trans
        ((congrArg Z'.W.pointsMap huξ'').trans hηξ)
    have h2 : StackPoints.ofScheme b uξ = StackPoints.ofScheme q c := by
      apply hfst_inj
      rw [hof_fst_b, hof_fst_q, hauξ]
    rwa [h2] at h1
  -- Lift the generization along the étale chart `q`.
  have hWover := closedSubstack_inherits_stack_properties X W
  have hZoverDM : IsDeligneMumford Zover.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Zover ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Zover := by
    obtain ⟨hsepP, hdmP⟩ := product_separated_dm_stack f (W.W.inclusionOver X)
      hX'.2.2 hX.2.2 hWover.2.2 hX'.2.1 hX.2.1 hWover.2.1 hX'.1 hX.1 hWover.1
    exact ⟨hdmP, hsepP, twoFibreProduct_finiteType f (W.W.inclusionOver X)
      hX'.1 hX.1 hWover.1 hX'.2.1 hX.2.1 hWover.2.1 hX'.2.2 hX.2.2 hWover.2.2⟩
  obtain ⟨c', hc'sp, hc'eq⟩ := etaleChart_lift_generization Zover hZoverDM q hq c
    (StackPoints.ofScheme b u') hspec
  have hcc' : c' = c := by
    have hmax : IsMax c := (Stacks.AlgebraicGeometry.mem_genericPoints_iff_isMax S c).mp hc
    have hle : c ≤ c' := hc'sp
    have h2 : c ⤳ c' := hmax hle
    exact (Specializes.antisymm hc'sp h2).eq
  -- Therefore the generic point of `Z'` is `ξ`, and the ranges agree.
  have hζ'eq : Z'.W.pointsMap η' =
      dmFiniteTypeProperStacks.pointOfScheme X'.X S r c := by
    have hu'eq'' : StackPoints.ofScheme p u' =
        (show dmFiniteTypeProperStacks.points Z'.W.toStack from η') := hu'eq
    have hau' : StackPoints.ofScheme (p.vcomp Z'.W.objects.ι) u' =
        Z'.W.pointsMap η' :=
      (hιZ'_scheme u').symm.trans (congrArg Z'.W.pointsMap hu'eq'')
    have h1 : stackPointsMap fstHom (StackPoints.ofScheme b u') =
        Z'.W.pointsMap η' := by
      rw [hof_fst_b]
      exact hau'
    rw [← hc'eq, hcc', hof_fst_q] at h1
    exact h1.symm
  have hrange_eq : Set.range Z'.W.pointsMap = Set.range Z.W.pointsMap := by
    rw [← hrange', hζ'eq, hξ.def]
  -- Conclude `Z' ≤ Z` via field points.
  rw [ClosedSubstack.le_iff]
  intro T x hx
  have hfield : ∀ a : StackFieldPoint Z'.W.toStack.toSchPseudofunctor,
      Z.W.objects.prop ⟨op a.S⟩
        ((Z'.W.objects.ι.app ⟨op a.S⟩).toFunctor.obj a.x) := by
    intro a
    have hmem2 : (show dmFiniteTypeProperStacks.points X'.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (Z'.W.objects.ι.app ⟨op a.S⟩).toFunctor.obj a.x⟩) ∈
        Set.range Z.W.pointsMap := by
      rw [← hrange_eq]
      refine ⟨show dmFiniteTypeProperStacks.points Z'.W.toStack from
        Quot.mk _ a, ?_⟩
      rw [← hιZ'_eq]
      exact hιZ'_mk a
    obtain ⟨ηZ2, hηZ2⟩ := hmem2
    obtain ⟨⟨SZ2, hSZ2, bx⟩, hb⟩ := Quot.exists_rep ηZ2
    have hclass : (show dmFiniteTypeProperStacks.points X'.X from
        Quot.mk _ ⟨a.S, a.isSpecOfField,
          (Z'.W.objects.ι.app ⟨op a.S⟩).toFunctor.obj a.x⟩) =
        (show dmFiniteTypeProperStacks.points X'.X from
        Quot.mk _ ⟨SZ2, hSZ2,
          (Z.W.objects.ι.app ⟨op SZ2⟩).toFunctor.obj bx⟩) := by
      rw [← hηZ2, ← hιZ_eq, ← hb]
      exact hιZ_mk ⟨SZ2, hSZ2, bx⟩
    exact Z.W.mem_of_points_eq
      ⟨a.S, a.isSpecOfField, (Z'.W.objects.ι.app ⟨op a.S⟩).toFunctor.obj a.x⟩
      ⟨SZ2, hSZ2, (Z.W.objects.ι.app ⟨op SZ2⟩).toFunctor.obj bx⟩ hclass bx.property
  have hmem := IntegralClosedSubstack.map_mem_of_fieldPoints Z'
    Z'.W.objects.ι Z.W hfield T ⟨x, hx⟩
  exact hmem

end HodgeAtoms.Stack
