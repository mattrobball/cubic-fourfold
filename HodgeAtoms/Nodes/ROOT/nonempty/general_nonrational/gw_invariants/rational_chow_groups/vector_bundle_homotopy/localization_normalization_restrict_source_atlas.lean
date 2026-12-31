module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.integral_substack_dimension_eq_natCast
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.representable_open_immersion_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_closed_fundamental_class.fibre_product_inverse_image_rep
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.integral_closed_substack_whole_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.lift_public.lift_comp_inclusion
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image_public.mem_inverseImage_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child4
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_normalization_restrict_source_irreducible
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A nonempty open subscheme of an étale surjective atlas scheme of an integral closed
substack over a field has the Krull dimension of the substack: the atlas scheme is pure
dimensional of that dimension, and a nonempty open part of a scheme locally of finite
type over a field has the dimension of each component it meets. -/
private theorem atlas_openImmersion_dimension_eq
    {K : Type u} [Field K] {S : StackOver (Spec (CommRingCat.of K))}
    (I : IntegralClosedSubstack S) {A V : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack A) I.W.toStack)
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (g : V ⟶ A) [IsOpenImmersion g] [Nonempty V] :
    topologicalKrullDim V = I.dimension := by
  obtain ⟨d, hd⟩ := integralClosedSubstack_dimension_eq_natCast I
  obtain ⟨_, _, hFT⟩ := closedSubstack_inherits_stack_properties S I
  let fA : A ⟶ Spec (CommRingCat.of K) :=
    (I.W.toStackOver S).str ((p.app (.mk (op A))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (A ⟶ A)) from ⟨⟨𝟙 A⟩⟩))
  haveI : LocallyOfFiniteType fA := chart_locallyOfFiniteType (I.W.toStackOver S) hFT A p hpE
  have hpureA : TauCeti.IsPureDimensional d A := atlas_isPureDimensional K S I d hd A p hpE hpS
  have hdim : ∀ Z ∈ irreducibleComponents A, ∀ U : Set A, IsOpen U → (Z ∩ U).Nonempty →
      topologicalKrullDim ↥(Z ∩ U) = topologicalKrullDim ↥Z := by
    intro Z hZ U hU hne
    exact topologicalKrullDim_inter_eq_of_locallyOfFiniteType fA hZ.1
      (isClosed_of_mem_irreducibleComponents Z hZ) hU hne
  have hpureV : TauCeti.IsPureDimensional d V := hpureA.of_isOpenEmbedding hdim g.isOpenEmbedding
  have hdimV : topologicalKrullDim V = (d : WithBot ℕ∞) := by
    rw [TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents]
    refine le_antisymm (iSup_le fun C => (TauCeti.isPureDimensional_iff.mp hpureV C.val C.2).le) ?_
    obtain ⟨v⟩ := ‹Nonempty V›
    exact le_iSup_of_le
      (⟨irreducibleComponent v, irreducibleComponent_mem_irreducibleComponents v⟩ :
        irreducibleComponents V)
      (le_of_eq (TauCeti.isPureDimensional_iff.mp hpureV _
        (irreducibleComponent_mem_irreducibleComponents v)).symm)
  exact hdimV.trans hd.symm

/-- A fixed reduced étale surjective atlas of the whole fibre product source
`S̄ ×_{W̄} W`, of the same Krull dimension as `S̄`: pull an étale surjective atlas of
`S̄` back along the first projection, a representable open immersion; the pullback
scheme is a nonempty open subscheme of the reduced atlas scheme of `S̄`. -/
@[blueprint "localization_normalization_restrict_source_atlas"]
theorem localizationNormalizationRestrictSourceAtlas
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (νbar : normalizationDatum X Wbar)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left)) :
    ∃ (A0 : Scheme.{u}) (p0 : StackInGroupoids.Hom (schemeStack A0)
        (ClosedSubstack.top (StackOver.twoFibreProduct νbar.nu r).X).toStack),
      IsRepresentableWith (HoldsViaSome @Etale) p0 ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p0 ∧
      IsReduced A0 ∧
      topologicalKrullDim A0 = νbar.sourceWhole.dimension := by
  obtain ⟨Abar, pbar, hpE, hpS⟩ := νbar.sourceWhole.etaleAtlas_exists
  have hAbarRed : IsReduced Abar := νbar.sourceWhole.etaleAtlases_reduced Abar pbar hpE hpS
  have hr : representableOpenImmersion (Wbar.W.toStackOver X).X.toSchPseudofunctor
      (W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor r.left :=
    localizationOpenRRepresentable X Z₀ W Wbar r hcart
  let fstHom : StackInGroupoids.Hom (StackOver.twoFibreProduct νbar.nu r).X νbar.source.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} νbar.nu.left r.left
  have hfstRep : representableOpenImmersion νbar.source.X.toSchPseudofunctor
      (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor fstHom :=
    representableOpenImmersion_of_twoCartesian
      (stackTwoFibreProductCartesianCell_isTwoCartesian νbar.nu.left r.left) hr
  haveI : (νbar.sourceWhole.W.objects :
      νbar.source.X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    νbar.sourceWhole.W.isClosedUnderMapObj
  let inclS : StackInGroupoids.Hom νbar.sourceWhole.W.toStack νbar.source.X :=
    νbar.sourceWhole.W.objects.ι
  let pbarSource : StackInGroupoids.Hom (schemeStack Abar) νbar.source.X := pbar.vcomp inclS
  obtain ⟨-, -, hrep⟩ := hfstRep
  obtain ⟨R, V, e, hVopen⟩ := hrep Abar pbarSource
  let g : V ⟶ Abar := yoneda.preimage (e.inv ≫ R.toBase)
  haveI : IsOpenImmersion g := hVopen
  have hVred : IsReduced V := by
    haveI : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hVopen
    haveI : IsReduced Abar := hAbarRed
    have hsm : Smooth (yoneda.preimage (e.inv ≫ R.toBase)) := inferInstance
    haveI := hsm
    exact (yoneda.preimage (e.inv ≫ R.toBase)).isReduced_of_smooth
  obtain ⟨h₁, hπE, hπS⟩ :=
    (twoFibreProduct_inverseImage_isRepresentableWith fstHom νbar.sourceWhole.W).1
      Abar pbar hpE hpS
  let Zinv : ClosedSubstack (StackOver.twoFibreProduct νbar.nu r).X :=
    νbar.sourceWhole.W.inverseImage fstHom
  let π_inv : StackInGroupoids.Hom (twoFibreProductStack fstHom pbarSource) Zinv.toStack :=
    Zinv.lift (TauCeti.Stack.twoFiberProduct.fst fstHom pbarSource) h₁
  haveI hcompEquiv : ∀ a, ((Pseudofunctor.ofPresheafMap.{u + 1} e.inv).app a).toFunctor.IsEquivalence := by
    intro a
    have hleft : ∀ x, e.hom.app a.as (e.inv.app a.as x) = x := fun x => by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id a.as) x
      simpa using h
    have hright : ∀ y, e.inv.app a.as (e.hom.app a.as y) = y := fun y => by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id a.as) y
      simpa using h
    have hbij : Function.Bijective (e.inv.app a.as) :=
      ⟨fun x y hxy => by
        have h := congrArg (e.hom.app a.as) hxy
        rwa [hleft x, hleft y] at h, fun y => ⟨e.hom.app a.as y, hright y⟩⟩
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.Full :=
      (Pseudofunctor.full_ofPresheafMap_app_iff e.inv a).mpr hbij.injective
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.Faithful := inferInstance
    haveI : ((Pseudofunctor.ofPresheafMap e.inv).app a).toFunctor.EssSurj :=
      ⟨fun N => by
        obtain ⟨⟨n⟩⟩ := N
        refine ⟨⟨⟨e.hom.app a.as n⟩⟩, ⟨eqToIso ?_⟩⟩
        apply ULift.ext
        apply Discrete.ext
        show e.inv.app a.as (e.hom.app a.as n) = n
        exact hright n⟩
    exact {}
  let eSpace : Bicategory.Equivalence (schemeStack V).toSchPseudofunctor
      (Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
    @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _
      (Pseudofunctor.ofPresheafMap e.inv) hcompEquiv
  let qZ : StackInGroupoids.Hom (schemeStack V) Zinv.toStack :=
    eSpace.hom.vcomp (R.bicategoricalEquivalence.hom.vcomp π_inv)
  have hqZE : IsRepresentableWith (HoldsViaSome @Etale) qZ :=
    IsRepresentableWith.comp_equivalence eSpace
      (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπE)
  have hqZS : IsRepresentableWith (HoldsViaSome @Surjective) qZ :=
    IsRepresentableWith.comp_equivalence eSpace
      (IsRepresentableWith.comp_equivalence R.bicategoricalEquivalence hπS)
  have hZinvEq : Zinv.objects.prop = ⊤ := by
    ext T w
    constructor
    · intro _
      trivial
    · intro _
      show (νbar.sourceWhole.W.inverseImage fstHom).objects.prop T w
      rw [νbar.sourceWhole.W.mem_inverseImage_iff fstHom T w, νbar.source_is_whole]
      trivial
  have hZinvClosed : (Zinv.objects :
      (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    Zinv.isClosedUnderMapObj
  haveI := hZinvClosed
  let qY := Pseudofunctor.StrongTrans.vcomp qZ
    (Pseudofunctor.ObjectProperty.ι Zinv.objects)
  have hqYE : IsRepresentableWith (HoldsViaSome @Etale) qY :=
    (closedSubstackTop_repIff hZinvClosed hZinvEq rfl _).mpr hqZE
  have hqYS : IsRepresentableWith (HoldsViaSome @Surjective) qY :=
    (closedSubstackTop_repIff hZinvClosed hZinvEq rfl _).mpr hqZS
  let Ytop : ClosedSubstack (StackOver.twoFibreProduct νbar.nu r).X :=
    ClosedSubstack.top (StackOver.twoFibreProduct νbar.nu r).X
  have hVtop : Ytop.objects.prop = ⊤ := ClosedSubstack.top_objects_prop _
  have hItop : (Ytop.objects :
      (StackOver.twoFibreProduct νbar.nu r).X.toSchPseudofunctor.ObjectProperty).IsClosedUnderMapObj :=
    Ytop.isClosedUnderMapObj
  have hmemTop : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
      (w : (schemeStack V).toSchPseudofunctor.obj T),
      Ytop.objects.prop T ((qY.app T).toFunctor.obj w) := by
    intro T w
    rw [hVtop]
    trivial
  let p0 : StackInGroupoids.Hom (schemeStack V) Ytop.toStack := Ytop.lift qY hmemTop
  have hp0E : IsRepresentableWith (HoldsViaSome @Etale) p0 :=
    (closedSubstackTop_repIff hItop hVtop (Ytop.lift_comp_inclusion qY hmemTop).symm _).mp hqYE
  have hp0S : IsRepresentableWith (HoldsViaSome @Surjective) p0 :=
    (closedSubstackTop_repIff hItop hVtop (Ytop.lift_comp_inclusion qY hmemTop).symm _).mp hqYS
  have hVne : Nonempty V := by
    let A0atlas : SmoothAtlas Ytop.toStack.toSchPseudofunctor :=
      { U := V
        map := p0
        isSmooth := ⟨hp0E.1, hp0E.2.1, fun S s => by
          obtain ⟨R', π, hπ⟩ := hp0E.2.2 S s
          have : Etale (yoneda.preimage (π.a ≫ R'.toBase)) := hπ
          exact ⟨R', π, inferInstance⟩⟩
        isSurjective := hp0S }
    have hneY : Nonempty (StackPoints (StackOver.twoFibreProduct νbar.nu r).X) := by
      rw [← dmFiniteTypeProperStacks_points_eq_stackPoints]
      exact (localizationNormalizationRestrictSourceIrreducible X Z₀ W Wbar νbar r hcart).toNonempty
    obtain ⟨y0⟩ := hneY
    obtain ⟨y1, _hy1⟩ :=
      ClosedSubstack.pointsMap_surjective_of_objects_top Ytop hVtop y0
    have hy1' : dmFiniteTypeProperStacks.points Ytop.toStack := by
      rw [dmFiniteTypeProperStacks_points_eq_stackPoints]
      exact y1
    obtain ⟨v, _hv⟩ := smoothAtlas_pointOfScheme_surjective Ytop.toStack A0atlas hy1'
    exact ⟨v⟩
  haveI : Nonempty V := hVne
  have hdimV : topologicalKrullDim V = νbar.sourceWhole.dimension :=
    atlas_openImmersion_dimension_eq νbar.sourceWhole pbar hpE hpS g
  exact ⟨V, p0, hp0E, hp0S, hVred, hdimV⟩

end HodgeAtoms.Stack
