module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».qrr_flow.grr.node_datum
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack.top
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.rational_chow_quotient_comparison
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.etale_atlas_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.atlas_pure_dimension
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.representable_of_fiberwise_equiv
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
import TauCeti.AlgebraicGeometry.Scheme.LocalDimension
import StacksFrontier.RingTheory.RelativeDimension.QuasiFinite

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans Classical

namespace HodgeAtoms

open Stack QRR

set_option backward.isDefEq.respectTransparency false

/-- A fiberwise equivalence is representable, étale and surjective. -/
theorem isRepresentableWith_etale_surjective_of_equiv {X Y : StackInGroupoids.{0}}
    (e : StackInGroupoids.Hom X Y) (he : e.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome @Etale) e ∧ IsRepresentableWith (HoldsViaSome @Surjective) e :=
  ⟨IsRepresentableWith.of_fiberwiseEquiv e he _
      (fun S => ⟨⟨S, 𝟙 _, Spaces.EtaleAtlas.of_isIso _⟩, by simpa using (inferInstance : Etale (𝟙 S))⟩),
    IsRepresentableWith.of_fiberwiseEquiv e he _
      (fun S => ⟨⟨S, 𝟙 _, Spaces.EtaleAtlas.of_isIso _⟩, by
        simpa using (inferInstance : Surjective (𝟙 S))⟩)⟩

/-- The stack of a scheme over a field which is of pure relative dimension `n` has dimension `n` at
every geometric point. -/
theorem schemeOverStack_hasDimensionAt_of_pure (X : Over (Spec (CommRingCat.of ℂ)))
    (hX : LocallyOfFiniteType X.hom) (n : ℕ) (hn : PureRelativeDimension n X.hom)
    (x : GeometricPoint (schemeOverStack X).X) : HasDimensionAt (schemeOverStack X) x (n : ℤ) := by
  let p : StackOver.Hom ⟨schemeStack X.left, schemeStackMap X.hom⟩ (schemeOverStack X) :=
    𝟙 (schemeOverStack X).toOver
  obtain ⟨het, hsurj⟩ := isRepresentableWith_etale_surjective_of_equiv p.left
    (StackInGroupoids.Hom.isFiberwiseEquiv_id _)
  obtain ⟨ι, hι⟩ : ∃ ι : Spec (CommRingCat.of x.K) ⟶ X.left, x.point = schemeStackMap ι :=
    ⟨_, delta_flat_strongTrans_eq_schemeStackMap x.point⟩
  refine hasDimensionAt_of_etale_atlas_lift (schemeOverStack X) X p hX het hsurj x ι ?_ n ?_
  · rw [hι]
    exact eqToIso (congrArg (fun a : Spec (CommRingCat.of x.K) ⟶ X.left =>
      (⟨⟨a⟩⟩ : ULift.{1} (Discrete (Spec (CommRingCat.of x.K) ⟶ X.left))))
      (Category.id_comp ι).symm)
  · letI : X.left.Over (Spec (CommRingCat.of ℂ)) := ⟨X.hom⟩
    have : LocallyOfFiniteType (X.left ↘ Spec (CommRingCat.of ℂ)) := hX
    have h := topologicalKrullDimAt_eq_of_isPureDimensional (k := ℂ) (X := X.left)
      ((pureRelativeDimension_iff_of_field X.hom).1 hn).2 (ι.base (IsLocalRing.closedPoint x.K))
    rw [TauCeti.topologicalKrullDimAt_eq_iInf] at h
    rw [← Stacks.krullDimAt_eq_topologicalKrullDimAt]
    exact h

/-- If the whole stack of a scheme over a field is an integral closed substack of dimension `k`, the
scheme has pure relative dimension `k`. -/
theorem pureRelativeDimension_of_whole_substack (T : Over (Spec (CommRingCat.of ℂ)))
    (W : IntegralSubstack.IntegralClosedSubstack (schemeOverStack T))
    (hW : W.W.objects.prop = ⊤) (k : ℕ) (hk : W.dimension = (k : WithBot ℕ∞)) :
    PureRelativeDimension k T.hom := by
  have hWtop : W.W = ClosedSubstack.top (schemeOverStack T).X := by
    apply ClosedSubstack.ext
    apply congrArg Pseudofunctor.ObjectProperty.mk
    rw [hW, ClosedSubstack.top_objects_prop]
  have key : ∀ V : ClosedSubstack (schemeOverStack T).X, V = ClosedSubstack.top _ →
      ∃ t : StackInGroupoids.Hom (schemeStack T.left) V.toStack, t.IsFiberwiseEquiv := by
    rintro V rfl
    have : (ClosedSubstack.top (schemeOverStack T).X).objects.IsClosedUnderMapObj :=
      (ClosedSubstack.top (schemeOverStack T).X).isClosedUnderMapObj
    have : ∀ b, (((ClosedSubstack.top (schemeOverStack T).X).objects.ι).app b).toFunctor.IsEquivalence := by
      intro b
      show (((ClosedSubstack.top (schemeOverStack T).X).objects.prop b).ι).IsEquivalence
      exact CategoryTheory.ObjectProperty.isEquivalence_ι
        (congrFun (ClosedSubstack.top_objects_prop (schemeOverStack T).X) b)
    let e := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence
      (ClosedSubstack.top (schemeOverStack T).X).objects.ι
    refine ⟨e.inv, (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).2 fun S => ?_⟩
    exact e.symm.isEquivalence_hom_app ⟨op S⟩
  obtain ⟨t, ht⟩ := key W.W hWtop
  obtain ⟨het, hsurj⟩ := isRepresentableWith_etale_surjective_of_equiv t ht
  have hp : TauCeti.IsPureDimensional k T.left :=
    IntegralSubstack.atlas_isPureDimensional ℂ (schemeOverStack T) W k hk T.left t het hsurj
  rw [pureRelativeDimension_iff_of_field T.hom]
  refine ⟨?_, hp⟩
  rw [relativeDimensionLE_iff_of_field T.hom,
    TauCeti.topologicalKrullDim_eq_iSup_irreducibleComponents T.left]
  refine iSup_le fun C => ?_
  rw [TauCeti.isPureDimensional_iff.mp hp C.val C.property]

end HodgeAtoms
