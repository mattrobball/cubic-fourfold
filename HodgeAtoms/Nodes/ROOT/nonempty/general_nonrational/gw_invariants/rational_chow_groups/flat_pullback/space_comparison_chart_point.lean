module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_component
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.space_comparison_atlas_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.closedSubstack_inherits_stack_properties
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.child3
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sober

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TopologicalSpace
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A generic point of the base-change chart `U → X ×_Y T` lying over the generic point of
`Z`, with both chart points generic in their components. -/
@[blueprint "dm_stack_space_comparison_chart_point"]
theorem space_comparison_chart_point
    (K : Type u) [Field K] {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (f : StackOver.Hom X Y) (hf : IsFlatMorphismDMStacks f.left)
    (V : IntegralClosedSubstack Y)
    (Z : IntegralClosedSubstack X) (hZ : IsInverseImageComponent f V Z)
    (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.W.toStack)
    (htE : IsRepresentableWith (HoldsViaSome @Etale) t)
    (htS : IsRepresentableWith (HoldsViaSome @Surjective) t)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f.left
        (t.vcomp (V.W.inclusionOver Y).left)))
    (hpE : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpS : IsRepresentableWith (HoldsViaSome @Surjective) p) :
    ∃ (u0 : U) (A : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack A) Z.W.toStack)
      (z : A),
      u0 ∈ genericPoints U ∧
      (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
        (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
          (t.vcomp (V.W.inclusionOver Y).left))))) u0 ∈ genericPoints T ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t
          ((yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
              (t.vcomp (V.W.inclusionOver Y).left))))) u0)) Set.univ ∧
      @IsGenericPoint _ (dmFiniteTypeProperStacks.pointsTopology Z.W.toStack)
        (dmFiniteTypeProperStacks.pointOfScheme Z.W.toStack A q z) Set.univ ∧
      dmFiniteTypeProperStacks.pointOfScheme X.X A
          (q.vcomp (Z.W.inclusionOver X).left) z =
        dmFiniteTypeProperStacks.pointOfScheme X.X U
          (p.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left
            (t.vcomp (V.W.inclusionOver Y).left))) u0 := by
  obtain ⟨r, hrE, hrS, hrX⟩ := space_comparison_atlas_projection f V t htE htS p hpE hpS
  obtain ⟨a, ha, A, q, z, hz, hzX⟩ := atlas_generic_point hX hY f V Z hZ U r hrE hrS
  let g : U ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj U)
    (Y := yoneda.obj T) (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f.left
      (t.vcomp (V.W.inclusionOver Y).left))))
  have hflat : Flat g := hf T (t.vcomp (V.W.inclusionOver Y).left) U p hpE hpS
  have hga : g a ∈ genericPoints T :=
    (Flat.generalizingMap g).mapsTo_genericPoints g.continuous ha
  refine ⟨a, A, q, z, ha, hga, ?_, hz, hzX.trans (hrX a)⟩
  let sT : T ⟶ Spec (CommRingCat.of K) :=
    (V.W.toStackOver Y).str ((t.app (.mk (Opposite.op T))).toFunctor.obj
      (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))
  have hlft : LocallyOfFiniteType sT :=
    chart_locallyOfFiniteType (V.W.toStackOver Y)
      (closedSubstack_inherits_stack_properties Y V).2.2 T t htE
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian sT
  let atlas : SmoothAtlas V.W.toStack.toSchPseudofunctor :=
    ⟨T, t, ⟨htE.1, htE.2.1, fun S s => by
      obtain ⟨R, π, hπ⟩ := htE.2.2 S s
      have : Etale (yoneda.preimage (π.a ≫ R.toBase)) := hπ
      exact ⟨R, π, inferInstance⟩⟩, htS⟩
  let : TopologicalSpace (dmFiniteTypeProperStacks.points V.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology V.W.toStack
  let φ := dmFiniteTypeProperStacks.pointOfScheme V.W.toStack T t
  have hcont : Continuous φ := smoothAtlas_pointOfScheme_continuous V.W.toStack atlas
  have hopen : IsOpenMap φ := smoothAtlas_pointOfScheme_isOpenMap V.W.toStack atlas
  have : IrreducibleSpace (dmFiniteTypeProperStacks.points V.W.toStack) := V.irreducible
  let C := closure ({g a} : Set T)
  have hC : C ∈ irreducibleComponents T := hga
  have hint : (interior C).Nonempty :=
    TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents hC
  have hdense : Dense (φ '' interior C) :=
    (hopen _ isOpen_interior).dense (hint.image φ)
  have hclosure : closure (φ '' C) = Set.univ :=
    Set.Subset.antisymm (Set.subset_univ _) (hdense.closure_eq ▸
      closure_mono (Set.image_mono interior_subset))
  exact hclosure ▸ (show IsGenericPoint (g a) C from rfl).image hcont

end HodgeAtoms.Stack
