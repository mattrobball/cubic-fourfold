module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_algebraic_stack_of_dimension
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.relative_diagonal_unramified_of_dm
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.slice_model.base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.stable_map_intrinsic_relative_normal_cone_from_pieces.dm_to_artin_relative_cone_embedding_charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.pot_perfect_amplitude_of_has_ranks
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1

public section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Every smooth atlas of a stack locally of finite type over a scheme is locally of finite type
over that scheme; stated for the second projection of a fibre product. -/
private theorem locallyOfFiniteType_atlas_snd {X B : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom X B) {T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack T) B)
    (h : dmFiniteTypeProperStacks.IsLocallyOfFiniteTypeStack
      (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T))
    (hA : IsAlgebraicStack (twoFibreProductStack p t))
    (A : SmoothAtlas (TauCeti.Stack.twoFiberProduct p t)) :
    LocallyOfFiniteType (yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U)
      (Y := yoneda.obj T) (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t)))) := by
  have hEq : (⟨twoFibreProductStack p t,
        TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t⟩ : StackOver T).atlasStr A =
      yoneda.preimage (homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t))) := by
    let φ : yoneda.obj A.U ⟶ yoneda.obj T :=
      homOfStrongTrans (X := yoneda.obj A.U) (Y := yoneda.obj T)
        (A.map.vcomp (TauCeti.Stack.twoFiberProduct.snd.{1, 0} p t))
    have hφ : (yoneda.map (yoneda.preimage φ)).app (Opposite.op A.U) (𝟙 A.U) =
        φ.app (Opposite.op A.U) (𝟙 A.U) :=
      congrArg (fun ψ : yoneda.obj A.U ⟶ yoneda.obj T => ψ.app (Opposite.op A.U) (𝟙 A.U))
        (yoneda.map_preimage φ)
    change φ.app (Opposite.op A.U) (𝟙 A.U) = yoneda.preimage φ
    rw [← hφ]
    exact Category.id_comp (yoneda.preimage φ)
  rw [← hEq]
  exact (finite_type_atlas_criterion
    (⟨twoFibreProductStack p t, TauCeti.Stack.twoFiberProduct.snd p t⟩ : StackOver T)
    hA).1.mpr h A

/-- For a separated Deligne–Mumford stack of finite type over a smooth algebraic stack, every
relative perfect obstruction theory with constant ranks satisfies the cone hypotheses. -/
theorem RelativePerfectObstructionTheory.coneHypotheses_of_hasRanks
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : E.HasRanks r₁ r₀) :
    E.ConeHypotheses hX hB p r₁ r₀ := by
  have hbase := (sliceModel_baseChange (M := X) p.left (Over.w p) hX.1 hX.2.2 hB.1).1
  exact {
    locallyFiniteType := fun T t A =>
      locallyOfFiniteType_atlas_snd p.left t (hbase T t).2 (hbase T t).1.isAlgebraicStack A
    relativeDM := relativeStackDiagonal_unramified_of_isDeligneMumford hX.1 hB.1 p.left
    charts := dmToArtin_relativeConeEmbeddingCharts hX.1 hB.1 p.left (fun T t => (hbase T t).2)
    perfect := pot_perfectAmplitudeComplex_of_hasRanks hX hB p E hE
    ranks := hE }

end HodgeAtoms.Stack
