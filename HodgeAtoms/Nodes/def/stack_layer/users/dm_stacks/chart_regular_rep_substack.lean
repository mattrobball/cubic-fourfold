module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.normalization_datum
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_substack_coarse_open
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_substack_generic_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_regular_rep_substack_function_field
public import Mathlib.AlgebraicGeometry.AffineSpace

/-!
# Regular functions on the selected open are represented on a dense open substack

Step of `chartRationalPullback_regularRepresentative`.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Every regular function `r` on the selected dense affine open `V_S` of the coarse space of the
source `S` of a normalization datum is represented on a dense open substack `V` of `S` by a
morphism `g : V ⟶ 𝔸¹_B`: some integral `T` dominating `V_S` and mapping to `V` and to `S'`
compatibly pulls `r` back to the germ of `γ^* x`, where `γ : T ⟶ 𝔸¹_B` realizes `g` on `T`. -/
@[blueprint "def.stack_layer.users.dm_stacks.chart_regular_rep_substack"]
theorem chartRegularRep_substack {B : Scheme.{u}} [B.IsSeparated]
    [CompactSpace B]
    [IsLocallyNoetherian B] (X : StackOver B)
    (W : IntegralClosedSubstack X) (N : normalizationDatum X W) :
    let AS := selectedCoarseDenseAffineOpen N.source N.sourceWhole
    letI : AlgebraicGeometry.IsIntegral AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.2
    let A1 : StackOver B :=
      StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (𝔸(PUnit.{u + 1}; B) ↘ B)))
    let coord : Γ(𝔸(PUnit.{u + 1}; B), ⊤) := AffineSpace.coord B PUnit.unit
    letI : TopologicalSpace (dmFiniteTypeProperStacks.points N.source.X) :=
      dmFiniteTypeProperStacks.pointsTopology N.source.X
    letI : Nonempty AS.2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties N.source N.sourceWhole).2.1
    ∀ r : Γ(AS.2.2.1, ⊤),
      ∃ (V : StackOver B) (jV : StackOver.Hom V N.source)
        (_hjV : dmStackOpenImmersion N.source V jV)
        (fV : dmFiniteTypeProperStacks.points V.X → dmFiniteTypeProperStacks.points N.source.X)
        (_hfV : (letI : TopologicalSpace (dmFiniteTypeProperStacks.points V.X) :=
            dmFiniteTypeProperStacks.pointsTopology V.X
          Continuous fV) ∧
          (∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (s : T),
            fV (dmFiniteTypeProperStacks.pointOfScheme V.X T t s) =
              dmFiniteTypeProperStacks.pointOfScheme N.source.X T (t.vcomp jV.left) s) ∧
          DenseRange fV)
        (g : StackOver.Hom V A1),
        ∃ (T : Scheme.{u}) (i : T ⟶ AS.2.2.1) (_hT : AlgebraicGeometry.IsIntegral T)
          (_hiDom : IsDominant i)
          (tV : StackInGroupoids.Hom (schemeStack T) V.X)
          (tS : StackInGroupoids.Hom (schemeStack T) N.sourceWhole.W.toStack)
          (γ : T ⟶ 𝔸(PUnit.{u + 1}; B)),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (tS.vcomp (ClosedSubstack.inclusionOver N.source N.sourceWhole.W).left)
            (tV.vcomp jV.left)) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tS.vcomp AS.2.1.left)
            (HodgeAtoms.Stack.ofPresheafHom
              (yoneda.map i ≫ AS.2.2.2.1))) ∧
          Nonempty (Pseudofunctor.StrongTrans.Modification (tV.vcomp g.left)
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map γ))) ∧
          ∃ (_ : Nonempty T),
            (AlgebraicGeometry.Scheme.Hom.functionFieldMap i) (AS.2.2.1.germToFunctionField ⊤ r) =
              T.germToFunctionField ⊤ (γ.appTop coord) := by
  classical
  intro AS A1 coord r
  obtain ⟨V, jV, hjV, fV, hfV, q, tS, hinc, hcoarse, _hcart⟩ :=
    chartRegularRep_substack_coarseOpen X W N
  obtain ⟨T, i, hT, hiDom, tV, tST, h1, hq, h2⟩ :=
    chartRegularRep_substack_genericChart X W N V jV hjV fV hfV q tS hinc hcoarse
  obtain ⟨g, γ, h3, hField⟩ :=
    chartRegularRep_substack_functionField X W N r V q T i hT hiDom tV hq
  exact ⟨V, jV, hjV, fV, hfV, g, T, i, hT, hiDom, tV, tST, γ, h1, h2, h3, hField⟩

end HodgeAtoms.Stack.IntegralSubstack
