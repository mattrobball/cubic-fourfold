module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_equivariant_inclusion_public.equivariantInclusion
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMapAlong
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.finite_stabilizer_chart
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_point_free.complement_vanishing
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

variable {k : Type u} [Field k]

local notation "T1" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))
local notation "qMap" Z:max => stackActionQuotientForget T1 (Z).stack (Z).action

/-- Over any field, the open complement of the fixed locus in a mixed space of a sufficiently
large standard pair has zero rational Chow group in the shifted nonpositive degrees. -/
theorem resolvedMoving_mixed_vanishing (D : TorusObstructionFixedData k) (j : ℤ) (hj : j ≤ 0) :
    ∃ a : EdidinGrahamStablePair (K := k) 1 j D.fixed.toStackOver.chowDimension,
      D.ambient.toStackOver.chowDimension - j < a.codim ∧
      let X := a.mixed (qMap D.fixed)
      let Y := a.mixed (qMap D.ambient)
      let f := stackActionMixedQuotientMapAlong T1 D.fixed.stack D.fixed.action
        a.classifying D.ambient.stack D.ambient.action D.equivariantInclusion
      ∀ Z : ClosedSubstack Y.X,
        (∀ (U : Scheme.{u}) (z : Y.X.toSchPseudofunctor.obj ⟨op U⟩),
          Z.objects.prop ⟨op U⟩ z ↔ ∃ y : X.X.toSchPseudofunctor.obj ⟨op U⟩,
            Nonempty ((f.left.app ⟨op U⟩).toFunctor.obj y ≅ z)) →
        Subsingleton (rationalChowGroup (Z.openComplement Y).1.X
          (j + a.pair.dimension - ((1 : ℕ) : ℤ))) := by
  let c : ℕ := ((max D.fixed.toStackOver.chowDimension
    D.ambient.toStackOver.chowDimension) - j).toNat + 1
  have hc1 : D.fixed.toStackOver.chowDimension - j < (c : ℤ) := by omega
  have hc2 : D.ambient.toStackOver.chowDimension - j < (c : ℤ) := by omega
  let a : EdidinGrahamStablePair (K := k) 1 j D.fixed.toStackOver.chowDimension :=
    mkStandardStablePair (k := k) (r := 1) j D.fixed.toStackOver.chowDimension c hc1
  have hcod : D.ambient.toStackOver.chowDimension - j < a.codim := hc2
  refine ⟨a, hcod, ?_⟩
  intro X Y f Z hZ
  have hY : IsSeparatedDMFiniteType Y := (D.ambient.comparisons j).mixedDM
    ⟨a.codim, hcod, a.pair, a.classifying, a.classifies⟩
  obtain ⟨t, ht, U, hs, hl, hq, c', hcs, hcu, θ, G, o, hoo, ho, hG, hGq, hGs, hGt, hGl⟩ :=
    exists_finite_stabilizer_chart D
  exact rationalChow_openComplement_subsingleton_of_chart D.fixed.stack D.ambient.stack
    D.fixed.action D.ambient.action D.equivariantInclusion t ht c' hcs hcu θ G o ho hG a hY Z hZ _
    (by push_cast; omega)

end HodgeAtoms
