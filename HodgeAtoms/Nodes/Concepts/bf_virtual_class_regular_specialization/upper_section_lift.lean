module

public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.bundle_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_total_pullback_public.rank_locus_equiv_fibrewise

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map ι)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Lift a chart section through a closed immersion when its base map factors
through the upper chart. The same scheme point evaluates the lifted section. -/
theorem regularSpecialization_upperSectionLift {X X' : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X' X) (hg : HodgeAtoms.Stack.IsClosedImmersion g)
    (L : StackFiniteLocallyFreeModule X)
    {c : X'.toSchPseudofunctor.CoGrothendieck} {z : X.toSchPseudofunctor.CoGrothendieck}
    (α : (map g).obj c ⟶ z)
    (x : X'.toSchPseudofunctor.CoGrothendieck)
    (m : L.carrier.val.obj (op ((map g).obj x)))
    (t : X.toSchPseudofunctor.obj ⟨op x.base⟩)
    (ht : t = ((map g).obj x).fiber)
    (n : L.carrier.val.obj (op ⟨x.base, t⟩)) (hn : HEq n m)
    (a : (⟨x.base, t⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ z)
    (φ : Over.mk a.base ⟶ (MorphismProperty.Over.forget _ _ z.base).obj
      ((totalSpaceScheme z.base).obj (L.pullback z)))
    (ha : n = bundleChartSection L a φ)
    (u : x.base ⟶ c.base) (hu : u ≫ α.base = a.base) :
    ∃ β : x ⟶ c, ∃ ψ : Over.mk ((map g).map β ≫ α).base ⟶
        (MorphismProperty.Over.forget _ _ z.base).obj ((totalSpaceScheme z.base).obj (L.pullback z)),
      ψ.left = φ.left ∧ m = bundleChartSection L ((map g).map β ≫ α) ψ := by
  subst t
  have en : n = m := eq_of_heq hn
  obtain ⟨b, -, hb⟩ := StackBigFlatSite.factor_over X.toSchPseudofunctor X.isGroupoid a α u hu
  let := (isClosedImmersion_map_fullyFaithful g hg).1
  let β : x ⟶ c := (map g).preimage b
  have h : (map g).map β ≫ α = a := by rw [show (map g).map β = b from (map g).map_preimage b, hb]
  refine ⟨β, ?_⟩
  rw [h]
  exact ⟨φ, rfl, en.symm.trans ha⟩

end HodgeAtoms.Stack
