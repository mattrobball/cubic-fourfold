module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Sober
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.proper_morphism_dm_stacks
public import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.normalization_datum
public import HodgeAtoms.Nodes.«def».stack_layer.points.basic
public import HodgeAtoms.Nodes.«def».stack_layer.points_topology
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import StacksFrontier.AlgebraicGeometry.Variety.FindingAffineOpens.OpenImmersionCriterion

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack

namespace HodgeAtoms.Stack

universe u

/-- Density step for the generic fibre: if a scheme `V` maps to the representing
algebraic space `R.space` by a morphism that is surjective on points and sends every
generic point of `V` to the same point of `R.space`, then the image of a generic point
of `V` is a generic point of the point space of `R.space`. Indeed the point topology
makes the composite `V -> R.space` continuous, every point of the scheme `V` is a
specialization of a generic point of an irreducible component, and surjectivity then
puts every point of `R.space` in the closure of that image. -/
@[blueprint "contracted_image.normalization_generic_fibre_scheme.generic_fibre_space_irreducible.generic_point_dense"]
theorem normalizationGenericFibre_space_irreducible_generic_point_dense {K : Type u} [Field K]
    (k : ℤ) (hk : 0 ≤ k)
    (M₁ M₂ : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hM₁ : IsDeligneMumford (StackOver.ofAlgSpace M₁).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₁) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₁))
    (hM₂ : IsDeligneMumford (StackOver.ofAlgSpace M₂).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M₂) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M₂))
    (hM₂_int : integralAlgebraicSpace M₂.left)
    (B : Scheme.{u}) (jB : yoneda.obj B ⟶ M₂.left.obj)
    (hB_ne : Nonempty B) [AlgebraicGeometry.IsIntegral B]
    (hjB_open : (@IsOpenImmersion).presheaf jB)
    (hjB_dense : DenseRange (Points.map jB))
    (hB_dim : topologicalKrullDim B = WithBot.some (Int.toNat k : ℕ∞))
    (MW₁ : IntegralClosedSubstack (StackOver.ofAlgSpace M₁))
    (hMW₁_top : MW₁.W.objects.prop = ⊤)
    (hMW₁_dim : MW₁.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (νM₁ : normalizationDatum (StackOver.ofAlgSpace M₁) MW₁)
    (g : M₁ ⟶ M₂)
    (gStack : StackOver.Hom (StackOver.ofAlgSpace M₁) (StackOver.ofAlgSpace M₂))
    (hg_eq : gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom)
    (hg_proper : IsProperMorphismDMStacks hM₁ hM₂ gStack)
    (hg_dense : DenseRange (Points.map g.left.hom))
    (R : (
      let iν : StackOver.Hom νM₁.source (StackOver.ofAlgSpace M₁) :=
        show νM₁.source.toOver ⟶ (StackOver.ofAlgSpace M₁).toOver from
          νM₁.nu ≫ ClosedSubstack.inclusionOver (StackOver.ofAlgSpace M₁) MW₁.W
      let t : (schemeStack (Spec (B.residueField (genericPoint B)))).toSchPseudofunctor.StrongTrans
          (StackOver.ofAlgSpace M₂).X.toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom
          (yoneda.map (B.fromSpecResidueField (genericPoint B)) ≫ jB)
      SpaceRep (Pseudofunctor.StrongTrans.vcomp iν.left gStack.left) t))
    (V : Scheme.{u}) (ψ : yoneda.obj V ⟶ R.space)
    (hψsurj : Function.Surjective (Points.map ψ))
    (hψuniq : ∀ v w : V, v ∈ genericPoints V → w ∈ genericPoints V →
      Points.map ψ (schemePoint V v) = Points.map ψ (schemePoint V w))
    (v0 : V) (hv0 : v0 ∈ genericPoints V) :
    IsGenericPoint (Points.map ψ (schemePoint V v0)) Set.univ := by
  classical
  have hcont : Continuous (fun v : V => Points.map ψ (schemePoint V v)) :=
    continuous_iSup_rng (i := V)
      (continuous_iSup_rng (i := ψ) continuous_coinduced_rng)
  have hschemePoint_surj : Function.Surjective (schemePoint V) := by
    intro p
    obtain ⟨ξ, rfl⟩ := Points.exists_rep p
    obtain ⟨hsub, hne⟩ := isSpecOfField_subsingleton ξ.isSpecOfField
    let s : ξ.S := Classical.choice hne
    let m : ξ.S ⟶ V := yoneda.preimage (yonedaEquiv.symm ξ.x)
    refine ⟨m s, ?_⟩
    rw [← schemePoint_map, schemePoint_eq, Points.map_mk]
    apply Points.sound
    refine ⟨Spec (ξ.S.residueField s), ⟨_, Field.toIsField _, ⟨Iso.refl _⟩⟩, 𝟙 _,
      ξ.S.fromSpecResidueField s, ?_⟩
    simp [m, CategoryTheory.yonedaEquiv, CategoryTheory.yoneda]
  rw [IsGenericPoint, Set.eq_univ_iff_forall]
  intro ρ
  obtain ⟨p, hp⟩ := hψsurj ρ
  obtain ⟨x, hx⟩ := hschemePoint_surj p
  obtain ⟨v', hv'gen, hv'spec⟩ := Stacks.AlgebraicGeometry.exists_genericPoint_specializes x
  have hspec : Points.map ψ (schemePoint V v') ⤳ Points.map ψ (schemePoint V x) :=
    hv'spec.map hcont
  rw [hψuniq v' v0 hv'gen hv0] at hspec
  rw [← hp, ← hx]
  exact specializes_iff_mem_closure.mp hspec

end HodgeAtoms.Stack
