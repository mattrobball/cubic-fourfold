module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_cover
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.separated_descent_atlas_lift
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_point_bridge
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import StacksFrontier.AlgebraicGeometry.Size.Cutoff

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.StacksBridge

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Let `𝒳` be an algebraic stack over `S` with a smooth atlas whose scheme lies in the big fppf
site `B` (and an étale presentation in `B` of the self-fibre product of its atlas map). If
`Isom_T(a, b) ⟶ h_T` is proper for every scheme `T` of `B` and every two objects `a`, `b` of
`𝒳` over `T` with the same structure map to `S`, then it is proper for every scheme `T`: `𝒳` is
separated in the sense of `dmFiniteTypeProperStacks`. -/
@[blueprint "def.stack_layer.stacks_bridge.separated_descent"]
theorem isSeparatedStack_of_forall_contains (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) {S : Scheme.{u}}
    (𝒳 : StackOver S) (h𝒳 : IsAlgebraicStack 𝒳.X)
    (hA : ∃ (A : SmoothAtlas 𝒳.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (h : ∀ (T : Scheme.{u}), B.Contains T →
      ∀ (a b : StackInGroupoids.Hom (schemeStack T) 𝒳.X),
        𝒳.str ((a.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) =
          𝒳.str ((b.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) →
        ∀ R : SpaceRep a b, IsProperHom R.isomToBase) :
    dmFiniteTypeProperStacks.IsSeparatedStack 𝒳 := by
  refine ⟨h𝒳, fun T a b hab R => ?_⟩
  obtain ⟨A, -, -, hAU, -⟩ := hA
  -- the self-fibre product of the atlas over `S` lies in `B`
  let W := pullback (𝒳.atlasStr A) (𝒳.atlasStr A)
  have hW : B.Contains W := Stacks.AlgebraicGeometry.Scheme.size_pullback_lt _ _ hAU hAU
  let a₀ : StackInGroupoids.Hom (schemeStack W) 𝒳.X :=
    (HodgeAtoms.schemeStackMap (pullback.fst (𝒳.atlasStr A) (𝒳.atlasStr A))).vcomp A.map
  let b₀ : StackInGroupoids.Hom (schemeStack W) 𝒳.X :=
    (HodgeAtoms.schemeStackMap (pullback.snd (𝒳.atlasStr A) (𝒳.atlasStr A))).vcomp A.map
  have hab₀ : 𝒳.str ((a₀.app (.mk (op W))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) =
      𝒳.str ((b₀.app (.mk (op W))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (W ⟶ W)) from ⟨⟨𝟙 W⟩⟩)) := by
    refine (str_atlasMap 𝒳 A W _).trans (Eq.trans ?_ (str_atlasMap 𝒳 A W _).symm)
    exact pullback.condition
  obtain ⟨R₀, -⟩ := (h𝒳.diagonal W a₀).2.2 W b₀
  obtain ⟨T', e, φ, he, hes, ha, hb⟩ := exists_etale_cover_atlas_pair 𝒳 A a b hab
  exact isProperHom_isomToBase_of_etale_cover R e he hes φ R₀ (h W hW a₀ b₀ hab₀ R₀) ha hb

end HodgeAtoms.Stack.StacksBridge
