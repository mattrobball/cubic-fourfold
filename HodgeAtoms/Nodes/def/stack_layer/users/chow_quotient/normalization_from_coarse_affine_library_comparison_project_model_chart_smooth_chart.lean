module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.atlas_presentation
import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Stacks.ClosedSubsetSeparationAlgebraicStack

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Chart over `B` from the étale atlas `p`: packing `p` as a morphism of stacks over `Spec K`
from the scheme stack of `U` over `Spec K` (through `bU`), and restricting the smooth atlas
given by `p` to the big site `B` (via `StacksBridge.exists_atlasPresentation`), gives a smooth
chart `f` from the scheme stack of `U` over `B` to the algebraic stack associated to `W`. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_chart.smooth_chart"]
theorem normalization_from_coarse_affine_library_comparison_project_model_chart_smooth_chart
    (K : Type u) [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (bU : U ⟶ Spec (CommRingCat.of K))
    (hbU : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      (W.W.toStackOver X).str ((p.app (.mk (op T))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (T ⟶ U)) from ⟨⟨h⟩⟩)) = h ≫ bU)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (hBU : B.Contains U) :
    ∃ (pHom : StackOver.Hom ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩
        (W.W.toStackOver X))
      (f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶
        StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA),
      pHom.left = p ∧ Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS f := by
  have hpSmooth : IsRepresentableWith (HoldsViaSome @Smooth) p := by
    obtain ⟨hF, hG, hrep⟩ := hpEt
    refine ⟨hF, hG, fun T t => ?_⟩
    obtain ⟨R, π, hπ⟩ := hrep T t
    exact ⟨R, π, inferInstanceAs (Smooth (yoneda.preimage (π.a ≫ R.toBase)))⟩
  let A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor :=
    ⟨U, p, hpSmooth, hpSurj⟩
  have hStrA : (W.W.toStackOver X).atlasStr A = bU := by
    have h := hbU U (𝟙 U)
    simpa using h
  let Uover : StackOver (Spec (CommRingCat.of K)) :=
    ⟨schemeStack U, HodgeAtoms.schemeStackMap bU⟩
  have hUoverStr : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      Uover.str (show (schemeStack U).toSchPseudofunctor.obj (.mk (op T)) from
        ⟨⟨h⟩⟩) = h ≫ bU := fun T h => rfl
  let pHom : StackOver.Hom Uover (W.W.toStackOver X) :=
    StackOver.Hom.mk' p (by
      intro T x
      obtain ⟨⟨h⟩⟩ := x
      rw [hUoverStr T h]
      exact hbU T h)
  obtain ⟨f₀, hrepB, _, hsmoothRel⟩ :=
    StacksBridge.exists_atlasPresentation B _ hS _ h𝒳 hA A hBU
  let Uo : Stacks.AlgebraicGeometry.BigFppfOver B (Spec (CommRingCat.of K)) hS :=
    Stacks.AlgebraicGeometry.siteObject B _ hS hBU ((W.W.toStackOver X).atlasStr A)
  let fB : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS Uo ⟶
        ⟨StacksBridge.toCatFiberedInGroupoids B _ hS _,
          StacksBridge.isAlgebraicStack_toCatFiberedInGroupoids.{u, u} B _ hS _ h𝒳 hA⟩ :=
      Bicategory.InducedBicategory.mkHom
        (Bicategory.InducedBicategory.mkHom f₀)
  have hfB : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS fB :=
    Stacks.AlgebraicGeometry.Stack.isSmooth_of_isRelativelySmooth.{u, u} B _ hS fB
      ⟨hrepB, hsmoothRel⟩
  have hf' : ∃ f : Stacks.AlgebraicGeometry.Stack.schemeStack.{u, u} B _ hS
        (Stacks.AlgebraicGeometry.siteObject B _ hS hBU bU) ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA,
      Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth B _ hS f := by
    rw [StacksBridge.toAlgebraicStack_eq, ← hStrA]
    exact ⟨fB, hfB⟩
  obtain ⟨f, hf⟩ := hf'
  exact ⟨pHom, f, rfl, hf⟩

end HodgeAtoms.Stack.IntegralSubstack
