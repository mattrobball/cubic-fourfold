module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.stacks_bridge.is_algebraic
public import StacksFrontier.AlgebraicGeometry.Stacks.NormalizationBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.closed_substack_properties.closed_substack_is_finite_type
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.chart_locally_of_finite_type
import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

/-- Finiteness of the project model of the normalization, tested on a surjective étale
atlas of `W`. The pullback is the normalization of `U`, finite since `U` is locally of
finite type over a field and hence Nagata. Finiteness descends from this chart. -/
@[blueprint "def.stack_layer.users.chow_quotient.normalization_from_coarse_affine_library_comparison_project_model_finite"]
theorem normalization_from_coarse_affine_library_comparison_project_model_finite (K : Type u)
    [Field K]
    (X : StackOver (Spec (CommRingCat.of K))) (W : IntegralClosedSubstack X)
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{u}) (hS : B.Contains (Spec (CommRingCat.of K)))
    (h𝒳 : IsAlgebraicStack (W.W.toStackOver X).X)
    (hA : ∃ (A : SmoothAtlas (W.W.toStackOver X).X.toSchPseudofunctor)
      (R : SpaceRep A.map A.map) (π : EtalePresentation R.space),
      B.Contains A.U ∧ B.Contains π.U)
    (𝒳ν : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.{u, u} B (Spec (CommRingCat.of K)) hS)
    (ν : 𝒳ν ⟶ StacksBridge.toAlgebraicStack.{u, u} B _ hS _ h𝒳 hA)
    (hint : Stacks.AlgebraicGeometry.Stack.AlgebraicStacks.IsIntegralHom B _ hS ν)
    (S : StackOver (Spec (CommRingCat.of K))) (hSAlg : IsAlgebraicStack S.X)
    (hAS : ∃ (A : SmoothAtlas S.X.toSchPseudofunctor) (R : SpaceRep A.map A.map)
      (π : EtalePresentation R.space), B.Contains A.U ∧ B.Contains π.U)
    (νproj : StackOver.Hom S (W.W.toStackOver X))
    (e : Bicategory.Equivalence
      (StacksBridge.toAlgebraicStack.{u, u} B _ hS S hSAlg hAS) 𝒳ν)
    (hiso : Nonempty (StacksBridge.toAlgebraicStackMap.{u, u} B _ hS hSAlg hAS h𝒳 hA νproj ≅
      e.hom ≫ ν))
    (U : Scheme.{u})
    (p : (schemeStack U).toSchPseudofunctor.StrongTrans W.W.toStack.toSchPseudofunctor)
    (hpEt : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hpSurj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (hUfin : ∀ V : U.Opens, IsCompact (V : Set U) → (irreducibleComponents V).Finite)
    (R : SpaceRep νproj.left p)
    (hR : Nonempty (Over.mk (yoneda.map (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin)) ≅ Over.mk R.toBase)) :
    IsRepresentableWith
      (fun {Z : SchemePresheaf.{u}} {T : Scheme.{u}} (q' : Z ⟶ yoneda.obj T) =>
        MorphismProperty.map (@IsFinite.{u}) yoneda q') νproj.left := by
  have hlft := chart_locallyOfFiniteType (W.W.toStackOver X)
    (HodgeAtoms.Stack.closedSubstack_is_finite_type X W) U p hpEt
  have hNag : Stacks.IsNagataScheme U :=
    @Stacks.AlgebraicGeometry.isNagataScheme_of_locallyOfFiniteType_over_field.{u} K _ U
      ((W.W.toStackOver X).str ((p.app (.mk (op U))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩))) hlft
  have hfin : IsFinite (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) :=
    Stacks.AlgebraicGeometry.Scheme.isFinite_normalization hNag hUfin
  exact HodgeAtoms.Stack.isRepresentableWith_isFinite_of_atlas νproj.left p hpEt hpSurj
    (Stacks.AlgebraicGeometry.Scheme.normalization U hUfin) hfin R hR

end HodgeAtoms.Stack.IntegralSubstack
