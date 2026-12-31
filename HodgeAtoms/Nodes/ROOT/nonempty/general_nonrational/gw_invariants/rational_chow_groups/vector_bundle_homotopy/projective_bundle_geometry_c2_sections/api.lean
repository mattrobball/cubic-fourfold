module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.projective_bundle_geometry_c2_sections
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.finite_locally_free_pullback_delta_hom
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- The pullback tensor comparison is the tensor comparison of the monoidal pullback functor. -/
theorem stackProjectiveBundlePullbackTensorIso_eq_μIso {T' T : Scheme.{u}} (g : T' ⟶ T)
    (A B : FiniteLocallyFreeSheaf T) :
    stackProjectiveBundlePullbackTensorIso g A B =
      (Functor.Monoidal.μIso (FiniteLocallyFreeSheaf.pullback g) A B).symm := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (finiteLocallyFree_pullback_delta_hom g A B).symm
  simp [stackProjectiveBundlePullbackTensorIso]

/-- The tensor comparison of the test modules is made of the three comparisons with the
pullbacks of `F ⊗ L`, `F` and `L`. -/
theorem stackProjectiveBundleTestModuleTensorIso_eq {K : Type u} [Field K]
    (Y : StackOver (Spec (CommRingCat.of K))) (hY : IsDeligneMumford Y.X)
    {ρ : ℕ} (F : StackFiniteLocallyFreeModule Y.X)
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (F.pullback x).rank t = ρ)
    (L : StackFiniteLocallyFreeModule Y.X)
    (hL : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base),
      (L.pullback x).rank t = 1)
    (x : Y.X.toSchPseudofunctor.CoGrothendieck) :
    stackProjectiveBundleTestModuleTensorIso Y hY F hF L hL x =
      stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY
          (stackFiniteLocallyFree_tensor F L)
          (fun x t => (FiniteLocallyFreeSheaf.rank_tensor_apply (F.pullback x)
            (L.pullback x) t).trans
            ((congrArg₂ (· * ·) (hF x t) (hL x t)).trans (mul_one ρ))) x ≪≫
        ((stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY F hF x).symm ⊗ᵢ
          (stackProjectiveBundle_testModuleIsoPullbackCompatible Y hY L hL x).symm) := by
  rfl

/-- The transition isomorphism of a tensor product is the pullback tensor comparison followed by
the tensor product of the transition isomorphisms. -/
theorem stackFiniteLocallyFree_trans_tensor {Z : StackInGroupoids.{u}}
    (M N : StackFiniteLocallyFreeModule Z)
    {y' y : Z.toSchPseudofunctor.CoGrothendieck} (f : y' ⟶ y) :
    stackFiniteLocallyFree_trans (stackFiniteLocallyFree_tensor M N) f =
      stackProjectiveBundlePullbackTensorIso f.base (M.pullback y) (N.pullback y) ≪≫
        (stackFiniteLocallyFree_trans M f ⊗ᵢ stackFiniteLocallyFree_trans N f) :=
  stackFiniteLocallyFree_trans_ofTrans
    (fun z => M.pullback z ⊗ N.pullback z)
    (fun {z' z} b =>
      stackProjectiveBundlePullbackTensorIso b.base (M.pullback z) (N.pullback z) ≪≫
        MonoidalCategory.tensorIso (stackFiniteLocallyFree_trans M b)
          (stackFiniteLocallyFree_trans N b))
    (stackFiniteLocallyFree_tensor_coherence M N).1
    (stackFiniteLocallyFree_tensor_coherence M N).2 f

end HodgeAtoms.Stack
