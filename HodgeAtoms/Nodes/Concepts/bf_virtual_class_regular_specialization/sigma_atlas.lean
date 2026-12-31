module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_glue
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Limits.Coproduct
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.stack_points_of_scheme_eq_of_modification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

/-- A finite covering by noetherian étale charts gives a single
noetherian atlas, with the prescribed point maps on the summands. -/
theorem regularSpecialization_sigmaAtlas {I : Type} [Fintype I]
    (U : I → Scheme.{0}) [hU : ∀ i, IsNoetherian (U i)]
    {X : StackInGroupoids.{0}} (hX : IsAlgebraicStack X)
    (t : ∀ i, StackInGroupoids.Hom (schemeStack (U i)) X)
    (ht : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (t i))
    (cover : ∀ x : StackPoints X, ∃ (i : I) (z : U i), StackPoints.ofScheme (t i) z = x) :
    IsNoetherian (∐ U : Scheme.{0}) ∧
    ∃ p : StackInGroupoids.Hom (schemeStack (∐ U)) X,
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      (∀ i, Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        ((schemeStackMap (Sigma.ι U i)).vcomp p) (t i))) ∧
      ∀ i (x : U i), StackPoints.ofScheme p (Sigma.ι U i x) = StackPoints.ofScheme (t i) x := by
  obtain ⟨p, he, hs, h⟩ := exists_etale_surjective_coproduct_chart hX U t ht cover
  refine ⟨?_, p, he, hs, h, ?_⟩
  · let c := sigmaOpenCover U
    have : Finite c.I₀ := inferInstanceAs (Finite I)
    have : ∀ i, CompactSpace (c.X i) := fun i => (hU i).toCompactSpace
    have : IsLocallyNoetherian (∐ U : Scheme.{0}) :=
      (isLocallyNoetherian_iff_openCover c).mpr fun i => (hU i).toIsLocallyNoetherian
    have : CompactSpace (∐ U : Scheme.{0}) := c.compactSpace
    exact ⟨⟩
  · intro i x
    rw [← StackPoints.ofScheme_precomp p (Sigma.ι U i) x, ← schemeStackMap_def]
    exact StackPoints.ofScheme_eq_of_modification (h i).some.hom.as x

end HodgeAtoms.Stack
