module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import HodgeAtoms.Nodes.«def».chow.stack_points_topology
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_scheme_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.points_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.dense_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.snd_equiv_base_change
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A dense open over which a stack morphism is an equivalence is represented by an open subscheme
when the source is represented by an integral scheme. -/
@[blueprint "birational_alg_space.scheme_open_from_projection"]
theorem birational_algSpace_scheme_open_from_projection
    {B S : Scheme.{u}} [IsIntegral S] {X Y V : StackOver B}
    (e : StackInGroupoids.Hom (schemeStack S) X.X)
    (he : ∀ b : Scheme.{u}ᵒᵖ, (e.app ⟨b⟩).toFunctor.IsEquivalence)
    (p : StackOver.Hom X Y) (j : StackOver.Hom V Y)
    (hj : representableOpenImmersion _ _ j.left)
    (hV : Nonempty (StackPoints V.X))
    (g : StackPoints V.X → StackPoints Y.X) (hg : DenseRange g)
    (hg_points : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) V.X) (z : T),
      g (StackPoints.ofScheme t z) = StackPoints.ofScheme (t.vcomp j.left) z)
    (hProj : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j.left).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (U : Scheme.{u}) (_ : Nonempty U)
      (i : StackInGroupoids.Hom (schemeStack U) X.X)
      (jU : StackInGroupoids.Hom (schemeStack U) Y.X),
      representableOpenImmersion _ _ i ∧ representableOpenImmersion _ _ jU ∧
      DenseRange (StackPoints.ofScheme i) ∧ DenseRange (StackPoints.ofScheme jU) ∧
      Nonempty
        (((show (schemeStack U).toSchPseudofunctor ⟶ _ from i) ≫
            (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from jU)) ∧
      (∀ b : Scheme.{u}ᵒᵖ,
        ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left jU).app ⟨b⟩).toFunctor.IsEquivalence) ∧
      Set.range (StackPoints.ofScheme jU) = Set.range g := by
  have he' : StackInGroupoids.Hom.IsFiberwiseEquiv e :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).2 fun T => he (op T)
  obtain ⟨U, ι, k, hι, hk, hα⟩ :=
    birational_algSpace_scheme_open_pullback_open e he' p j hj hProj
  have hSurj := stackPoints_ofScheme_surjective_of_isFiberwiseEquiv k hk
  have hRange : Set.range (StackPoints.ofScheme (k.vcomp j.left)) = Set.range g := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨StackPoints.ofScheme k z, hg_points U k z⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨z, rfl⟩ := hSurj v
      exact ⟨z, (hg_points U k z).symm⟩
  obtain ⟨v⟩ := hV
  obtain ⟨z, -⟩ := hSurj v
  have : IsOpenImmersion ι := hι
  have : Nonempty U := ⟨z⟩
  refine ⟨U, ⟨z⟩, _, k.vcomp j.left,
    representableOpenImmersion_schemeOpen_vcomp_equiv ι e he',
    representableOpenImmersion_vcomp_of_isFiberwiseEquiv k hk j.left hj,
    denseRange_stackPoints_schemeOpen_vcomp_equiv ι e he', ?_, hα,
    twoFibreProductSnd_isEquivalence_vcomp p.left j.left k hProj, hRange⟩
  have hD : Dense (Set.range (StackPoints.ofScheme (k.vcomp j.left))) := by
    rw [hRange]
    exact hg
  exact hD

end HodgeAtoms.Stack
