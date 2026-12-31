module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_representation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.pullback_open_fiberwise_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Pulling a representable open immersion `j : V ⟶ Y` back along `h_S ≃ X ⟶ Y`, when the
projection `X ×_Y V ⟶ V` is a fibrewise equivalence, gives an open subscheme `U ⊆ S` and a
fibrewise equivalence `h_U ⟶ V` over `Y`. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.pullback_open"]
theorem birational_algSpace_scheme_open_pullback_open
    {B S : Scheme.{u}} {X Y V : StackOver B}
    (e : StackInGroupoids.Hom (schemeStack S) X.X) (he : e.IsFiberwiseEquiv)
    (p : StackOver.Hom X Y) (j : StackOver.Hom V Y)
    (hj : representableOpenImmersion _ _ j.left)
    (hProj : ∀ b : Scheme.{u}ᵒᵖ,
      ((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p.left j.left).app ⟨b⟩).toFunctor.IsEquivalence) :
    ∃ (U : Scheme.{u}) (ι : U ⟶ S) (k : StackInGroupoids.Hom (schemeStack U) V.X),
      IsOpenImmersion ι ∧ k.IsFiberwiseEquiv ∧
      Nonempty
        (((show (schemeStack U).toSchPseudofunctor ⟶ _ from
              (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp e) ≫
            (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
          (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
            k.vcomp j.left)) := by
  let t : (schemeStack S).toSchPseudofunctor.StrongTrans Y.X.toSchPseudofunctor :=
    e.vcomp p.left
  obtain ⟨U, ι, φ, hι, hφ, hProjection, hFactor⟩ :=
    representableOpenImmersion_pullback_representation t j.left hj
  let fst : StackInGroupoids.Hom (twoFibreProductStack j.left t) V.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} j.left t
  let k : StackInGroupoids.Hom (schemeStack U) V.X := φ.vcomp fst
  have hFst : fst.IsFiberwiseEquiv :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff fst).2 fun T =>
      twoFibreProductFst_isFiberwiseEquiv_of_comp_left e he p.left j.left hProj (op T)
  have hk : k.IsFiberwiseEquiv := hφ.comp hFst
  have hα : Nonempty
      (((show (schemeStack U).toSchPseudofunctor ⟶ _ from
            (HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)).vcomp e) ≫
          (show _ ⟶ Y.X.toSchPseudofunctor from p.left)) ≅
        (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          k.vcomp j.left)) := by
    obtain ⟨α⟩ := hFactor
    let hιStack : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor :=
      HodgeAtoms.Stack.ofPresheafHom (yoneda.map ι)
    let α' : (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        (hιStack.vcomp e).vcomp p.left) ≅
      (show (schemeStack U).toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
        k.vcomp j.left) :=
      Bicategory.associator hιStack e p.left ≪≫ α
    exact ⟨α'⟩
  exact ⟨U, ι, k, hι, hk, hα⟩

end HodgeAtoms.Stack
