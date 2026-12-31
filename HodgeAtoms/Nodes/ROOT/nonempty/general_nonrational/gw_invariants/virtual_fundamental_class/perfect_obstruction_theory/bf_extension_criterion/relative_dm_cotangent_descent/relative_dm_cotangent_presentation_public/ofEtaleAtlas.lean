module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_atlas_exists
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation

public noncomputable section

namespace HodgeAtoms.Stack

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u



namespace RelativeDmCotangentPresentation

variable {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}

/-- Given a morphism of stacks `f : X → S`, an algebraic stack `S`, a smooth
atlas `a` of `S`, and a representable étale and surjective morphism
`v : schemeStack U → X` from a scheme, construct a compatible relative DM
cotangent presentation of `f`. -/
def ofEtaleAtlas (hS : IsAlgebraicStack S) (a : SmoothAtlas S.toSchPseudofunctor)
    {U : Scheme.{u}} (v : StackInGroupoids.Hom (schemeStack U) X)
    (hv : IsRepresentableWith (HoldsViaSome @Etale) v)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) v) :
    RelativeDmCotangentPresentation f := by
  let H := relativeDmCotangentAtlas_exists hS f a v hv hsurj
  let b := H.choose
  let k := H.choose_spec.choose
  let r := H.choose_spec.choose_spec.choose_spec.choose
  let h := H.choose_spec.choose_spec.choose_spec.choose_spec
  let ex := h.1.some
  let es := h.2.1.some
  let left := Bicategory.whiskerRightIso ex f
  let right := Bicategory.associator r (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f a.map) f ≪≫
    Bicategory.whiskerLeftIso r (twoFibreProductComm.{u, u + 1} f a.map) ≪≫
    (Bicategory.associator r (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f a.map) a.map).symm ≪≫
    Bicategory.whiskerRightIso es a.map
  let θ := left.symm ≪≫ right
  refine ⟨a, b, k, θ.symm, r, ex, es, ?_, h.2.2.2⟩
  change left ≪≫ left.symm ≪≫ right = right
  exact Iso.self_symm_id_assoc left right


end RelativeDmCotangentPresentation
end HodgeAtoms.Stack
