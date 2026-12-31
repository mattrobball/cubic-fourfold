module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_thin
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.iso_class_presheaf_two_fibre_product_isSheaf_of_thin
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.EssentiallySmall
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# The iso-class presheaf of `W0 ×_X h_T` is a sheaf in the slice quotient setup
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- The presheaf of isomorphism classes of `W0 ×_X h_T` is an fppf sheaf: in
the setup of `finite_inertia_slice_quotient_map_etale_thin`, assuming the
isomorphism classes in each fibre form a `u`-small set, thinness of the fibres
of the 2-fibre product gives the sheaf condition by
`iso_class_presheaf_two_fibre_product_isSheaf_of_thin`. The smallness
assumption is kept explicit: lifts to the atlas `a0` exist only locally, so
smallness does not follow from the representing space of the composite
without a boundedness argument. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_sheaf"]
theorem finiteInertia_sliceQuotientMapEtaleSheaf (X : StackInGroupoids.{u})
    (U' P : Scheme.{u}) (GP : AffineSchemeGroupoid U' P)
    (W0 : StackInGroupoids.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U') W0)
    (R0rep : SpaceRep a0 a0) (ε : yoneda.obj P ≅ R0rep.space)
    (hεs : ε.hom ≫ R0rep.toSource = yoneda.map GP.source)
    (hεt : ε.hom ≫ R0rep.toBase = yoneda.map GP.target)
    (ha0 : IsRepresentableWith
      (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) a0)
    (ha0surj : IsRepresentableWith (HoldsViaSome @Surjective) a0)
    (a' : StackInGroupoids.Hom (schemeStack U') X)
    (R'rep : SpaceRep a' a') (R' : Scheme.{u}) (ε' : yoneda.obj R' ≅ R'rep.space)
    (s' t' : R' ⟶ U')
    (hε's : ε'.hom ≫ R'rep.toSource = yoneda.map s')
    (hε't : ε'.hom ≫ R'rep.toBase = yoneda.map t')
    (ι : P ⟶ R') (hι : IsOpenImmersion ι)
    (hGPs : ι ≫ s' = GP.source) (hGPt : ι ≫ t' = GP.target)
    (f0 : StackInGroupoids.Hom W0 X)
    (η : Pseudofunctor.StrongTrans.Modification (a0.vcomp f0) a')
    (hηiso : ∀ (T : Scheme.{u})
      (a : (schemeStack U').toSchPseudofunctor.obj (.mk (op T))),
      IsIso ((η.app (.mk (op T))).toNatTrans.app a))
    (hcompat : ∀ {T : Scheme.{u}} (g : T ⟶ P)
      (hsrc : (R0rep.objOf (ε.hom.app (op T) g)).fst =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).fst)
      (htgt : (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).snd),
      (f0.app ⟨op T⟩).toFunctor.map (R0rep.objOf (ε.hom.app (op T) g)).iso.hom ≫
          (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).snd =
        (η.app (.mk (op T))).toNatTrans.app (R0rep.objOf (ε.hom.app (op T) g)).fst ≫
          (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj hsrc) ≪≫
            (R'rep.objOf (ε'.hom.app (op T) (g ≫ ι))).iso ≪≫
            (eqToIso (congrArg (a'.app ⟨op T⟩).toFunctor.obj htgt)).symm).hom) :
    ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X)
      (hsmall : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
        (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)))),
      Presieve.IsSheaf Scheme.fppfTopology (isoClassPresheaf
        (fun b : Scheme.{u}ᵒᵖ =>
          CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor)
        (fun {b b'} v => TauCeti.Stack.twoFiberProduct.map.{u + 1, u} f0 t v)
        (fun b => twoFibreProductMapId.{u, u + 1} f0 t b)
        (fun v w => TauCeti.Stack.twoFiberProduct.mapCompIso.{u + 1, u} f0 t v w
          (v ≫ w) rfl)) := by
  intro T t hsmall
  haveI : ∀ b : Scheme.{u}ᵒᵖ, Small.{u, u + 1} (Quotient (isIsomorphicSetoid
      (CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor))) :=
    hsmall
  have hthin : ∀ (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) :=
    finiteInertia_sliceQuotientMapEtaleThin X U' P GP W0 a0 R0rep ε
      hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
      hcompat T t
  exact iso_class_presheaf_two_fibre_product_isSheaf_of_thin f0 t hthin

end HodgeAtoms.Stack
