module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.space_representation
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.finite_inertia_slice_quotient_map_etale_faithful
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Thinness of the fibres of `W0 ×_X h_T` in the slice quotient setup
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits

namespace HodgeAtoms.Stack

universe u

/-- Thinness of `W0 ×_X h_T`: in the setup of
`finite_inertia_slice_quotient_map_etale_faithful`, between any two objects of
any fibre of the 2-fibre product of `f0` with a scheme point `t : h_T → X`
there is at most one morphism. The second components of two morphisms agree
(the fibre of a scheme stack is discrete), their compatibility squares then
give the same image under `f0` after cancelling the structural isomorphism,
and global faithfulness of `f0` gives equality of the first components. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_thin"]
theorem finiteInertia_sliceQuotientMapEtaleThin (X : StackInGroupoids.{u})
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
    ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
      (b : Scheme.{u}ᵒᵖ)
      (c d : CategoricalPullback (f0.app ⟨b⟩).toFunctor (t.app ⟨b⟩).toFunctor),
      Subsingleton (c ⟶ d) := by
  intro T t b c d
  have hfaith : ∀ {S : Scheme.{u}} (z z' : W0.toSchPseudofunctor.obj ⟨op S⟩),
      Function.Injective
        (fun α : z ⟶ z' => (f0.app ⟨op S⟩).toFunctor.map α) :=
    finiteInertia_sliceQuotientMapEtaleFaithful X U' P GP W0 a0 R0rep ε
      hεs hεt ha0 ha0surj a' R'rep R' ε' s' t' hε's hε't ι hι hGPs hGPt f0 η hηiso
      hcompat
  refine ⟨fun φ ψ => ?_⟩
  have hsnd : φ.snd = ψ.snd := Discrete.hom_eq
  have hmap : (f0.app ⟨b⟩).toFunctor.map φ.fst =
      (f0.app ⟨b⟩).toFunctor.map ψ.fst := by
    have hφ := φ.w
    have hψ := ψ.w
    rw [hsnd] at hφ
    exact (cancel_mono d.iso.hom).mp (hφ.trans hψ.symm)
  have hfst : φ.fst = ψ.fst := hfaith c.fst d.fst hmap
  exact CategoricalPullback.hom_ext hfst hsnd

end HodgeAtoms.Stack
