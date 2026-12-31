module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_space_rep_of_summands
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.IsAlgClosed.Basic

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Representability with surjective projections descends from a jointly geometric-point
surjective family of summands of a coproduct scheme to the glued strong transformation from the
stack of the coproduct. -/
@[blueprint "coproduct_surj_rep_of_summands"]
theorem coproduct_surjRep_of_summands (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    (hRep : ∀ i, IsRepresentableWith (HoldsViaSome (fun {S T : Scheme.{u}} (_ : S ⟶ T) => True)) (q i))
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        ∃ (i : I) (a : Spec (CommRingCat.of K) ⟶ U i),
          Nonempty (((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ U i)) from ⟨⟨a⟩⟩) ≅ x)) :
    IsRepresentableWith (HoldsViaSome @Surjective) qσ := by
  classical
  have hX : IsGroupoidValued X.toSchPseudofunctor := by
    intro T
    exact X.isGroupoid T
  have hC : IsGroupoidValued (schemeStack (∐ U)).toSchPseudofunctor := by
    intro T
    infer_instance
  refine ⟨hC, hX, ?_⟩
  intro T t
  choose hRi _hhRi using fun i => (hRep i).2.2 T t
  obtain ⟨R⟩ := coproductSpaceRep_of_summands X U q qσ hcompat t hRi
  exact ⟨R, coproductSurj_spaceRep_of_summands X U q qσ hcompat t R hRi hSurj⟩

end HodgeAtoms.Stack
