module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_space_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_space_rep_of_summands
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Representability with smooth projections descends from the summands of a coproduct scheme to
the glued strong transformation from the stack of the coproduct. -/
@[blueprint "coproduct_smooth_rep_of_summands"]
theorem coproduct_smoothRep_of_summands (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (qσ : (schemeStack (∐ U)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hcompat : ∀ i, Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack (U i)).toSchPseudofunctor) (G := X.toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp (schemeStackMap (Limits.Sigma.ι U i)) qσ) (q i)))
    (hSmooth : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (q i)) :
    IsRepresentableWith (HoldsViaSome @Smooth) qσ := by
  classical
  have hX : IsGroupoidValued X.toSchPseudofunctor := by
    intro T
    exact X.isGroupoid T
  have hC : IsGroupoidValued (schemeStack (∐ U)).toSchPseudofunctor := by
    intro T
    infer_instance
  refine ⟨hC, hX, ?_⟩
  intro T t
  choose hRi hhRi using fun i => (hSmooth i).2.2 T t
  obtain ⟨R⟩ := coproductSpaceRep_of_summands X U q qσ hcompat t hRi
  exact ⟨R, coproductSmooth_spaceRep_of_summands X U q qσ hcompat t R hRi hhRi⟩

end HodgeAtoms.Stack
