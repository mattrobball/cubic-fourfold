module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_atlas
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_glue_strong_trans
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_smooth_rep_of_summands
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».coproduct_surj_rep_of_summands

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- A family of smooth representable morphisms `h_{U_i} ⟶ X` into a stack in groupoids that is
jointly surjective on geometric points glues to a smooth surjective atlas of `X` whose source
scheme is isomorphic to the coproduct `∐ U_i`. -/
@[blueprint "coproduct_smooth_atlas_of_summands"]
theorem coproduct_smoothAtlas_of_summands
    (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u})
    (q : ∀ i, (schemeStack (U i)).toSchPseudofunctor.StrongTrans X.toSchPseudofunctor)
    (hSmooth : ∀ i, IsRepresentableWith (HoldsViaSome @Smooth) (q i))
    (hSurj : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (x : X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
        ∃ (i : I) (a : Spec (CommRingCat.of K) ⟶ U i),
          Nonempty (((q i).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (Spec (CommRingCat.of K) ⟶ U i)) from ⟨⟨a⟩⟩) ≅ x)) :
    ∃ atlas : SmoothAtlas X.toSchPseudofunctor,
      Nonempty (atlas.U ≅ ∐ U) := by
  -- Decomposition: the strong transformations glue to one from the stack of the coproduct
  -- (coproduct_glue_strong_trans), and representability with smooth, resp. surjective,
  -- projections descends from the summands to the glued transformation
  -- (coproduct_smooth_rep_of_summands, coproduct_surj_rep_of_summands).
  obtain ⟨qσ, hcompat⟩ := coproduct_glueStrongTrans_of_summands X U q
  have hRep : ∀ i, IsRepresentableWith
      (HoldsViaSome (fun {S T : Scheme.{u}} (_ : S ⟶ T) => True)) (q i) := by
    intro i
    refine ⟨(hSmooth i).1, (hSmooth i).2.1, ?_⟩
    intro T t
    obtain ⟨R, hR⟩ := (hSmooth i).2.2 T t
    obtain ⟨π, _hπ⟩ := hR
    exact ⟨R, π, trivial⟩
  exact ⟨⟨∐ U, qσ,
    coproduct_smoothRep_of_summands X U q qσ hcompat hSmooth,
    coproduct_surjRep_of_summands X U q qσ hcompat hRep hSurj⟩,
    ⟨Iso.refl _⟩⟩

end HodgeAtoms.Stack
