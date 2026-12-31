module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.PullbackCarrier
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportClopen
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace HodgeAtoms.Stack

/-- Refine two étale neighborhoods simultaneously by an integral affine
scheme, without losing the specified point of the smooth ambient. -/
theorem regularSpecialization_smoothNeighborhood {K : Type} [Field K]
    {X A B : Scheme.{0}} (p : X ⟶ Spec (.of K)) [Smooth p]
    (a : A ⟶ X) (b : B ⟶ X) [Etale a] [Etale b] (x : X)
    (ha : x ∈ Set.range a) (hb : x ∈ Set.range b) :
    ∃ (H : Scheme.{0}) (_ : IsAffine H) (_ : IsIntegral H)
      (f : H ⟶ A) (g : H ⟶ B), Etale f ∧ Etale g ∧ f ≫ a = g ≫ b ∧
        x ∈ Set.range (f ≫ a) := by
  obtain ⟨y, hy⟩ := ha
  obtain ⟨z, hz⟩ := hb
  obtain ⟨w, hw, _⟩ := Scheme.Pullback.exists_preimage_pullback y z (hy.trans hz.symm)
  let q := pullback.fst a b ≫ a ≫ p
  have : Smooth q := by unfold q; infer_instance
  have : IsLocallyNoetherian (pullback a b) := LocallyOfFiniteType.isLocallyNoetherian q
  let U : (pullback a b).Opens := ⟨connectedComponent w,
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian w⟩
  have : ConnectedSpace U.toScheme :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := w))
  have : IsIntegral U.toScheme := Stacks.Chow.isIntegral_of_connectedSpace_of_smooth (U.ι ≫ q)
  let u : U.toScheme := ⟨w, mem_connectedComponent⟩
  obtain ⟨_, ⟨V₀, hV, rfl⟩, hu, _⟩ := U.toScheme.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u) isOpen_univ
  let V : U.toScheme.Opens := V₀
  have : Nonempty V.toScheme := ⟨⟨u, hu⟩⟩
  let t := V.ι ≫ U.ι
  refine ⟨_, hV, isIntegral_of_isOpenImmersion V.ι, t ≫ pullback.fst a b,
    t ≫ pullback.snd a b, inferInstance, inferInstance, ?_, ⟨⟨u, hu⟩, ?_⟩⟩
  · simp only [Category.assoc, pullback.condition]
  · exact (congrArg a hw).trans hy

end HodgeAtoms.Stack
