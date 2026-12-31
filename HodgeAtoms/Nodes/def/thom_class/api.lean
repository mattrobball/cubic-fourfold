module
public import HodgeAtoms.Nodes.def.thom_class
import all HodgeAtoms.Nodes.def.thom_class

public section

open Bundle CategoryTheory Module TauCeti

namespace HodgeAtoms

variable {B : Type} [TopologicalSpace B] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] {E : B → Type} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)] [∀ b, TopologicalSpace (E b)]
  [∀ b, FiniteDimensional ℝ (E b)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- Introduction principle for an oriented Thom class: a class `u` is an oriented Thom class
of `o` if, for every point `b` and every orientation `w` of the model fibre, `u` equals the
Thom class of `o` normalized by `w` and by the positive generator selected by `w`. -/
theorem IsOrientedThomClass.intro {n : ℕ}
    (o : OrientedRealVectorBundle B F E (Fin n))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F))
    (h : ∀ (_b : B) (w : Orientation ℝ F (Fin n))
        (hn : Fintype.card (Fin n) = finrank ℝ F),
      u = o.toVectorBundleOrientation.thomClassOfModel hn w
        (orientedLocalGenerator F (finrank ℝ F)
          (w.reindex ℝ F (finCongr (by simpa using hn)))
          (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm))) :
    IsOrientedThomClass o u := by
  intro b w
  exact h b w _

/-- Elimination principle for an oriented Thom class: an oriented Thom class `u` of `o`
equals, at every point `b` and for every orientation `w` of the model fibre, the Thom class
of `o` normalized by `w` and by the positive generator selected by `w`. -/
theorem IsOrientedThomClass.eq_thomClassOfModel {n : ℕ}
    (o : OrientedRealVectorBundle B F E (Fin n))
    (u : (thomPair F E).singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ)
      (finrank ℝ F))
    (h : IsOrientedThomClass o u) (b : B) (w : Orientation ℝ F (Fin n)) :
    u = o.toVectorBundleOrientation.thomClassOfModel
        ((o.fiberRank b).symm.trans ((trivializationAt F E b).linearEquivAt ℝ b
          (FiberBundle.mem_baseSet_trivializationAt' b)).finrank_eq) w
        (orientedLocalGenerator F (finrank ℝ F)
          (w.reindex ℝ F (finCongr (by
            simpa using ((o.fiberRank b).symm.trans
              ((trivializationAt F E b).linearEquivAt ℝ b
                (FiberBundle.mem_baseSet_trivializationAt' b)).finrank_eq))))
          (ContinuousLinearEquiv.ofFinrankEq (finrank_euclideanSpace_fin).symm)) :=
  h b w

end HodgeAtoms
