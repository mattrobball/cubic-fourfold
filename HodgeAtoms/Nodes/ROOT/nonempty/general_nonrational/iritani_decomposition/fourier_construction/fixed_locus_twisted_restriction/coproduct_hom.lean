module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- A morphism between two objects of a stack on a disjoint union
is uniquely specified by its restrictions to the summands. -/
theorem bigJFixed_coproduct_hom (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x y : X.toSchPseudofunctor.obj ⟨op (∐ U)⟩) :
    Function.Bijective (fun f : x ⟶ y => fun i =>
      (X.toSchPseudofunctor.map (Limits.Sigma.ι U i).op.toLoc).toFunctor.map f) := by
  have sigmaInclusions_isCover :
      Presieve.ofArrows U (fun i => Limits.Sigma.ι U i) ∈ Scheme.fppfPrecoverage (∐ U) := by
    have hmem : Presieve.ofArrows U (fun i => Limits.Sigma.ι U i) ∈
        Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) (∐ U) := by
      rw [Scheme.ofArrows_mem_precoverage_iff]
      refine ⟨?_, fun i => ⟨inferInstance, inferInstance⟩⟩
      intro x
      have hx : x ∈ (⊤ : Scheme.Opens (∐ U)) := trivial
      rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover U)] at hx
      obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
      exact ⟨i, hi⟩
    exact hmem
  let F := X.toSchPseudofunctor.toDescentData (fun i => Limits.Sigma.ι U i)
  have : F.IsEquivalence := Pseudofunctor.isEquivalence_toDescentData X.toSchPseudofunctor
    (fun i => Limits.Sigma.ι U i)
    (Precoverage.generate_mem_toGrothendieck sigmaInclusions_isCover)
  constructor
  · intro f g h
    apply F.map_injective
    exact Pseudofunctor.DescentData.Hom.ext (funext (fun i => congrFun h i))
  · intro a
    let t : F.obj x ⟶ F.obj y := {
      hom := a
      comm := by
        intro Y q i j f g hf hg
        by_cases h : i = j
        · subst j
          have hoi : IsOpenImmersion (Limits.Sigma.ι U i) := by
            rw [← sigmaOpenCover_f U i]
            exact (sigmaOpenCover U).map_prop i
          have e := (cancel_mono (Limits.Sigma.ι U i)).mp (hf.trans hg.symm)
          subst g
          rw [(F.obj y).hom_self, (F.obj x).hom_self, Category.id_comp, Category.comp_id] <;> exact hf
        · have hY : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf.trans hg.symm⟩ h
          exact @Subsingleton.elim _ ((empty_fiber_iso_and_subsingleton X hY _ _).2) _ _
    }
    exact ⟨F.preimage t, funext fun i => congrArg
      (fun m : Pseudofunctor.DescentData.Hom (F.obj x) (F.obj y) => m.hom i) (F.map_preimage t)⟩

end HodgeAtoms.Stack
