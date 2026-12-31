module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator
import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator.api

@[expose] public section

noncomputable section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

/-- Reversing the orientation negates the positive generator of `Hᵈ(V, V ∖ {0}; ℤ)`. -/
@[blueprint "oriented_local_generator_neg"]
theorem orientedLocalGenerator_neg (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T1Space V] (d : ℕ) (ov : Orientation ℝ V (Fin d)) (L : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    orientedLocalGenerator V d (-ov) L = -orientedLocalGenerator V d ov L := by
  let P := TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)
  let φ := L.toHomeomorph.toOpenPartialHomeomorph
  have hx : (0 : V) ∈ φ.source := Set.mem_univ _
  let C (n : ℕ) := P.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n
  let e := singularCohomologyPairULiftIso ℤ ℤ P (finrank ℝ (EuclideanSpace ℝ (Fin d)))
  let f (o : LocalOrientation V 0 (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
    e.hom (o.cohomologyClass φ hx)
  have hneg (n : ℕ) (h : finrank ℝ (EuclideanSpace ℝ (Fin d)) = n)
      (o : LocalOrientation V 0 n) :
      let g := Eq.rec (motive := fun m _ => LocalOrientation V 0 m → C m) f h
      g (-o) = -g o := by
    cases h
    exact (congrArg (fun c => e.hom.hom c) (LocalOrientation.cohomologyClass_neg o φ hx)).trans
      (map_neg e.hom.hom (o.cohomologyClass φ hx))
  let g := Eq.rec (motive := fun n _ => LocalOrientation V 0 n → C n) f
    finrank_euclideanSpace_fin
  change g (orientedLocalOrientation V d (-ov) L) = -g (orientedLocalOrientation V d ov L)
  exact (congrArg g (orientedLocalOrientation_neg V d ov L)).trans
    (hneg d finrank_euclideanSpace_fin (orientedLocalOrientation V d ov L))

end HodgeAtoms
