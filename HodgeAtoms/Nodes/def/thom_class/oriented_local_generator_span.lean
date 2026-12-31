module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Module.Equiv.SpanSingleton
public import HodgeAtoms.Nodes.«def».thom_class.oriented_local_generator_public.orientedLocalGenerator

@[expose] public section

noncomputable section

open CategoryTheory Module TauCeti

namespace HodgeAtoms

/-- The positive generator selected by an orientation generates `Hᵈ(V, V ∖ {0}; ℤ)`. -/
@[blueprint "oriented_local_generator_span"]
theorem span_orientedLocalGenerator (V : Type) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [T1Space V] (d : ℕ) (ov : Orientation ℝ V (Fin d)) (L : V ≃L[ℝ] EuclideanSpace ℝ (Fin d)) :
    Submodule.span ℤ {orientedLocalGenerator V d ov L} = ⊤ := by
  let P := TopPair.ofSubset (X := TopCat.of V) ({0}ᶜ : Set V)
  let φ := L.toHomeomorph.toOpenPartialHomeomorph
  have hx : (0 : V) ∈ φ.source := Set.mem_univ _
  let C (n : ℕ) := P.singularCohomology (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) n
  let e := singularCohomologyPairULiftIso ℤ ℤ P (finrank ℝ (EuclideanSpace ℝ (Fin d)))
  let f (o : LocalOrientation V 0 (finrank ℝ (EuclideanSpace ℝ (Fin d)))) :=
    e.hom (o.cohomologyClass φ hx)
  have hspan (n : ℕ) (h : finrank ℝ (EuclideanSpace ℝ (Fin d)) = n)
      (o : LocalOrientation V 0 n) :
      let g := Eq.rec (motive := fun m _ => LocalOrientation V 0 m → C m) f h
      Submodule.span ℤ {g o} = ⊤ := by
    cases h
    let c : P.singularCohomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ℤ
        (ModuleCat.of ℤ (ULift.{0} ℤ)) (finrank ℝ (EuclideanSpace ℝ (Fin d))) :=
      o.cohomologyClass φ hx
    have hc : Submodule.span ℤ {c} = ⊤ := LocalOrientation.span_cohomologyClass o φ hx
    let E := e.toLinearEquiv
    change Submodule.span ℤ {E c} = ⊤
    calc
      _ = Submodule.span ℤ (E.toLinearMap '' {c}) :=
        congrArg (Submodule.span ℤ) Set.image_singleton.symm
      _ = (Submodule.span ℤ {c}).map E.toLinearMap :=
        (Submodule.map_span E.toLinearMap {c}).symm
      _ = Submodule.map E.toLinearMap ⊤ := congrArg (Submodule.map E.toLinearMap) hc
      _ = ⊤ := (Submodule.map_top E.toLinearMap).trans
        (LinearMap.range_eq_top.mpr E.surjective)
  exact hspan d finrank_euclideanSpace_fin (orientedLocalOrientation V d ov L)

end HodgeAtoms
