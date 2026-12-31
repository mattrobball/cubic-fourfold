module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- For the blowup of an `n`-pointed prestable curve over an algebraically closed field along
its singular subscheme, the dimension of `H⁰(B, 𝒪_B)` over the field is the number of vertices
of the dual graph. No genus assumption. -/
@[blueprint "blowup_cohomology_zero_finrank_eq_card_vertex"]
theorem blowup_cohomology_zero_finrank_eq_card_vertex
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (C : PointedPrestableFamily (Spec (.of K)) n) :
    letI : ((C.total.singularLocus K).blowup).Over (Spec (.of K)) :=
      ⟨(C.total.singularLocus K).blowupToBase ≫ C.total ↘ Spec (.of K)⟩
    Module.finrank K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) =
      Fintype.card C.dualGraph.Vertex := by
  letI : ((C.total.singularLocus K).blowup).Over (Spec (.of K)) :=
    ⟨(C.total.singularLocus K).blowupToBase ≫ C.total ↘ Spec (.of K)⟩
  classical
  let U : C.dualGraph.Vertex → ((C.total.singularLocus K).blowup).Opens :=
    fun v => C.total.blowupComponent (C.total.dualGraphVertexEquiv C.markingPoint v)
  have hcover : ⨆ v, U v = ⊤ := by
    rw [eq_top_iff]
    intro b _
    rw [TopologicalSpace.Opens.mem_iSup]
    let w := TauCeti.irreducibleComponentOf b
    refine ⟨(C.total.dualGraphVertexEquiv C.markingPoint).symm w, ?_⟩
    change b ∈ (C.total.blowupComponent (K := K) _ :
      Set (C.total.singularLocus K).blowup)
    rw [Scheme.coe_blowupComponent, Equiv.apply_symm_apply]
    exact TauCeti.mem_irreducibleComponentOf b
  have hdisj : Pairwise (Function.onFun Disjoint U) := by
    intro v w hvw
    dsimp only [Function.onFun]
    rw [disjoint_iff]
    ext b
    refine ⟨fun ⟨hbv, hbw⟩ ↦ False.elim ?_, fun h ↦ h.elim⟩
    have hbv' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint v) :
        Set (C.total.singularLocus K).blowup) := by
      rw [← Scheme.coe_blowupComponent (K := K)]
      exact hbv
    have hbw' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint w) :
        Set (C.total.singularLocus K).blowup) := by
      rw [← Scheme.coe_blowupComponent (K := K)]
      exact hbw
    have hv : TauCeti.irreducibleComponentOf b =
        C.total.dualGraphVertexEquiv C.markingPoint v :=
      irreducibleComponentOf_eq_iff.mpr hbv'
    have hw : TauCeti.irreducibleComponentOf b =
        C.total.dualGraphVertexEquiv C.markingPoint w :=
      irreducibleComponentOf_eq_iff.mpr hbw'
    exact hvw ((C.total.dualGraphVertexEquiv C.markingPoint).injective (hv.symm.trans hw))
  have eTriv : ∀ v : C.dualGraph.Vertex,
      (Scheme.Modules.restrictFunctor (U v).ι).obj
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj ≅
        (InvertibleSheaf.trivial (U v).toScheme).obj := fun v =>
    (Scheme.Modules.restrictFunctor (U v).ι).mapIso
        (InvertibleSheaf.trivialObjIsoUnit (C.total.singularLocus K).blowup) ≪≫
      Scheme.Modules.restrictUnitIso (U v).ι ≪≫
      (InvertibleSheaf.trivialObjIsoUnit (U v).toScheme).symm
  have hcomp1 : ∀ v : C.dualGraph.Vertex,
      Module.finrank K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (U v).toScheme).obj 0) = 1 := by
    intro v
    have hk : IsIntegrallyClosedIn K (U v).toScheme.functionField :=
      TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    have hbij := (U v).toScheme.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn K hk
    exact (finrank_cohomology_zero_trivial_eq_one_iff_bijective K).mpr hbij
  have hterm : ∀ v : C.dualGraph.Vertex,
      Module.finrank K (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (U v).ι).obj
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 0) = 1 := by
    intro v
    rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv v) 0).finrank_eq]
    exact hcomp1 v
  have hfd : ∀ v : C.dualGraph.Vertex,
      FiniteDimensional K (Scheme.Modules.Cohomology
        ((Scheme.Modules.restrictFunctor (U v).ι).obj
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 0) := by
    intro v
    let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv v) 0
    have hfin : FiniteDimensional K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (U v).toScheme).obj 0) := inferInstance
    exact Module.Finite.equiv e.symm
  calc Module.finrank K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0)
      = ∑ v : C.dualGraph.Vertex, Module.finrank K (Scheme.Modules.Cohomology
          ((Scheme.Modules.restrictFunctor (U v).ι).obj
            (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 0) :=
        @Scheme.Modules.finrank_cohomology_eq_sum_clopenCover _ _ _ U K _ _ hcover hdisj _ 0 hfd
    _ = ∑ _v : C.dualGraph.Vertex, 1 := Finset.sum_congr rfl fun v _ => hterm v
    _ = Fintype.card C.dualGraph.Vertex := by simp

end HodgeAtoms
