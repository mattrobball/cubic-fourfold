module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite


@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Scheme.Modules
open TauCeti.AlgebraicGeometry.Scheme.Modules
open Module (finrank)
open scoped BigOperators

namespace HodgeAtoms

universe u

noncomputable section

/-- Proper integral schemes over an algebraically closed field have finite-dimensional
structure-sheaf cohomology, and their truncated Euler characteristic is `1 - dim H¹`. -/
private theorem proper_integral_structure_cohomology
    (K : Type u) [Field K] [IsAlgClosed K] (C : Scheme.{u})
    [C.Over (Spec (.of K))]
    (hproper : IsProper (C ↘ Spec (.of K))) (hintegral : IsIntegral C) :
    (∀ i,
      letI := cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) i
      FiniteDimensional K (Cohomology (SheafOfModules.unit C.ringCatSheaf) i)) ∧
    eulerCharBelow K C (SheafOfModules.unit C.ringCatSheaf) 2 =
      1 - (letI := cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
           finrank K (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ) := by
  letI : IsProper (C ↘ Spec (.of K)) := hproper
  letI : IsIntegral C := hintegral
  constructor
  · intro i
    exact HodgeAtoms.finiteDimensional_cohomology_of_isProper K C
      (SheafOfModules.unit C.ringCatSheaf) i
  · letI : Module K (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) :=
      cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
    have hk : IsIntegrallyClosedIn K C.functionField :=
      TauCeti.isIntegrallyClosedIn_of_isAlgClosed
    have hbij : Function.Bijective (Scheme.Modules.baseRingToGlobalSections K C) :=
      AlgebraicGeometry.Scheme.baseRingToGlobalSections_bijective_of_isIntegrallyClosedIn
        C K hk
    letI := cohomologyBaseModule K C
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1
    letI : FiniteDimensional K
        (Cohomology (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1) :=
      HodgeAtoms.finiteDimensional_cohomology_of_isProper K C
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 1
    have hchi :=
      TauCeti.AlgebraicGeometry.eulerCharBelow_trivial_eq_one_sub_genus_of_surjective
        K hbij.2
    let e := TauCeti.SheafOfModules.freePUnitIsoUnit C.ringCatSheaf
    calc
      eulerCharBelow K C (SheafOfModules.unit C.ringCatSheaf) 2 =
          eulerCharBelow K C (TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial C).obj 2 := by
        rw [TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj]
        exact (eulerCharBelow_congr K e 2).symm
      _ = 1 - (finrank K
          (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ) := by
        rw [hchi, Scheme.genus_def,
          TauCeti.AlgebraicGeometry.InvertibleSheaf.trivial_obj,
          finrank_cohomology_congr K e 1]

/-- Cohomology of the structure sheaf on a scheme with finitely many disjoint open
irreducible components that are proper and integral over an algebraically closed field. -/
@[blueprint "clopen_components_structure_cohomology"]
theorem clopen_components_structure_cohomology
    (K : Type u) [Field K] [IsAlgClosed K] (N : Scheme.{u})
    [N.Over (Spec (.of K))] [IsNoetherian N]
    (hopen : ∀ z : irreducibleComponents N,
      IsOpenImmersion (N.irreducibleComponentι z.1 z.2))
    (hproper : ∀ z : irreducibleComponents N,
      IsProper (N.irreducibleComponentι z.1 z.2 ≫ N ↘ Spec (.of K)))
    (hintegral : ∀ z : irreducibleComponents N,
      IsIntegral (N.irreducibleComponent z.1 z.2))
    (hdisjoint : ∀ z z' : irreducibleComponents N, z ≠ z' → Disjoint z.1 z'.1) :
    letI : Finite (irreducibleComponents N) := finite_irreducibleComponents_of_isNoetherian
    (∀ i,
      letI := cohomologyBaseModule K N (SheafOfModules.unit N.ringCatSheaf) i
      FiniteDimensional K (Cohomology (SheafOfModules.unit N.ringCatSheaf) i)) ∧
    eulerCharBelow K N (SheafOfModules.unit N.ringCatSheaf) 2 =
      (Nat.card (irreducibleComponents N) : ℤ) -
        (letI := Fintype.ofFinite (irreducibleComponents N)
         ∑ z : irreducibleComponents N,
           letI := hopen z
           let U := (N.irreducibleComponentι z.1 z.2).opensRange
           let C := U.toScheme
           letI : C.Over (Spec (.of K)) := ⟨U.ι ≫ N ↘ Spec (.of K)⟩
           letI := cohomologyBaseModule K C (SheafOfModules.unit C.ringCatSheaf) 1
           (finrank K (Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) : ℤ)) := by
  classical
  letI : Finite (irreducibleComponents N) := finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents N) := Fintype.ofFinite (irreducibleComponents N)
  let U : irreducibleComponents N → N.Opens := fun z =>
    (N.irreducibleComponentι z.1 z.2).opensRange
  let O_N : N.Modules := SheafOfModules.unit N.ringCatSheaf
  let Ccomp : irreducibleComponents N → Scheme := fun z => (U z).toScheme
  let Ocomp : ∀ z : irreducibleComponents N, (Ccomp z).Modules := fun z =>
    SheafOfModules.unit (Ccomp z).ringCatSheaf
  have hcarrier (z : irreducibleComponents N) : (U z : Set N) = z.1 := by
    ext x
    simp only [U, Scheme.Hom.mem_opensRange, Scheme.irreducibleComponentι_apply]
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x, hx⟩, rfl⟩
  have hcover : ⨆ z, U z = ⊤ := by
    ext x
    simp only [TopologicalSpace.Opens.coe_iSup, Set.mem_iUnion, Set.mem_univ]
    constructor
    · intro _
      trivial
    · intro _
      have hx : x ∈ ⋃₀ irreducibleComponents N := by
        rw [sUnion_irreducibleComponents (X := N)]
        simp
      rcases Set.mem_sUnion.mp hx with ⟨z, hz, hxz⟩
      refine ⟨⟨z, hz⟩, ?_⟩
      simpa only [hcarrier ⟨z, hz⟩] using hxz
  have hdisj : Pairwise (fun z z' => Disjoint (U z) (U z')) := by
    intro z z' hne
    apply (TopologicalSpace.Opens.coe_disjoint (s := U z) (t := U z')).1
    simpa only [hcarrier z, hcarrier z'] using hdisjoint z z' hne
  have hproperC (z : irreducibleComponents N) :
      IsProper ((U z).ι ≫ N ↘ Spec (.of K)) := by
    let f := N.irreducibleComponentι z.1 z.2
    letI : IsOpenImmersion f := hopen z
    have hcomp : IsProper (f.isoOpensRange.hom ≫ ((U z).ι ≫ N ↘ Spec (.of K))) := by
      change IsProper (f.isoOpensRange.hom ≫ (f.opensRange.ι ≫ N ↘ Spec (.of K)))
      rw [← Category.assoc, f.isoOpensRange_hom_ι]
      exact hproper z
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsProper)
      f.isoOpensRange.hom ((U z).ι ≫ N ↘ Spec (.of K))).mp hcomp
  have hintegralC (z : irreducibleComponents N) : IsIntegral (Ccomp z) := by
    let f := N.irreducibleComponentι z.1 z.2
    letI : IsOpenImmersion f := hopen z
    letI : IsIntegral (N.irreducibleComponent z.1 z.2) := hintegral z
    exact IsIntegral.of_isIso f.isoOpensRange.hom
  have hcomponentData (z : irreducibleComponents N) :
      (∀ i,
        letI := cohomologyBaseModule K (Ccomp z)
          (Ocomp z) i
        FiniteDimensional K (Cohomology
          (Ocomp z) i)) ∧
      eulerCharBelow K (Ccomp z)
          (Ocomp z) 2 =
        1 - (letI : Module K (Cohomology
          (Ocomp z) 1) :=
            cohomologyBaseModule K ((Ccomp z))
              (Ocomp z) 1;
          finrank K (Cohomology
            (Ocomp z) 1) : ℤ) := by
    letI : (Ccomp z).Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
    exact proper_integral_structure_cohomology K (Ccomp z)
      (hproperC z) (hintegralC z)
  have hfdComponent : ∀ i z,
      letI : (Ccomp z).Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
      letI := cohomologyBaseModule K (Ccomp z)
        ((restrictFunctor (U z).ι).obj (show N.Modules from O_N)) i
      FiniteDimensional K (Cohomology ((restrictFunctor (U z).ι).obj
        (O_N)) i) := by
    intro i z
    let C := (Ccomp z)
    letI : C.Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
    letI := cohomologyBaseModule K C (Ocomp z) i
    letI := cohomologyBaseModule K C
      ((restrictFunctor (U z).ι).obj (show N.Modules from O_N)) i
    have hfd := (hcomponentData z).1 i
    letI : FiniteDimensional K (Cohomology (Ocomp z) i) := hfd
    let e := cohomologyBaseLinearEquivOfIso K
      (Scheme.Modules.restrictUnitIso (U z).ι) i
    exact FiniteDimensional.of_injective e.toLinearMap e.injective
  have hcomponentEuler : ∀ z,
      letI : (Ccomp z).Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
      letI := cohomologyBaseModule K (Ccomp z)
        ((restrictFunctor (U z).ι).obj (show N.Modules from O_N)) 1
      letI := cohomologyBaseModule K (Ccomp z)
        (Ocomp z) 1
      eulerCharBelow K (Ccomp z)
          ((restrictFunctor (U z).ι).obj (show N.Modules from O_N)) 2 =
        1 - (finrank K (Cohomology
          (Ocomp z) 1) : ℤ) := by
    intro z
    let C := (Ccomp z)
    letI : C.Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
    letI := cohomologyBaseModule K C (Ocomp z) 1
    calc
      eulerCharBelow K C ((restrictFunctor (U z).ι).obj
          (O_N)) 2 =
        eulerCharBelow K C (Ocomp z) 2 :=
          eulerCharBelow_congr K (Scheme.Modules.restrictUnitIso (U z).ι) 2
      _ = 1 - (finrank K (Cohomology (Ocomp z) 1) : ℤ) :=
        (hcomponentData z).2
  have hfdN : ∀ i,
      letI := cohomologyBaseModule K N O_N i
      FiniteDimensional K (Cohomology O_N i) := by
    intro i
    letI := cohomologyBaseModule K N O_N i
    letI : ∀ z : irreducibleComponents N,
        (Ccomp z).Over (Spec (.of K)) := fun z => ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
    letI : ∀ z : irreducibleComponents N,
        Module K (Cohomology ((restrictFunctor (U z).ι).obj O_N) i) := fun z => by
      letI : (Ccomp z).Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
      exact cohomologyBaseModule K (Ccomp z)
        ((restrictFunctor (U z).ι).obj O_N) i
    letI : AddCommGroup
        (∀ z : irreducibleComponents N,
          Cohomology ((restrictFunctor (U z).ι).obj O_N) i) := inferInstance
    letI : Module K
        (∀ z : irreducibleComponents N,
          Cohomology ((restrictFunctor (U z).ι).obj O_N) i) := inferInstance
    have hpi : FiniteDimensional K
        (∀ z : irreducibleComponents N,
          Cohomology ((restrictFunctor (U z).ι).obj O_N) i) := by
      apply (Module.Finite.pi_iff).2
      intro z
      exact hfdComponent i z
    letI : FiniteDimensional K
        (∀ z : irreducibleComponents N,
          Cohomology ((restrictFunctor (U z).ι).obj O_N) i) := hpi
    let e := cohomologyClopenCoverLinearEquiv U K hcover hdisj O_N i
    exact @FiniteDimensional.of_injective K _ _ _ _ _ _ _
      e.toLinearMap e.injective hpi
  constructor
  · exact hfdN
  · rw [TauCeti.AlgebraicGeometry.Scheme.Modules.eulerCharBelow_eq_sum_clopenCover
      U K hcover hdisj
      (O_N) 2 (by
        intro i hi z
        exact hfdComponent i z)]
    have hsum :
        (∑ z : irreducibleComponents N,
          eulerCharBelow K (Ccomp z)
            ((restrictFunctor (U z).ι).obj (show N.Modules from O_N)) 2) =
          (Fintype.card (irreducibleComponents N) : ℤ) -
            ∑ z : irreducibleComponents N,
              letI : (Ccomp z).Over (Spec (.of K)) := ⟨(U z).ι ≫ N ↘ Spec (.of K)⟩
              letI := cohomologyBaseModule K (Ccomp z)
                (Ocomp z) 1
              (finrank K (Cohomology (Ocomp z) 1) : ℤ) := by
      calc
        _ = ∑ z : irreducibleComponents N,
            (1 - (finrank K (Cohomology (Ocomp z) 1) : ℤ)) := by
          apply Finset.sum_congr rfl
          intro z hz
          exact hcomponentEuler z
        _ = (∑ _z : irreducibleComponents N, (1 : ℤ)) -
            ∑ z : irreducibleComponents N,
              (finrank K (Cohomology (Ocomp z) 1) : ℤ) := by
          rw [Finset.sum_sub_distrib]
        _ = (Fintype.card (irreducibleComponents N) : ℤ) -
            ∑ z : irreducibleComponents N,
              (finrank K (Cohomology (Ocomp z) 1) : ℤ) := by
          rw [show (∑ _z : irreducibleComponents N, (1 : ℤ)) =
            (Fintype.card (irreducibleComponents N) : ℤ) by simp]
    rw [hsum, Fintype.card_eq_nat_card]

end

end HodgeAtoms
