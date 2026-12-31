module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Contracted.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import Mathlib.AlgebraicGeometry.Normalization
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.iff_log_canonical
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.genus_zero_component_h1
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.RingTheory.Nagata

/-!
# Stability in genus zero

For a prestable map whose source curve has genus zero, stability is the classical condition:
every contracted component of every geometric fibre carries at least three special points
(node branches and markings) on its normalization.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- **Stability in genus zero.** If the source curve `C ⟶ S` of the prestable map `F` has genus
zero, then `F` is stable exactly when, for every algebraically closed field `K` and every
geometric point `s : Spec K ⟶ S`, every irreducible component `E` of the fibre `C_s` contracted
by `F_s` has at least three special points on its normalization `ν : Ẽ ⟶ C_s`: points `x` of
`Ẽ` with `ν x` outside the smooth locus of `C_s ⟶ Spec K` or equal to a marked point. -/
@[blueprint "def.stack_layer.is_stable_map.genus_zero_iff"]
theorem isStableMap_iff_of_genusZero {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    (F : PrestableMap q n) (hF : Stack.GenusZero F.curve.toBase) :
    PrestableMap.IsStableMap F ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
        (E : Set (F.pullback s).curve.total) (hE : (F.pullback s).IsContractedComponent E),
        let C := (F.pullback s).curve
        let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
        let ν := f.fromNormalization
        3 ≤ {x : f.normalization | ν x ∉ C.toBase.smoothLocus ∨
            ∃ i : Fin n, ν x ∈ Set.range (C.marking i)}.ncard := by
  rw [isStableMap_iff]
  refine forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun s => forall_congr' fun E => forall_congr' fun hE => ?_
  have key : ∀ g N : ℕ, g = 0 → (0 < 2 * (g : ℤ) - 2 + (N : ℤ) ↔ 3 ≤ N) := by
    rintro g N rfl
    omega
  have hX : Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (F.pullback s).curve.total.ringCatSheaf) 1) := hF K s
  have hsub := subsingleton_cohomology_one_normalization_of_irreducibleComponent K
    (F.pullback s).curve.toBase hX hE.mem_irreducibleComponents
  have aux : ∀ (X : Scheme.{u}) [X.Over (Spec (.of K))]
      [FiniteDimensional K (Scheme.Modules.Cohomology (InvertibleSheaf.trivial X).obj 1)],
      Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1) →
        X.genus K = 0 := by
    intro X _ _ h
    rw [Scheme.genus_def, InvertibleSheaf.trivial_obj,
      Scheme.Modules.finrank_cohomology_congr K (TauCeti.SheafOfModules.freePUnitIsoUnit _) 1]
    let := Scheme.Modules.cohomologyBaseModule K X (SheafOfModules.unit X.ringCatSheaf) 1
    exact Module.finrank_zero_of_subsingleton
  dsimp only
  refine key _ _ ?_
  exact @aux _ ⟨((F.pullback s).curve.total.fromSpecResidueField
    hE.mem_irreducibleComponents.1.genericPoint).fromNormalization ≫
      (F.pullback s).curve.toBase⟩
    (finiteDimensional_cohomology_one_normalization_fromSpecResidueField K _ _) hsub

end HodgeAtoms
