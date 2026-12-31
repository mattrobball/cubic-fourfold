module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
import TauCeti.AlgebraicGeometry.IdealSheaf.Sequence
import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
import TauCeti.AlgebraicGeometry.Cohomology.ClosedImmersion.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes

@[expose] public section

open CategoryTheory AlgebraicGeometry
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- On a Noetherian prestable curve over a field, vanishing of `H¹` of the structure sheaf
passes to the scheme-theoretic irreducible components. -/
@[blueprint "stable_map_component_h1_zero"]
theorem subsingleton_cohomology_one_irreducibleComponent_of_subsingleton
    (K : Type u) [Field K] {X : Scheme.{u}} (p : X ⟶ Spec (.of K))
    [PrestableFamily p] [IsNoetherian X]
    (hX : Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit X.ringCatSheaf) 1))
    {E : Set X} (hE : E ∈ irreducibleComponents X) :
    let C := X.irreducibleComponent E hE
    letI : C.Over (Spec (.of K)) := ⟨X.irreducibleComponentι E hE ≫ p⟩
    Subsingleton (Scheme.Modules.Cohomology (SheafOfModules.unit C.ringCatSheaf) 1) := by
  change Subsingleton (Scheme.Modules.Cohomology
    (SheafOfModules.unit (X.irreducibleComponent E hE).ringCatSheaf) 1)
  let I := X.irreducibleComponentIdeal E hE
  let S : ShortComplex X.Modules :=
    ShortComplex.mk I.sheafι I.toPushforwardSubscheme I.sheafι_toPushforwardSubscheme
  have hS : S.ShortExact := by
    simpa [S] using I.shortExact_toPushforwardSubscheme
  have hdim : topologicalKrullDim X ≤ 1 := by
    have hspec : topologicalKrullDim (Spec (.of K)) = 0 := by
      change topologicalKrullDim (PrimeSpectrum K) = 0
      rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, ringKrullDim_eq_zero_of_field]
    have h := topologicalKrullDim_le_add_of_relativeDimensionLE (d := 1) p
    simpa [hspec] using h
  have hI : Subsingleton (Scheme.Modules.Cohomology I.sheaf 2) := by
    simpa only [Scheme.Modules.Cohomology] using
      HodgeAtoms.noetherian_dim_one_cohomology_vanishes X hdim
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj I.sheaf) 2 (by norm_num)
  have hmap : Function.Surjective (Scheme.Modules.cohomologyMap S.g 1) :=
    Scheme.Modules.cohomologyMap_surjective hS 1 2 rfl hI
  have hpush : Subsingleton (Scheme.Modules.Cohomology
      ((Scheme.Modules.pushforward I.subschemeι).obj
        (SheafOfModules.unit I.subscheme.ringCatSheaf)) 1) := by
    have hy0 : ∀ y : Scheme.Modules.Cohomology
        ((Scheme.Modules.pushforward I.subschemeι).obj
          (SheafOfModules.unit I.subscheme.ringCatSheaf)) 1, y = 0 := by
      intro y
      obtain ⟨x, hx⟩ := hmap y
      calc
        y = Scheme.Modules.cohomologyMap S.g 1 x := hx.symm
        _ = Scheme.Modules.cohomologyMap S.g 1 0 := by rw [hX.elim x 0]
        _ = 0 := map_zero _
    exact ⟨fun y z => (hy0 y).trans (hy0 z).symm⟩
  let e := (TauCeti.AlgebraicGeometry.cohomologyPushforwardIso I.subschemeι
    (SheafOfModules.unit I.subscheme.ringCatSheaf) 1).addCommGroupIsoToAddEquiv
  exact ⟨fun a b => e.toEquiv.symm.injective
    (hpush.elim (e.toEquiv.symm a) (e.toEquiv.symm b))⟩

end HodgeAtoms
