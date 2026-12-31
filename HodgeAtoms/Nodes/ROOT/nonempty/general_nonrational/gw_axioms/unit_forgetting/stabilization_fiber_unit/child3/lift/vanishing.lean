module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Cohomology.Flasque
public import Mathlib.CategoryTheory.Abelian.RightDerived
import StacksFrontier.AlgebraicGeometry.Curves.StableContraction.DualizingPullback
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Affine

public section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- Let `ρ` be a morphism from a prestable curve over an algebraically closed field to a proper
scheme. If the first cohomology of the structure sheaf vanishes on the preimage of every affine open,
then all higher direct images of the structure sheaf vanish. -/
theorem isZero_rightDerived_pushforward_unit_of_prestable {K : Type u} [Field K] [IsAlgClosed K]
    {X Y : Scheme.{u}} (ρ : X ⟶ Y) (p : Y ⟶ Spec (.of K)) (q : X ⟶ Spec (.of K))
    [PrestableFamily p] [PrestableFamily q] (hq : ρ ≫ p = q)
    (hU : ∀ U : Y.Opens, IsAffineOpen U → Subsingleton (Scheme.Modules.Cohomology
      (SheafOfModules.unit (ρ ⁻¹ᵁ U).toScheme.ringCatSheaf) 1)) (i : ℕ) (hi : 0 < i) :
    IsZero (((Scheme.Modules.pushforward ρ).rightDerived i).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
  have hR1 : IsZero ((ρ.higherDirectImage 1).obj (SheafOfModules.unit X.ringCatSheaf)) := by
    apply AlgebraicGeometry.Scheme.Hom.isZero_higherDirectImage_succ_of_isBasis
      (f := ρ) (M := SheafOfModules.unit X.ringCatSheaf) (q := 0) (hB := Y.isBasis_affineOpens)
    intro U hUaff
    let V : X.Opens := ρ ⁻¹ᵁ U
    let e := (AlgebraicGeometry.Scheme.Modules.cohomologyOnOpensRangeIso V.ι
        (SheafOfModules.unit X.ringCatSheaf) 1).trans
      ((TauCeti.AlgebraicGeometry.Scheme.Modules.cohomologyFunctor V.toScheme 1).mapIso
        (AlgebraicGeometry.Scheme.Modules.restrictUnitIso V.ι))
    have hOpen : Subsingleton (Scheme.Modules.cohomologyOn
        (SheafOfModules.unit X.ringCatSheaf) 1 V.ι.opensRange) := by
      constructor
      intro x y
      have hxy : e.hom x = e.hom y := (hU U hUaff).elim _ _
      simpa using congrArg e.inv hxy
    simpa only [AlgebraicGeometry.Scheme.Opens.opensRange_ι] using hOpen
  have hR1' : IsZero (((Scheme.Modules.pushforward ρ).rightDerived 1).obj
      (SheafOfModules.unit X.ringCatSheaf)) := by
    simpa only [AlgebraicGeometry.Scheme.Hom.higherDirectImage] using hR1
  have hproper : IsProper (ρ ≫ p) := by
    rw [hq]
    infer_instance
  exact Stacks.Curves.DualizingPullback.isZero_rightDerived_unit (c := ρ) (g := p)
    (HodgeAtoms.Stack.topologicalKrullDim_eq_one_and_equidimensional_of_prestableFamily q).1.le
    hR1' i hi

end HodgeAtoms
