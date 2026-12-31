module

public meta import HodgeAtoms.Blueprint.Attr

import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite.stacks_proper_coherence_bridge
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.MvPolynomial.Nilpotent
public import Mathlib.Algebra.Polynomial.GroupRingAction
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.Finsupp.WellFounded
import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Topology.Sheaves.Cohomology.Instances

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite"]
theorem proper_coherent_cohomology_finite
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsProper f] [NoetherianSpace X] (_hdim : topologicalKrullDim X ≤ 1)
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) (i : ℕ) :
    letI : X.Over (Spec (.of k)) := ⟨f⟩
    FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i) := by
  let : X.Over (Spec (.of k)) := ⟨f⟩
  have _ : IsLocallyNoetherian (Spec (.of k)) := inferInstance
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have _ : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  have _ : F.IsFiniteType := hF.isFiniteType
  let act : k → (F ⟶ F) := fun r =>
    F.globalSectionsSmul (Scheme.Modules.baseRingToGlobalSections k X r)
  have hact : ∀ (r : k) (U : X.Opens) (x : F.val.obj (Opposite.op U)),
      (act r).val.app (Opposite.op U) x =
        (X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op
          (((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) r)) • x := by
    intro r U x
    exact (ConcreteCategory.congr_hom (Scheme.Modules.globalSectionsSmul_app F
      (Scheme.Modules.baseRingToGlobalSections k X r) U) x).trans
      (by simp [Scheme.Modules.baseRingToGlobalSections_apply]; rfl)
  obtain ⟨M, _, _, hfin, e, he⟩ :=
    HodgeAtoms.StacksBridge.stacks_proper_cohomology_finite_over_spec k f F i act hact
  let eLin : M ≃ₗ[k] TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i :=
    { e with
      map_smul' := fun r m => by
        change e (r • m) = r • e m
        rw [Scheme.Modules.base_smul_cohomology, Scheme.Modules.cohomology_smul]
        exact he r m }
  exact Module.Finite.equiv eLin

end HodgeAtoms
