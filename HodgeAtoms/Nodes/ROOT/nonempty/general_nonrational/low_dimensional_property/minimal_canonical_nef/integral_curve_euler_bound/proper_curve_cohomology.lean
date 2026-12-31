module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.Data.DFinsupp.WellFounded
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Oka.AlgebraicGeometry.Modules.AffineVanishing
public import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
public import TauCeti.AlgebraicGeometry.Cohomology.Affine
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering
public import TauCeti.Topology.Sheaves.Cohomology.Instances

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology"]
theorem proper_curve_cohomology
    (k : Type u) [Field k] (X : Scheme.{u}) (f : X ⟶ Spec (.of k))
    [IsProper f] [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    (∀ i : ℕ, letI : X.Over (Spec (.of k)) := ⟨f⟩
      FiniteDimensional k (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F i)) ∧
      (∀ i : ℕ, 1 < i →
        Subsingleton (Sheaf.H ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i)) := by
  constructor
  · intro i
    let : X.Over (Spec (.of k)) := ⟨f⟩
    exact proper_coherent_cohomology_finite k X f hdim F hF i
  · intro i hi
    have hvanishes : Subsingleton
        (Sheaf.H ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i) :=
      noetherian_dim_one_cohomology_vanishes X hdim
        ((SheafOfModules.toSheaf X.ringCatSheaf).obj F) i (by omega)
    exact hvanishes

end HodgeAtoms


