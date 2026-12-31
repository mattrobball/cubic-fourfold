module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Category
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Curves.SingularLocus.Blowup
import TauCeti.AlgebraicGeometry.Blowup.Modification
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.insertion_auxiliary_avoid

public noncomputable section

open CategoryTheory AlgebraicGeometry Limits TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Every `r`-pointed prestable curve over an algebraically closed field `K` admits `m` extra
distinct smooth markings (with `3 ≤ r + m`) extending the original markings so that the resulting
`(r + m)`-pointed prestable curve is stable. -/
@[blueprint "exists_extra_markings_stabilizing_geometric_curve"]
theorem exists_extra_markings_stabilizing_geometric_curve
    (K : Type u) [Field K] [IsAlgClosed K] (r : ℕ)
    (P : PointedPrestableFamily (Spec (CommRingCat.of K)) r) :
    ∃ (m : ℕ) (_ : 3 ≤ r + m)
      (P' : PointedPrestableFamily (Spec (CommRingCat.of K)) (r + m)),
      Nonempty (P'.reindex (Fin.castAddEmb m) ≅ P) ∧
      PrestableMap.IsStableMap (q := 𝟙 (Spec (CommRingCat.of K)))
        ⟨P', P'.toBase, Category.comp_id _⟩ := by
  obtain ⟨m,hm,P',e,-,hs⟩ := insertion_auxiliary_avoid K r P ∅ Set.finite_empty
  exact ⟨m,hm,P',⟨e⟩,hs⟩

end HodgeAtoms.Stack
