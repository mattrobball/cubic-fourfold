module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}
local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Two witnesses of the rank-`s` locus of the same finite locally free module have the same
geometric points: one is nonempty exactly when the other is. -/
theorem nonempty_equivariantRankLocus_iff {F : AffineEquivariantDMStack k r}
    {N : StackFiniteLocallyFreeModule (stackActionQuotient Tgrp F.stack F.action).X} {s : ℕ}
    (L L₀ : EquivariantRankLocus F N s) :
    Nonempty (GeometricPoint L.locus.toStackOver.X) ↔
      Nonempty (GeometricPoint L₀.locus.toStackOver.X) := by
  have key : ∀ (L L₀ : EquivariantRankLocus F N s),
      Nonempty (GeometricPoint L.locus.toStackOver.X) →
      Nonempty (GeometricPoint L₀.locus.toStackOver.X) := by
    rintro L L₀ ⟨p⟩
    let ιL := coherentActionUnderlyingMap Tgrp L.locus.stack L.locus.action F.stack F.action L.inclusion
    let KSpec := Spec (CommRingCat.of p.K)
    let y := schemePointObject (p.point.vcomp ιL.left)
    have hrank := (L.mem_iff y).mp ⟨(p.point.app ⟨op KSpec⟩).toFunctor.obj ⟨⟨𝟙 KSpec⟩⟩, ⟨Iso.refl _⟩⟩
    obtain ⟨z₀, _⟩ := (L₀.mem_iff y).mpr hrank
    exact ⟨⟨p.K, (Pseudofunctor.yonedaEquiv L₀.locus.toStackOver.X.toSchPseudofunctor
      KSpec).inverse.obj z₀⟩⟩
  exact ⟨key L L₀, key L₀ L⟩

end HodgeAtoms.Stack
