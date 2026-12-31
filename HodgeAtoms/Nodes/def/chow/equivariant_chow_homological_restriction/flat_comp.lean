module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.Concepts.dm_flat_pullback_iso_invariance
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.comparison
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.independence
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_chern_class.transport
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_flat_pullback_public.equivariantChowFlatPullback.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.equivariantChow_mixedFunctoriality
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.chow_degree_transport
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp
import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback_comp.flat_and_pure_rel_dim_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.dm_iso_transfer_steps

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory DirectSum MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Rational flat pullback along a triangle of flat morphisms commuting up to a 2-isomorphism:
pulling back in two steps is pulling back along the third side, after reindexing. -/
theorem rationalChowFlatPullback_triangle {X Y Z : StackOver (Spec (CommRingCat.of k))}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (hZ : IsSeparatedDMFiniteType Z)
    (f : StackOver.Hom X Y) (g : StackOver.Hom Y Z) (h : StackOver.Hom X Z)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := X.X.toSchPseudofunctor) (G := Z.X.toSchPseudofunctor)) (f.left ≫ g.left) h.left)
    (hf : IsFlatMorphismDMStacks f.left) {d n m : ℕ}
    (df : IsPureRelativeDimensionDMStacks f.left d)
    (hg : IsFlatMorphismDMStacks g.left) (dg : IsPureRelativeDimensionDMStacks g.left n)
    (hh : IsFlatMorphismDMStacks h.left) (dh : IsPureRelativeDimensionDMStacks h.left m)
    (hm : m = n + d) (i : ℤ) (z : rationalChowGroup Z.X i) :
    rationalChowFlatPullback hX hY f hf d df (i + (n : ℤ))
        (rationalChowFlatPullback hY hZ g hg n dg i z) =
      rationalChowReindex (X := X.X) (show i + (m : ℤ) = i + (n : ℤ) + (d : ℤ) by omega)
        (rationalChowFlatPullback hX hZ h hh m dh i z) := by
  subst hm
  obtain ⟨hfg, dfg, H⟩ := rationalChowFlatPullback_comp hX hY hZ f g hf hg d n df dg i
  rw [← H z]
  exact congrArg (rationalChowReindex (X := X.X) _)
    (LinearMap.congr_fun (dmFlatPullbackIsoInvariance hX hZ _ h cell hfg hh (n + d) dfg dh i) z)

/-- The third side of a triangle of equivariant maps, commuting up to a 2-isomorphism, is flat
of the summed relative dimension when the two others are flat. -/
theorem equivariant_flat_pure_of_comp (V W Y : AffineEquivariantDMStack k r)
    (f : V.action.action ⟶ W.action.action) (g : W.action.action ⟶ Y.action.action)
    (h : V.action.action ⟶ Y.action.action) (cell : f ≫ g ≅ h) {d n : ℕ}
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action f).left)
    (df : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action f).left d)
    (hg : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action g).left)
    (dg : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action g).left n) :
    IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp V.stack V.action Y.stack Y.action h).left ∧
      IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp V.stack V.action Y.stack Y.action h).left (n + d) := by
  obtain ⟨c⟩ := coherentActionUnderlyingMap_comp_iso Tgrp V.stack W.stack Y.stack
    V.action W.action Y.action f g h cell
  obtain ⟨h₁, h₂⟩ := flat_and_pure_rel_dim_comp V.isDM W.isDM Y.isDM _ _ hf hg d n df dg
  exact ⟨dmStacks_iso_transfer_flat c h₁, dmStacks_iso_transfer_pure c h₂⟩

/-- Equivariant flat pullback is functorial: for a triangle of flat equivariant maps commuting
up to a 2-isomorphism, pulling a class back in two steps gives, in total Chow homology, its
pullback along the third side. -/
theorem equivariantChowTotalFlat_triangle (V W Y : AffineEquivariantDMStack k r)
    (f : V.action.action ⟶ W.action.action) (g : W.action.action ⟶ Y.action.action)
    (h : V.action.action ⟶ Y.action.action) (cell : f ≫ g ≅ h) {d n m : ℕ}
    (hf : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action f).left)
    (df : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action f).left d)
    (hg : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action g).left)
    (dg : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action g).left n)
    (hh : IsFlatMorphismDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action Y.stack Y.action h).left)
    (dh : IsPureRelativeDimensionDMStacks
      (coherentActionUnderlyingMap Tgrp V.stack V.action Y.stack Y.action h).left m)
    (hm : m = n + d) (i : ℤ) (x : EquivariantChowGroup Y i) :
    equivariantChowTotalFlat (k := k) (r := r) V W f hf d df
        (DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup W v) (i + (n : ℤ))
          (equivariantChowFlatPullback W Y g hg n dg i x)) =
      DirectSum.lof ℚ ℤ (fun v => EquivariantChowGroup V v) (i + (m : ℤ))
        (equivariantChowFlatPullback V Y h hh m dh i x) := by
  rw [equivariantChowTotalFlat_lof]
  by_cases hV : Nonempty (GeometricPoint V.toStackOver.X)
  swap
  · have h₁ := equivariantChowGroup_subsingleton V (i + (n : ℤ) + (d : ℤ)) hV
    have h₂ := equivariantChowGroup_subsingleton V (i + (m : ℤ)) hV
    rw [Subsingleton.elim (equivariantChowFlatPullback V W f hf d df (i + (n : ℤ)) _) 0,
      Subsingleton.elim (equivariantChowFlatPullback V Y h hh m dh i x) 0, map_zero, map_zero]
  have hW := nonempty_geometricPoint_of_hom
    (coherentActionUnderlyingMap Tgrp V.stack V.action W.stack W.action f).left hV
  have hY := nonempty_geometricPoint_of_hom
    (coherentActionUnderlyingMap Tgrp W.stack W.action Y.stack Y.action g).left hW
  obtain ⟨a, ha⟩ := exists_stablePair_codim_gt (k := k) (r := r) i Y.toStackOver.chowDimension
    (max (W.toStackOver.chowDimension - (i + n)) (V.toStackOver.chowDimension - (i + m)))
  have haW : W.toStackOver.chowDimension - (i + (n : ℤ)) < a.codim := by omega
  have haV : V.toStackOver.chowDimension - (i + (m : ℤ)) < a.codim := by omega
  have haV' : V.toStackOver.chowDimension - (i + (n : ℤ) + (d : ℤ)) < a.codim := by omega
  let b : EdidinGrahamStablePair (K := k) r (i + n) W.toStackOver.chowDimension :=
    ⟨a.codim, haW, a.pair, a.classifying, a.classifies⟩
  let c : EdidinGrahamStablePair (K := k) r (i + m) V.toStackOver.chowDimension :=
    ⟨a.codim, haV, a.pair, a.classifying, a.classifies⟩
  obtain ⟨hMV, hMW, _, _, hflat₁, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies V.stack W.stack V.action W.action V.isDM W.isDM f
  obtain ⟨_, hMY, _, _, hflat₂, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies W.stack Y.stack W.action Y.action W.isDM Y.isDM g
  obtain ⟨_, _, _, _, hflat₃, _⟩ := equivariantChow_mixedFunctoriality a.pair a.classifying
    a.classifies V.stack Y.stack V.action Y.action V.isDM Y.isDM h
  obtain ⟨uf, vf⟩ := hflat₁ d hf df
  obtain ⟨ug, vg⟩ := hflat₂ n hg dg
  obtain ⟨uh, vh⟩ := hflat₃ m hh dh
  obtain ⟨σ⟩ := mixedQuotientMapComposition V W Y f g h cell a.classifying
  have H := rationalChowFlatPullback_triangle hMV hMW hMY _ _ _ σ uf vf ug vg uh vh hm
    (i + (a.pair.dimension : ℤ) - (r : ℤ)) (equivariantChowEval Y i hY a x)
  refine (lof_eq_lof_of_eval V hV (by omega : i + (m : ℤ) = i + (n : ℤ) + (d : ℤ)) c haV'
    _ _ ?_).symm
  rw [equivariantChowFlatPullback_atAnyStablePair V W f hf d df (i + n) hW hV b haV',
    equivariantChowFlatPullbackAtStablePair_eval V W f hf d df (i + n) hW hV b haV' hMV hMW uf vf,
    equivariantChowFlatPullback_atAnyStablePair W Y g hg n dg i hY hW a haW,
    equivariantChowFlatPullbackAtStablePair_eval W Y g hg n dg i hY hW a haW hMW hMY ug vg,
    equivariantChowFlatPullback_atAnyStablePair V Y h hh m dh i hY hV a haV,
    equivariantChowFlatPullbackAtStablePair_eval V Y h hh m dh i hY hV a haV hMV hMY uh vh]
  erw [rationalChowFlatPullback_reindex]
  erw [H]
  erw [rationalChowReindex_trans_apply]
  erw [rationalChowReindex_trans_apply]
  erw [rationalChowReindex_trans_apply]
  exact rationalChowReindex_eq_proof _ _ _

end HodgeAtoms.Stack
