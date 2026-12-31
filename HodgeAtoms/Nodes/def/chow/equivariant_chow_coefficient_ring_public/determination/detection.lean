module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_trivial_point
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.EquivariantChowGroup.api
import Mathlib.LinearAlgebra.DFinsupp

public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.fundamental_class
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.mixed_generation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.flat_generation
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.flat_fundamental
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_coefficient_ring_public.determination.open_torsor_product

public section

open CategoryTheory
open scoped Bicategory DirectSum Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))
local notation "P" => (equivariantChowPoint (k := k) r)

/-- Detection on the point reduces to lifting one integral cycle at a time
from a mixed space to an equivariant proper image on the torsor product. -/
theorem equivariantOperationalClass_eq_zero_of_integral_lifts
    (hlift : ∀ (Z : AffineEquivariantDMStack k r) (hZ : Nonempty (GeometricPoint Z.toStackOver.X))
      (i : ℤ) (b : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension),
      0 < b.codim →
    ∀ (U : AffineEquivariantDMStack k r) (p : U.action.action ⟶ Z.action.action)
      (hf : IsFlatMorphismDMStacks
        (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action p).left)
      (hd : IsPureRelativeDimensionDMStacks
        (coherentActionUnderlyingMap Tgrp U.stack U.action Z.stack Z.action p).left b.pair.dimension)
      (e : StackOver.Hom (b.mixed (stackActionQuotientForget Tgrp Z.stack Z.action))
        (stackActionQuotient Tgrp U.stack U.action)),
      Nonempty (GeometricPoint U.toStackOver.X) → e.left.IsFiberwiseEquiv →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (equivariantQuotientMap U Z p))
        (b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left) →
      Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
        (e.left.vcomp (stackActionQuotientForget Tgrp U.stack U.action).left)
        ((b.toQuotient (stackActionQuotientForget Tgrp Z.stack Z.action)).left.vcomp
          (stackActionQuotientForget Tgrp Z.stack Z.action).left)) →
      ∀ W : IntegralSubstack.IntegralClosedSubstack
          (b.mixed (stackActionQuotientForget _ Z.stack Z.action)),
      W.dimension = WithBot.some ((i + b.pair.dimension - r : ℤ).toNat : ℕ∞) ∧
        0 ≤ i + (b.pair.dimension : ℤ) - r →
      ∃ (V : AffineEquivariantDMStack k r) (hV : Nonempty (GeometricPoint V.toStackOver.X))
        (j : V.action.action ⟶ U.action.action)
        (hj : IsProperMorphismDMStacks V.isDM U.isDM
          (coherentActionUnderlyingMap Tgrp V.stack V.action U.stack U.action j))
        (q : V.action.action ⟶ (P).action.action) (n : ℕ),
        IsFlatMorphismDMStacks
          (coherentActionUnderlyingMap Tgrp V.stack V.action (P).stack (P).action q).left ∧
        IsPureRelativeDimensionDMStacks
          (coherentActionUnderlyingMap Tgrp V.stack V.action (P).stack (P).action q).left n ∧
        0 + (n : ℤ) = i + b.pair.dimension ∧
        equivariantChowFlatPullback U Z p hf b.pair.dimension hd i
          ((equivariantChowEval Z i hZ b).symm
        (closedSubstackFundamentalChowClass _ ((Z.comparisons i).mixedDM b) W.W
          (i + b.pair.dimension - r))) =
          equivariantChowPushforward V U j hj (i + b.pair.dimension)
            (equivariantChowFundamentalClass V (i + b.pair.dimension) hV))
    (p : ℤ) (c : EquivariantOperationalChowClass P p)
    (hc : equivariantChowOperatorAt c.val P (𝟙 _)
      (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup P j) 0
        (equivariantChowFundamentalClass P 0 (equivariantChowPoint_nonempty k r))) = 0) :
    c = 0 := by
  refine equivariantOperationalClass_eq_zero_of_flat_generation _ p ?_ c hc
  intro Z hZ i x
  let D := Z.toStackOver.chowDimension
  let m := (max (D - i) (D - (i - p))).toNat + 1
  let b := mkStandardStablePair (k := k) (r := r) i D m (by unfold m; omega)
  have hb : 0 < b.codim := show 0 < m from Nat.succ_pos _
  have hb' : D - (i - p) < (b.codim : ℤ) := by
    change D - (i - p) < (m : ℤ)
    unfold m
    omega
  obtain ⟨U, f, hf, hd, e, hU, he, hq, hT, hinj⟩ :=
    exists_equivariantOpenTorsorProduct Z hZ b hb
  refine ⟨U, f, hf, b.pair.dimension, hd, hinj _ hb', ?_⟩
  let F := (equivariantChowTotalFlat U Z f hf b.pair.dimension hd).comp
    (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i)
  have reduce (N : Submodule ℚ (equivariantChowTotalModule U))
      (h : ∀ W : IntegralSubstack.IntegralClosedSubstack
          (b.mixed (stackActionQuotientForget _ Z.stack Z.action)),
        W.dimension = WithBot.some ((i + b.pair.dimension - r : ℤ).toNat : ℕ∞) ∧
          0 ≤ i + (b.pair.dimension : ℤ) - r →
        F ((equivariantChowEval Z i hZ b).symm
          (closedSubstackFundamentalChowClass _ ((Z.comparisons i).mixedDM b) W.W
            (i + b.pair.dimension - r))) ∈ N) : F x ∈ N :=
    equivariantChow_mem_of_mixed_fundamental Z hZ i b (N.comap F) h x
  refine reduce _ ?_
  intro W hW
  obtain ⟨V, hV, j, hj, q, n, hflat, hdim, hn, hpush⟩ :=
    hlift Z hZ i b hb U f hf hd e hU he hq hT W hW
  refine Submodule.subset_span (R := ℚ) (M := equivariantChowTotalModule U) ?_
  refine ⟨V, j, hj, q, hflat, n, hdim, ?_⟩
  let w := (equivariantChowEval Z i hZ b).symm
    (closedSubstackFundamentalChowClass _ ((Z.comparisons i).mixedDM b) W.W
      (i + b.pair.dimension - r))
  refine (equivariantChowTotalFlat_lof U Z f hf b.pair.dimension hd i w).trans ?_
  refine (congrArg (DirectSum.lof ℚ ℤ (fun t => EquivariantChowGroup U t)
    (i + b.pair.dimension)) hpush).trans ?_
  rw [equivariantChowTotalFlat_lof V P q hflat n hdim 0,
    equivariantChowFlatPullback_fundamentalClass V P q hflat n hdim 0 _ hV,
    equivariantChowTotalMap_lof]
  exact congrArg (fun d : ℤ =>
    DirectSum.lof ℚ ℤ (fun t => EquivariantChowGroup U t) d
      (equivariantChowPushforward V U j hj d (equivariantChowFundamentalClass V d hV))) hn.symm

end HodgeAtoms.Stack
