module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward_public.localizedEquivariantChowPushforward

import HodgeAtoms.Nodes.«def».chow.localized_equivariant_chow_pushforward.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_pushforward_public.equivariantChowPushforward.api
import HodgeAtoms.Nodes.Concepts.cb7e60ecb3a37d9e66566772.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.«def».chow.mixed_quotient_map_composition

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory MonObj Pseudofunctor.StrongTrans TensorProduct

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r : ℕ}

local notation "Tgrp" => TauCeti.SplitTorus.groupScheme k (ULift (Fin r))

/-- Composition of proper pushforwards for an equivariant triangle commuting
up to a specified invertible modification, after character localization. -/
@[blueprint "localized_equivariant_chow_pushforward_composition"]
theorem localizedEquivariantChowPushforwardComposition
    (X Y Z : AffineEquivariantDMStack k r)
    (f : X.action.action ⟶ Y.action.action) (g : Y.action.action ⟶ Z.action.action)
    (h : X.action.action ⟶ Z.action.action) (_cell : f ≫ g ≅ h)
    (hf : IsProperMorphismDMStacks X.isDM Y.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Y.stack Y.action f))
    (hg : IsProperMorphismDMStacks Y.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp Y.stack Y.action Z.stack Z.action g))
    (hh : IsProperMorphismDMStacks X.isDM Z.isDM
      (coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action h))
    (x : LocalizedEquivariantChow X) :
    localizedEquivariantChowPushforward Y Z g hg
        (localizedEquivariantChowPushforward X Y f hf x) =
      localizedEquivariantChowPushforward X Z h hh x := by
  have hdegree (i : ℤ) :
      (equivariantChowPushforward Y Z g hg i).comp
          (equivariantChowPushforward X Y f hf i) =
        equivariantChowPushforward X Z h hh i := by
    classical
    by_cases hX : Nonempty (GeometricPoint X.toStackOver.X)
    · let uXY := coherentActionUnderlyingMap Tgrp X.stack X.action Y.stack Y.action f
      let uXZ := coherentActionUnderlyingMap Tgrp X.stack X.action Z.stack Z.action h
      have hY : Nonempty (GeometricPoint Y.toStackOver.X) := by
        obtain ⟨p⟩ := hX
        exact ⟨⟨p.K, p.point ≫ uXY.left⟩⟩
      have hZ : Nonempty (GeometricPoint Z.toStackOver.X) := by
        obtain ⟨p⟩ := hX
        exact ⟨⟨p.K, p.point ≫ uXZ.left⟩⟩
      let c : ℕ :=
        (max (X.toStackOver.chowDimension - i)
          (max (Y.toStackOver.chowDimension - i) (Z.toStackOver.chowDimension - i)) + 1).toNat
      have hcX : X.toStackOver.chowDimension - i < (c : ℤ) := by
        dsimp [c]
        omega
      have hcY : Y.toStackOver.chowDimension - i < (c : ℤ) := by
        dsimp [c]
        omega
      have hcZ : Z.toStackOver.chowDimension - i < (c : ℤ) := by
        dsimp [c]
        omega
      let aX : EdidinGrahamStablePair (K := k) r i X.toStackOver.chowDimension :=
        mkStandardStablePair i X.toStackOver.chowDimension c hcX
      let aY : EdidinGrahamStablePair (K := k) r i Y.toStackOver.chowDimension :=
        ⟨aX.codim, hcY, aX.pair, aX.classifying, aX.classifies⟩
      let aZ : EdidinGrahamStablePair (K := k) r i Z.toStackOver.chowDimension :=
        ⟨aX.codim, hcZ, aX.pair, aX.classifying, aX.classifies⟩
      have hXY := equivariantChowPushforward_atAnyStablePair
        X Y f hf i hX hY aX hcY
      have hYZ := equivariantChowPushforward_atAnyStablePair
        Y Z g hg i hY hZ aY hcZ
      have hXZ := equivariantChowPushforward_atAnyStablePair
        X Z h hh i hX hZ aX hcZ
      have hcompAtPair :
          (equivariantChowPushforwardAtStablePair Y Z g hg i hY hZ aY hcZ).comp
              (equivariantChowPushforwardAtStablePair X Y f hf i hX hY aX hcY) =
            equivariantChowPushforwardAtStablePair X Z h hh i hX hZ aX hcZ := by
        let mXY := stackActionMixedQuotientMapAlong Tgrp X.stack X.action
          aX.classifying Y.stack Y.action f
        let mYZ := stackActionMixedQuotientMapAlong Tgrp Y.stack Y.action
          aX.classifying Z.stack Z.action g
        let mXZ := stackActionMixedQuotientMapAlong Tgrp X.stack X.action
          aX.classifying Z.stack Z.action h
        let MX := StackOver.twoFibreProduct
          (stackActionQuotientForget Tgrp X.stack X.action) aX.classifying
        let MY := StackOver.twoFibreProduct
          (stackActionQuotientForget Tgrp Y.stack Y.action) aX.classifying
        let MZ := StackOver.twoFibreProduct
          (stackActionQuotientForget Tgrp Z.stack Z.action) aX.classifying
        have hXY := equivariantChow_mixedFunctoriality
          aX.pair aX.classifying aX.classifies X.stack Y.stack X.action Y.action
          X.isDM Y.isDM f
        have hYZ := equivariantChow_mixedFunctoriality
          aX.pair aX.classifying aX.classifies Y.stack Z.stack Y.action Z.action
          Y.isDM Z.isDM g
        have hXZ := equivariantChow_mixedFunctoriality
          aX.pair aX.classifying aX.classifies X.stack Z.stack X.action Z.action
          X.isDM Z.isDM h
        have hisoMixed : Nonempty
            (((show MX.X.toSchPseudofunctor ⟶ MY.X.toSchPseudofunctor from mXY.left) ≫
                (show MY.X.toSchPseudofunctor ⟶ MZ.X.toSchPseudofunctor from mYZ.left)) ≅
              (show MX.X.toSchPseudofunctor ⟶ MZ.X.toSchPseudofunctor from mXZ.left)) := by
          exact mixedQuotientMapComposition X Y Z f g h _cell aX.classifying
        have hchow := chowProperPushforward_comp_eq_of_iso
          hXY.1 hXY.2.1 hYZ.2.1 mXY mYZ mXZ
          (hXY.2.2.2.1 hXY.1 hXY.2.1 hf)
          (hYZ.2.2.2.1 hYZ.1 hYZ.2.1 hg)
          (hXZ.2.2.2.1 hXZ.1 hXZ.2.1 hh)
          hisoMixed (i + aX.pair.dimension - r)
        apply LinearMap.ext
        intro z
        let eX := equivariantChowEval X i hX aX
        let eY := equivariantChowEval Y i hY aY
        let eZ := equivariantChowEval Z i hZ aZ
        let pXY := chowProperPushforward k (i + aX.pair.dimension - r)
          hXY.1 hXY.2.1 mXY (hXY.2.2.2.1 hXY.1 hXY.2.1 hf)
        let pYZ := chowProperPushforward k (i + aX.pair.dimension - r)
          hYZ.1 hYZ.2.1 mYZ (hYZ.2.2.2.1 hYZ.1 hYZ.2.1 hg)
        let pXZ := chowProperPushforward k (i + aX.pair.dimension - r)
          hXZ.1 hXZ.2.1 mXZ (hXZ.2.2.2.1 hXZ.1 hXZ.2.1 hh)
        have hchow' : pXZ = pYZ.comp pXY := hchow
        apply eZ.injective
        have h1 : eZ (equivariantChowPushforwardAtStablePair Y Z g hg i hY hZ aY hcZ
              (equivariantChowPushforwardAtStablePair X Y f hf i hX hY aX hcY z)) =
              pYZ (eY (equivariantChowPushforwardAtStablePair X Y f hf i hX hY aX hcY z)) :=
          equivariantChowPushforwardAtStablePair_eval Y Z g hg i hY hZ aY hcZ
            hYZ.1 hYZ.2.1 (hYZ.2.2.2.1 hYZ.1 hYZ.2.1 hg) _
        have h2 : eY (equivariantChowPushforwardAtStablePair X Y f hf i hX hY aX hcY z) =
              pXY (eX z) :=
          equivariantChowPushforwardAtStablePair_eval X Y f hf i hX hY aX hcY
            hXY.1 hXY.2.1 (hXY.2.2.2.1 hXY.1 hXY.2.1 hf) z
        have h3 : pYZ (pXY (eX z)) = pXZ (eX z) :=
          congrArg (fun F => F (eX z)) hchow'.symm
        have h4 : eZ (equivariantChowPushforwardAtStablePair X Z h hh i hX hZ aX hcZ z) =
              pXZ (eX z) :=
          equivariantChowPushforwardAtStablePair_eval X Z h hh i hX hZ aX hcZ
            hXZ.1 hXZ.2.1 (hXZ.2.2.2.1 hXZ.1 hXZ.2.1 hh) z
        have h2' : pYZ (eY (equivariantChowPushforwardAtStablePair X Y f hf i hX hY aX hcY z)) =
              pYZ (pXY (eX z)) := congrArg pYZ h2
        have h4' : pXZ (eX z) =
              eZ (equivariantChowPushforwardAtStablePair X Z h hh i hX hZ aX hcZ z) := h4.symm
        exact h1.trans (h2'.trans (h3.trans h4'))
      rw [hXY, hYZ, hXZ, hcompAtPair]
    · simp [equivariantChowPushforward, hX]
  have htotal :
      (equivariantChowTotalMap Y Z id (equivariantChowPushforward Y Z g hg)).comp
          (equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf)) =
        equivariantChowTotalMap X Z id (equivariantChowPushforward X Z h hh) := by
    apply DirectSum.linearMap_ext
    intro i
    apply LinearMap.ext
    intro z
    change equivariantChowTotalMap Y Z id (equivariantChowPushforward Y Z g hg)
        (equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf)
          (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i z)) =
      equivariantChowTotalMap X Z id (equivariantChowPushforward X Z h hh)
        (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup X j) i z)
    rw [equivariantChowTotalMap_lof]
    rw [equivariantChowTotalMap_lof]
    rw [equivariantChowTotalMap_lof]
    apply congrArg (DirectSum.lof ℚ ℤ (fun j => EquivariantChowGroup Z j) i)
    simpa only [LinearMap.comp_apply, id_eq] using congrArg (fun F => F z) (hdegree i)
  refine LocalizedEquivariantChow.inductionOn x ?_ ?_
  · intro b z
    rw [localizedEquivariantChowPushforward_tmul X Y f hf b z,
      localizedEquivariantChowPushforward_tmul Y Z g hg b
        (equivariantChowTotalMap X Y id (equivariantChowPushforward X Y f hf) z),
      localizedEquivariantChowPushforward_tmul X Z h hh b z]
    apply congrArg (LocalizedEquivariantChow.tmul Z b)
    simpa only [LinearMap.comp_apply] using congrArg (fun F => F z) htotal
  · intro x y hx hy
    simp only [map_add, hx, hy]

end HodgeAtoms.Stack
