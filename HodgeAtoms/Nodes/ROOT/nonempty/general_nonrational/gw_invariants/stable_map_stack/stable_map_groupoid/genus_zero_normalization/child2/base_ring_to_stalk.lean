module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms

universe u

/-- For a scheme `X` over `Spec k`, the composite of the localization map of `k` at the image of
`x`, the identification of that localization with the stalk of `Spec k`, and the stalk map of the
structure morphism is the canonical map from `k` to the stalk of `X` at `x`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.stable_map_groupoid.genus_zero_normalization.child2.base_ring_to_stalk"]
theorem stalkMap_comp_stalkIso_inv_comp_algebraMap
    (k : Type u) [CommRing k] (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))] (x : X) :
    letI : ((X ↘ Spec (CommRingCat.of k)) x).asIdeal.IsPrime :=
      ((X ↘ Spec (CommRingCat.of k)) x).isPrime
    ((X ↘ Spec (CommRingCat.of k)).stalkMap x).hom.comp
        ((Spec.stalkIso (CommRingCat.of k) ((X ↘ Spec (CommRingCat.of k)) x)).inv.hom.comp
          (algebraMap k (Localization.AtPrime ((X ↘ Spec (CommRingCat.of k)) x).asIdeal))) =
      Scheme.baseRingToStalk k X x := by
  ext c
  have hcomp :
      CommRingCat.ofHom (algebraMap k (@Localization.AtPrime k _
          ((X ↘ Spec (CommRingCat.of k)) x).asIdeal ((X ↘ Spec (CommRingCat.of k)) x).isPrime)) ≫
        (Spec.stalkIso (CommRingCat.of k) ((X ↘ Spec (CommRingCat.of k)) x)).inv ≫
          (X ↘ Spec (CommRingCat.of k)).stalkMap x =
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ (X ↘ Spec (CommRingCat.of k)).app ⊤ ≫
        X.presheaf.germ ⊤ x trivial :=
    (Spec.algebraMap_stalkIso_inv_assoc (R := CommRingCat.of k)
        ((X ↘ Spec (CommRingCat.of k)) x) ((X ↘ Spec (CommRingCat.of k)).stalkMap x)).trans
      (congrArg ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ ·)
        (Scheme.Hom.germ_stalkMap (X ↘ Spec (CommRingCat.of k)) ⊤ x trivial))
  have hp := congrArg (fun f => f.hom c) hcomp
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    Scheme.baseRingToStalk_apply, Scheme.Modules.baseRingToGlobalSections_apply] at hp ⊢
  exact hp

end HodgeAtoms
