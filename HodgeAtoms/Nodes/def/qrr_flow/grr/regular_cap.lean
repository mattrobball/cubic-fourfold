module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.VirtualNormalCommutingEveryClass
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.ExteriorProductCommuting
import HodgeAtoms.Nodes.def.scheme_grr.family_flat_gysin

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
variable (C : ChowSituation.{0}) {X Y Z : Scheme.{0}} (s : X ⟶ C.S) [LocallyOfFiniteType s]
    (i : Z ⟶ X) [LocallyOfFiniteType i] (k : Y ⟶ X) [LocallyOfFiniteType k]

/-- Collapse the identity test in an iterated cap. -/
theorem cap_push_collapse {p : ℤ}
    (c : BivariantClass C (gysinSystemOfInvertible C) (i ≫ s) s i rfl p)
    (b : ℤ) (x : chowGroup C (pullback.fst k (𝟙 X) ≫ k ≫ s) b) :
    c.cap k b (chowPushforwardOfIso C _ (k ≫ s) (pullback.fst k (𝟙 X)) rfl b x) =
    chowPushforwardOfIso C _ (pullback.fst i k ≫ i ≫ s)
      (testBaseChangeIso i k (pullback.fst k (𝟙 X)) (pullback.fst k (𝟙 X) ≫ k) rfl).hom
      (by rw [← Category.assoc, testBaseChangeIso_hom_fst]) (b-p)
      (c.cap (pullback.fst k (𝟙 X) ≫ k) b
        (chowGroupCongr C (Category.assoc _ _ _).symm b x)) := by
  have h := BivariantClass.cap_chowPushforwardOfIso_map C c k (pullback.fst k (𝟙 X))
    (pullback.fst k (𝟙 X) ≫ k) rfl b (chowGroupCongr C (Category.assoc _ _ _).symm b x)
  rw [← chowPushforwardOfIso_chowGroupCongr C _ rfl _ rfl] at h
  rw [GysinAtInfinity.chowPushforwardOfIso_eq_chowPush]
  exact h

/-- A regular Gysin cap commutes with evaluating a bivariant class on the fundamental class,
after identifying the two orders of the fibre product. -/
@[blueprint "HodgeAtoms.Stack.regularCap_commute_fundamental"]
theorem regularCap_commute_fundamental [IsClosedImmersion i] {r : ℕ}
    (hi : IsRegularClosedImmersionOfCodim i r) {p : ℤ}
    (c : BivariantClass C (gysinSystemOfInvertible C) (k ≫ s) s k rfl p)
    (n : ℤ) (hn : schemeDeltaDimension C s ≤ (n : EInt)) :
    (regularNormalGysinClass C (i ≫ s) s i rfl hi).cap k (n-p)
      (chowPushforwardOfIso C _ (k ≫ s) (pullback.fst k (𝟙 X)) rfl (n-p)
        (c.cap (𝟙 X) n (fundamentalChowClass C _ n))) =
    chowGroupDegreeEquiv C _ (by ring : n - r - p = n - p - r)
      (chowPushforwardOfIso C _ (pullback.fst i k ≫ i ≫ s) (pullbackSymmetry k i).hom
        (by rw [← Category.assoc, pullbackSymmetry_hom_comp_fst, ← Category.assoc,
          ← pullback.condition, Category.assoc]) (n-r-p)
        (c.cap i (n-r) (fundamentalChowClass C _ (n-r)))) := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ s)
  have := hi.isFiniteLocallyFreeOfRank_conormalModule
  let a := regularNormalGysinClass C (i ≫ s) s i rfl hi
  have hc : BivariantCommute C (gysinSystemOfInvertible C) s i k r p a c :=
    virtualNormalBundleClass_bivariantCommute C s i r
      (VirtualNormalBundle.ofIsRegularImmersion i hi.isRegularImmersion) k p c
  have h := hc (𝟙 X) n (fundamentalChowClass C _ n)
  rw [bivariantIteratedCap_apply, bivariantIteratedCap_apply] at h
  let v := (testBaseChangeIso i k (pullback.fst k (𝟙 X)) (pullback.fst k (𝟙 X) ≫ k) rfl).hom
  let w := (testBaseChangeIso k i (pullback.fst i (𝟙 X)) (pullback.fst i (𝟙 X) ≫ i) rfl).hom
  have eq : commuteComparisonHom i k (𝟙 X) ≫ w ≫ (pullbackSymmetry k i).hom = v := by
    apply pullback.hom_ext <;> simp [w, v]
  have hw : w ≫ (pullback.fst k i ≫ k ≫ s) = pullback.fst k (pullback.fst i (𝟙 X) ≫ i) ≫ k ≫ s := by
    dsimp [w]; rw [← Category.assoc, testBaseChangeIso_hom_fst]
  have hsym : (pullbackSymmetry k i).hom ≫ (pullback.fst i k ≫ i ≫ s) =
      pullback.fst k i ≫ k ≫ s := by simp [pullback.condition_assoc]
  have hfund := regularNormalGysinClass_cap_fundamentalChowClass C (i ≫ s) s i rfl hi n hn
  have ht := cap_push_collapse C s k i c (n-r) (a.cap (𝟙 X) n (fundamentalChowClass C _ n))
  rw [show a.cap (𝟙 X) n (fundamentalChowClass C _ n) = _ from hfund,
    chowPushforwardOfIso_fundamentalChowClass] at ht
  rw [show a.cap (𝟙 X) n (fundamentalChowClass C _ n) = _ from hfund] at h
  rw [cap_push_collapse, ← chowPushforwardOfIso_comp_eq C _ _ _ _ _ _ eq _
    (by rw [Category.assoc, hsym, hw]) _ _ _, h, ← chowGroupDegreeEquiv_chowPushforwardOfIso,
    ← chowPushforwardOfIso_comp_apply C _ _ _ w _ hw hsym, ← ht]
  exact commuteComparisonHom_comp_structureMorphism C s i k (𝟙 X)
end HodgeAtoms.Stack
