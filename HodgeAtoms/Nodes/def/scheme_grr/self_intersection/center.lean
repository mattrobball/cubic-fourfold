module

public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionSelfIntersection
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.ExcessIntersectionFormula
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.DivisorVirtualNormalClass
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleClassBaseChange
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.CommuteOverDedekindBaseProper
import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.EnvelopeDescent
import StacksFrontier.AlgebraicGeometry.Chow.BabyLocalizedChern.ClosedCoverClass
import StacksFrontier.AlgebraicGeometry.Chow.ExteriorProductDedekindBivariantIdentification
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.SplitStep
import StacksFrontier.AlgebraicGeometry.Chow.SubbundleTopChern.RankOne

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf Stacks.AlgebraicGeometry.ReflexiveModules

universe u

namespace HodgeAtoms.SchemeGRR

/-- The excess normal module of a virtual normal bundle of the identity is the whole bundle. -/
theorem excessNormalSheaf_identity {T : Scheme.{u}} [IsLocallyNoetherian T]
    (V : VirtualNormalBundle (𝟙 T)) : Nonempty (V.excessNormalSheaf ≅ V.bundle) := by
  have : IsIso (kernel.ι V.conormalSurjection) :=
    kernel.ι_of_zero ((Stacks.Conormal.isZero_immersionConormalSheaf_of_isIso (𝟙 T)).eq_of_tgt
      _ _)
  have := isIso_toDoubleDual_of_isFiniteLocallyFree V.bundle V.isFiniteLocallyFree
  exact ⟨(Stacks.AlgebraicGeometry.dualMapIso (asIso (kernel.ι V.conormalSurjection))).symm ≪≫
    (asIso (toDoubleDual V.bundle)).symm⟩

/-- The class of a virtual normal bundle of the identity caps the fundamental class of a test
scheme by the top Chern class of the bundle. -/
theorem virtualNormalBundleClass_identity_fundamental (C : ChowSituation.{u}) {Z : Scheme.{u}}
    (sZ : Z ⟶ C.S) [LocallyOfFiniteType sZ] (V : VirtualNormalBundle (𝟙 Z)) (r n : ℕ)
    (hn : 0 + r = n)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V.bundle n]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V.bundle r]
    {T : Scheme.{u}} (g : T ⟶ Z) [LocallyOfFiniteType g] (k : ℤ)
    (hk : schemeDeltaDimension C (g ≫ sZ) ≤ (k : EInt)) :
    letI := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank V.bundle r g
    chowPushforwardOfIso C (pullback.fst (𝟙 Z) g ≫ sZ) (g ≫ sZ) (identityBaseChangeIso g).hom
        (identityBaseChangeIso_hom_comp_base C sZ g) (k - (n : ℤ))
        ((virtualNormalBundleClass C sZ sZ (𝟙 Z) (Category.id_comp sZ) V n).cap g k
          (fundamentalChowClass C (g ≫ sZ) k)) ≍
      GenuineChern.chernCap C r (g ≫ sZ) ((Scheme.Modules.pullback g).obj V.bundle) k
        (Fin.last r) (fundamentalChowClass C (g ≫ sZ) k) := by
  subst hn
  have : IsLocallyNoetherian T := LocallyOfFiniteType.isLocallyNoetherian (g ≫ sZ)
  have sq : IsPullback (𝟙 T) g g (𝟙 Z) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hreg : IsRegularImmersion (𝟙 T) :=
    Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_of_smooth (𝟙 T) (𝟙 T)
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (conormalModule (𝟙 T)) 0 :=
    isFiniteLocallyFreeOfRank_zero_of_isZero _
      (Stacks.Conormal.isZero_immersionConormalSheaf_of_isIso (𝟙 T))
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank V.bundle r g
  let W := V.baseChange (𝟙 Z) (𝟙 T) g g sq
  have rW : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      W.bundle (0 + r) := isFiniteLocallyFreeOfRank_modulePullback g V.bundle (0 + r) inferInstance
  have rE := W.isFiniteLocallyFreeOfRank_excessNormalSheaf_of_add 0 r
  have e : W.excessNormalSheaf ≅ (Scheme.Modules.pullback g).obj V.bundle :=
    (excessNormalSheaf_identity W).some
  rw [virtualNormalBundleClass_cap_fundamentalChowClass_excess C sZ sZ (𝟙 Z)
    (Category.id_comp sZ) V 0 r
    (isVirtualNormalBundleClass_virtualNormalBundleClass C sZ sZ (𝟙 Z) _ V (0 + r)) g (𝟙 T) g sq
    (g ≫ sZ) (Category.id_comp _) hreg k hk]
  rw [chowPushforwardOfIso_comp_apply]
  have hid : sq.flip.isoPullback.hom ≫ (identityBaseChangeIso g).hom = 𝟙 T :=
    sq.flip.isoPullback_hom_snd
  rw [chowPushforwardOfIso_congr_apply C _ _ _ (𝟙 T) hid _ (Category.id_comp _),
    chowPushforwardOfIso_id]
  refine (chowGroupDegreeEquiv_heq C _ _ _).trans ?_
  rw [GenuineChern.chernCap_congr C (g ≫ sZ) r e]
  exact chernCap_heq_congr C (g ≫ sZ) _ r (by simp) rfl
    (congr_arg_heq (fundamentalChowClass C (g ≫ sZ)) (by simp))

/-- The class of a virtual normal bundle of the identity is the top Chern class of the bundle. -/
theorem virtualNormalBundleClass_identity (C : ChowSituation.{u}) {Z : Scheme.{u}}
    (sZ : Z ⟶ C.S) [LocallyOfFiniteType sZ] (V : VirtualNormalBundle (𝟙 Z)) (r : ℕ)
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} V.bundle r] :
    virtualNormalBundleClass C sZ sZ (𝟙 Z) (Category.id_comp sZ) V r =
      GenuineChern.chernClass C sZ V.bundle r (Fin.last r) := by
  refine BivariantClass.eq_of_cap_fundamentalChowClass_eq C _ sZ sZ (𝟙 Z) _ _ ?_
  intro T g _ _ k
  by_cases hk : relativeDimension C.dimensionFunction (g ≫ sZ) (genericPoint T) = k
  swap
  · rw [fundamentalChowClass_eq_zero_of_ne C _ hk, map_zero, map_zero]
  have hdim : schemeDeltaDimension C (g ≫ sZ) ≤ (k : EInt) := by
    rw [schemeDeltaDimension_eq_genericPoint, hk]
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank V.bundle r g
  refine chowPushforwardOfIso_injective C (pullback.fst (𝟙 Z) g ≫ sZ) (g ≫ sZ)
    (identityBaseChangeIso g).hom (identityBaseChangeIso_hom_comp_base C sZ g) (k - (r : ℤ)) ?_
  refine (eq_of_heq (virtualNormalBundleClass_identity_fundamental C sZ V r r (Nat.zero_add r) g
    k hdim)).trans ?_
  exact (GenuineChern.idRule_chernClass C sZ V.bundle r (Fin.last r) g k _).symm

/-- A proper pushforward does not see how the structure morphism of the source is written. -/
theorem properChowPushforward_chowGroupCongr (C : ChowSituation.{u}) {A B : Scheme.{u}}
    {s s' : A ⟶ C.S} [LocallyOfFiniteType s] [LocallyOfFiniteType s'] (h : s = s') (sB : B ⟶ C.S)
    [LocallyOfFiniteType sB] (f : A ⟶ B) [IsProper f] (hf : f ≫ sB = s) (hf' : f ≫ sB = s')
    (k : ℤ) (α : chowGroup C s k) :
    properChowPushforward C s' sB f hf' k (properPushforwardDescends C _ _ _ _ _)
        (chowGroupCongr C h k α) =
      properChowPushforward C s sB f hf k (properPushforwardDescends C _ _ _ _ _) α := by
  subst h
  rw [chowGroupCongr_self]

/-- **Self-intersection formula** on integral Chow groups: for a regular closed immersion
`i : Z ⟶ X` of codimension `r` and `g : V ⟶ X`, the Gysin map of `i` along `g` applied to a class
pushed forward from `Z ×_X V` is the cap product with the top Chern class of the normal module. -/
theorem regularNormalGysinClass_cap_push (C : ChowSituation.{u}) {Z X V : Scheme.{u}}
    (sX : X ⟶ C.S) [LocallyOfFiniteType sX] (i : Z ⟶ X) [IsClosedImmersion i] {r : ℕ}
    (hreg : IsRegularClosedImmersionOfCodim i r) (g : V ⟶ X) [LocallyOfFiniteType g]
    [Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      ((Scheme.Modules.pullback (pullback.fst i g)).obj (dualSheaf (conormalModule i))) r]
    (hs : pullback.snd i g ≫ g ≫ sX = pullback.fst i g ≫ i ≫ sX) (k : ℤ)
    (α : chowGroup C (pullback.fst i g ≫ i ≫ sX) k) :
    (regularNormalGysinClass C (i ≫ sX) sX i rfl hreg).cap g k
        (properChowPushforward C (pullback.fst i g ≫ i ≫ sX) (g ≫ sX) (pullback.snd i g) hs k
          (properPushforwardDescends C _ _ _ _ _) α) =
      GenuineChern.chernCap C r (pullback.fst i g ≫ i ≫ sX)
        ((Scheme.Modules.pullback (pullback.fst i g)).obj (dualSheaf (conormalModule i))) k
        (Fin.last r) α := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ sX)
  have := hreg.isFiniteLocallyFreeOfRank_conormalModule
  let N := VirtualNormalBundle.ofIsRegularImmersion i hreg.isRegularImmersion
  have rN : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
    N.bundle r := isFiniteLocallyFreeOfRank_dualSheaf' (conormalModule i) r
  let y := pullback.fst i g
  let j := pullback.snd i g
  have hy : j ≫ g = y ≫ i := pullback.condition.symm
  have sq : IsPullback (𝟙 Z) (𝟙 Z) i i := IsKernelPair.id_of_mono i
  let V' := N.baseChange i (𝟙 Z) (𝟙 Z) i sq
  have rV : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      V'.bundle r := isFiniteLocallyFreeOfRank_modulePullback (𝟙 Z) N.bundle r rN
  let c := regularNormalGysinClass C (i ≫ sX) sX i rfl hreg
  let θ := subschemeTestBaseChangeIso i (𝟙 Z) (𝟙 Z) i sq y
  let q := identityBaseChangeIso y
  let h' : pullback i (y ≫ i) ⟶ pullback i g := θ.hom ≫ q.hom
  have hq : q.hom = pullback.snd (𝟙 Z) y := rfl
  have hθ1 : θ.hom ≫ pullback.fst (𝟙 Z) y = pullback.fst i (y ≫ i) := by
    have := subschemeTestBaseChangeIso_hom_fst i (𝟙 Z) (𝟙 Z) i sq y
    rwa [Category.comp_id] at this
  have hθ2 : θ.hom ≫ pullback.snd (𝟙 Z) y = pullback.snd i (y ≫ i) :=
    subschemeTestBaseChangeIso_hom_snd i (𝟙 Z) (𝟙 Z) i sq y
  have h1 : h' ≫ y = pullback.fst i (y ≫ i) := by
    rw [Category.assoc, hq, ← pullback.condition, Category.comp_id, hθ1]
  have h2 : h' ≫ j = pullback.snd i (y ≫ i) ≫ j := by rw [Category.assoc, hq, ← hθ2, Category.assoc]
  have hθs : θ.hom ≫ (pullback.fst (𝟙 Z) y ≫ i ≫ sX) = pullback.fst i (y ≫ i) ≫ i ≫ sX := by
    rw [← Category.assoc, hθ1]
  -- the class pulled back to the centre
  have key : chowPushforwardOfIso C (pullback.fst i (y ≫ i) ≫ i ≫ sX)
      (pullback.fst (𝟙 Z) y ≫ i ≫ sX) θ.hom hθs (k - r)
        (c.cap (y ≫ i) k (chowGroupCongr C (Category.assoc y i sX).symm k α)) =
      (GenuineChern.chernClass C (i ≫ sX) V'.bundle r (Fin.last r)).cap y k α := by
    rw [← virtualNormalBundleClass_identity C (i ≫ sX) V' r]
    exact (virtualNormalGysinClass_cap_baseChange C (i ≫ sX) sX i rfl (𝟙 Z) (𝟙 Z) i sq N r
      (i ≫ sX) (Category.id_comp _) y k α).symm
  have := pullbackPreservesRank_of_isFiniteLocallyFreeOfRank V'.bundle r y
  let e : (Scheme.Modules.pullback y).obj V'.bundle ≅
      (Scheme.Modules.pullback y).obj (dualSheaf (conormalModule i)) :=
    (Scheme.Modules.pullback y).mapIso ((Scheme.Modules.pullbackId Z).app _)
  rw [← properChowPushforward_chowGroupCongr C (Category.assoc y i sX).symm (g ≫ sX) j hs
    (by rw [← Category.assoc, hy])]
  refine (BivariantClass.cap_properChowPushforward c (properPushforwardDescends C) g j (y ≫ i) hy
    h' h1 h2 k _).trans ?_
  refine (properChowPushforward_comp_apply C _ (pullback.fst (𝟙 Z) y ≫ i ≫ sX) _ θ.hom q.hom h' rfl
    hθs (identityBaseChangeIso_hom_comp_base C (i ≫ sX) y) _ _
    (properPushforwardDescends C _ _ _ _ _) (properPushforwardDescends C _ _ _ _ _) _ _).trans ?_
  refine (congrArg (chowPushforwardOfIso C (pullback.fst (𝟙 Z) y ≫ i ≫ sX) (y ≫ i ≫ sX) q.hom
    (identityBaseChangeIso_hom_comp_base C (i ≫ sX) y) (k - r)) key).trans ?_
  refine (GenuineChern.idRule_chernClass C (i ≫ sX) V'.bundle r (Fin.last r) y k α).trans ?_
  exact GenuineChern.chernCap_congr C _ r e k _ α

end HodgeAtoms.SchemeGRR
