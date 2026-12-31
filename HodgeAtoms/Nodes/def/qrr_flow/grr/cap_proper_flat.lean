module
public meta import HodgeAtoms.Blueprint.Attr
public import StacksFrontier.AlgebraicGeometry.Chow.LocalizedChern.RegularImmersionStructureSheaf
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction
import StacksFrontier.AlgebraicGeometry.Chow.GysinLocalCompleteIntersection.RegularImmersionBaseChangeClass
import StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.VirtualNormalBundleClassBaseChange

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Stacks.Chow
open Stacks.AlgebraicGeometry.RegularIdealSheaf
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false

/-- Proper compatibility at a test given by an equality of maps. -/
theorem cap_proper_test_eq (C : ChowSituation.{0}) {Z X Y V : Scheme.{0}}
    (s : X ⟶ C.S) [LocallyOfFiniteType s] (i : Z ⟶ X) [IsClosedImmersion i]
    {p : ℤ} (c : BivariantClass C (gysinSystemOfInvertible C) (i ≫ s) s i rfl p)
    (k : Y ⟶ X) [LocallyOfFiniteType k] (b : V ⟶ Y) [IsProper b]
    (u : V ⟶ X) [LocallyOfFiniteType u] (hu : b ≫ k = u)
    (sV : V ⟶ C.S) [LocallyOfFiniteType sV] (hs : u ≫ s = sV)
    (q : pullback i u ⟶ pullback i k) [IsProper q]
    (sq : IsPullback (pullback.snd i u) q b (pullback.snd i k))
    (hf : q ≫ pullback.fst i k = pullback.fst i u)
    (m : ℤ) (z : chowGroup C sV m) :
    c.cap k m (properChowPushforward C sV (k ≫ s) b (by rw [← Category.assoc, hu, hs]) m
      (properPushforwardDescends _ _ _ _ _ _) z) =
    properChowPushforward C (pullback.fst i u ≫ i ≫ s) (pullback.fst i k ≫ i ≫ s) q
      (by rw [← Category.assoc, hf]) (m-p) (properPushforwardDescends _ _ _ _ _ _)
      (c.cap u m (chowGroupCongr C hs.symm m z)) := by
  subst sV u
  exact c.cap_properPushforward k b q sq hf m z

/-- Simultaneous flat base change of the ambient scheme and proper pushforward
of the test scheme preserve cap product with the regular normal class. -/
@[blueprint "HodgeAtoms.Stack.regularCap_proper_flat"]
theorem regularCap_proper_flat (C : ChowSituation.{0}) {Z X Y Z' U V : Scheme.{0}}
    (s : X ⟶ C.S) [LocallyOfFiniteType s] (i : Z ⟶ X) [IsClosedImmersion i]
    {r : ℕ} (hr : IsRegularClosedImmersionOfCodim i r)
    (k : Y ⟶ X) [LocallyOfFiniteType k] (a : U ⟶ X) [Flat a] [LocallyOfFiniteType a]
    (i' : Z' ⟶ U) [IsClosedImmersion i'] (hr' : IsRegularClosedImmersionOfCodim i' r)
    (g : Z' ⟶ Z) (sq : IsPullback i' g a i)
    (b : V ⟶ Y) [IsProper b] (t : V ⟶ U) [LocallyOfFiniteType t] (ht : b ≫ k = t ≫ a)
    (l : pullback i' t ⟶ pullback i k) [IsProper l]
    (sl : IsPullback (pullback.snd i' t) l b (pullback.snd i k))
    (hl : l ≫ pullback.fst i k = pullback.fst i' t ≫ g)
    (m : ℤ) (z : chowGroup C (t ≫ a ≫ s) m) :
    (regularNormalGysinClass C (i ≫ s) s i rfl hr).cap k m
      (properChowPushforward C _ (k ≫ s) b (by rw [← Category.assoc, ht, Category.assoc]) m
        (properPushforwardDescends _ _ _ _ _ _) z) =
    properChowPushforward C (pullback.fst i' t ≫ i' ≫ a ≫ s) (pullback.fst i k ≫ i ≫ s) l
      (by rw [← Category.assoc, hl, Category.assoc, ← Category.assoc g, ← sq.w, Category.assoc]) (m-r)
      (properPushforwardDescends _ _ _ _ _ _)
      ((regularNormalGysinClass C (i' ≫ a ≫ s) (a ≫ s) i' rfl hr').cap t m z) := by
  let e := subschemeTestBaseChangeIso i i' g a sq t
  have hs : IsPullback (pullback.snd i (t ≫ a)) e.hom (𝟙 V) (pullback.snd i' t) :=
    IsPullback.of_vert_isIso ⟨by rw [Category.comp_id, subschemeTestBaseChangeIso_hom_snd]⟩
  have hq : IsPullback (pullback.snd i (t ≫ a)) (e.hom ≫ l) b (pullback.snd i k) := by
    simpa only [Category.id_comp] using hs.paste_vert sl
  have hfst : e.hom ≫ l ≫ pullback.fst i k = pullback.fst i (t ≫ a) := by
    rw [hl]; exact subschemeTestBaseChangeIso_hom_fst i i' g a sq t
  have hbase : e.hom ≫ (pullback.fst i' t ≫ i' ≫ a ≫ s) =
      pullback.fst i (t ≫ a) ≫ i ≫ s :=
    subschemeTestBaseChangeIso_hom_comp_structure i i' g a sq t s
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian (i ≫ s)
  have : IsLocallyNoetherian Z' := LocallyOfFiniteType.isLocallyNoetherian (i' ≫ a ≫ s)
  have := hr.isFiniteLocallyFreeOfRank_conormalModule
  have := hr'.isFiniteLocallyFreeOfRank_conormalModule
  let N := VirtualNormalBundle.ofIsRegularImmersion i hr.isRegularImmersion
  let N' := VirtualNormalBundle.ofIsRegularImmersion i' hr'.isRegularImmersion
  let M := N.baseChange i i' g a sq
  have : IsIso M.surjection := VirtualNormalBundle.isIso_baseChange_surjection_of_flat g a sq N
  have : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank M.bundle r :=
    Stacks.Chow.isFiniteLocallyFreeOfRank_modulePullback g N.bundle r inferInstance
  have he := virtualNormalGysinClass_eq_of_dualIso C (i' ≫ a ≫ s) (a ≫ s) i' rfl M N'
    (VirtualNormalBundle.dualIsoOfIsIsoSurjection _ _)
    (VirtualNormalBundle.dualIsoOfIsIsoSurjection_hom_comp_surjection _ _) r
  have hc := virtualNormalGysinClass_cap_baseChange C (i ≫ s) s i rfl i' g a sq N r
    (i' ≫ a ≫ s) rfl t m z
  rw [he] at hc
  rw [cap_proper_test_eq C s i _ k b _ ht _ (Category.assoc t a s) (e.hom ≫ l) hq
    (by rw [Category.assoc, hfst]) m z]
  rw [properChowPushforward_comp_apply C _ _ _ e.hom l _ rfl hbase
    (by rw [← Category.assoc, hl, Category.assoc, ← Category.assoc g, ← sq.w, Category.assoc]) _ _
    (properPushforwardDescends _ _ _ _ _ _) (properPushforwardDescends _ _ _ _ _ _),
    properChowPushforward_eq_chowPushforwardOfIso C _ _ e.hom]
  apply congrArg
  exact hc.symm
end HodgeAtoms.Stack
