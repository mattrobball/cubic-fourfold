module

public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.integral_test_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.quotient_preimage_irreducible
public import HodgeAtoms.Nodes.«def».chow.torus_character_line
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso

public import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.marked_weight
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.character_mark
import HodgeAtoms.Nodes.«def».iritani.equivariant_fundamental_solution_coefficient.descendant_recurrence.character_coordinates
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.char_unit_single
public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

set_option quotPrecheck false in
local notation "BT" => (quotientStackOver (T).X (Over.mk (𝟙 S))).X
set_option quotPrecheck false in
local notation "BG" => quotientSlice (T).X (Over.mk (𝟙 S))
set_option quotPrecheck false in
local notation "tot" => (BT).toSchPseudofunctor.CoGrothendieck
set_option quotPrecheck false in
local notation "split₁" => (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
set_option quotPrecheck false in
local notation "wt" n:max => Finsupp.single (⟨0⟩ : ULift.{0} (Fin 1)) (n : ℤ)
set_option quotPrecheck false in
local notation "ringB" => TauCeti.SheafOfModules.ringCatSheaf
  (StackBigFlatSite.structureSheaf (BT).toSchPseudofunctor (BT).isGroupoid)

local notation "M" => Pseudofunctor.CoGrothendieck.map
local notation "pt" K:max => Spec (CommRingCat.of K)

/-- The only unit fixing a nonzero section over a field is one. -/
theorem specSectionScalar_unit_eq_one {D : StackInGroupoids.{0}}
    (L : StackFiniteLocallyFreeModule D) {F : Type} [Field F]
    (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
    (s : L.carrier.val.obj (op (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck)))
    (hs : s ≠ 0) (r : Γ(pt F, ⊤)ˣ)
    (h : s = (show (TauCeti.SheafOfModules.ringCatSheaf
      (StackBigFlatSite.structureSheaf D.toSchPseudofunctor D.isGroupoid)).obj.obj
        (op (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck)) from r.val) • s) : r = 1 := by
  apply Units.ext
  let E := specSectionScalar (Q := D) z
  obtain ⟨c,hc⟩ := E.surjective r.val
  have hc1 : c = 1 := by
    apply specSectionScalar_smul_injective L (x := z) s hs
    change E c • s = E 1 • s
    rw [hc,map_one,one_smul]
    exact h.symm
  exact hc.symm.trans ((congrArg E hc1).trans (map_one E))

set_option backward.isDefEq.respectTransparency false in
/-- Character bases that separate markings and realize all scalar changes. -/
theorem BT_character_coordinates
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h) :
    let L := fun n : ℤ => torusCharacterLine split₁ (wt n)
    let d := schemePointObject t
    ∃ τ : ∀ n, (L n).carrier.val.obj (op d),
      (∀ (K : Type) [Field K] (z : (BT).toSchPseudofunctor.obj ⟨op (pt K)⟩)
        (α : (⟨pt K,z⟩ : tot) ⟶ d) (n : ℤ), (L n).carrier.val.map α.op (τ n) ≠ 0) ∧
      (∀ (A : Type) [CommRing A] (u : Aˣ) (z : (BT).toSchPseudofunctor.obj ⟨op (pt A)⟩)
        (α : (⟨pt A,z⟩ : tot) ⟶ d), ∃ β : (⟨pt A,z⟩ : tot) ⟶ d,
          (L 1).carrier.val.map β.op (τ 1) =
            specSectionScalar (Q := BT) z u.val • (L 1).carrier.val.map α.op (τ 1)) ∧
      (∀ (F : Type) [Field F] (z : (BT).toSchPseudofunctor.obj ⟨op (pt F)⟩)
        (α β : (⟨pt F,z⟩ : tot) ⟶ d),
        (L 1).carrier.val.map α.op (τ 1) = (L 1).carrier.val.map β.op (τ 1) → α = β) ∧
      ∀ (F : Type) [Field F] (z : (BT).toSchPseudofunctor.obj ⟨op (pt F)⟩)
        (α β : (⟨pt F,z⟩ : tot) ⟶ d), ∃ r : Γ(pt F, ⊤)ˣ,
        ∀ n : ℤ, (L n).carrier.val.map β.op (τ n) =
          (show (ringB).obj.obj (op (⟨pt F,z⟩ : tot)) from (r ^ n).val) •
            (L n).carrier.val.map α.op (τ n) := by
  intro L d
  obtain ⟨e,_⟩ := ht S (𝟙 S)
  obtain ⟨τ,hn,hm⟩ := BT_character_markings t ht
    (BT_marking_base T d e) (BT_vertical_translation T) (by
      intro R _ x
      obtain ⟨f,rfl⟩ := Spec.map_surjective x
      let _ : Algebra ℂ R := f.hom.toAlgebra
      exact ⟨charUnit_single_bijective (k := ℂ) (R := R),
        fun g n => charUnit_single_pow (k := ℂ) (R := R) n g⟩)
  have shift (A : Type) [CommRing A] (u : Aˣ)
      (z : (BT).toSchPseudofunctor.obj ⟨op (pt A)⟩)
      (α : (⟨pt A,z⟩ : tot) ⟶ d) :
      ∃ β : (⟨pt A,z⟩ : tot) ⟶ d, (L 1).carrier.val.map β.op (τ 1) =
        specSectionScalar (Q := BT) z u.val • (L 1).carrier.val.map α.op (τ 1) := by
    let r : Γ(pt A, ⊤)ˣ := Units.map (specSectionScalar (Q := BT) z).toMonoidHom u
    obtain ⟨β,hβ⟩ := (hm A z α).2 r
    have h := hβ 1
    rw [zpow_one] at h
    exact ⟨β,h⟩
  have sep (F : Type) [Field F] (z : (BT).toSchPseudofunctor.obj ⟨op (pt F)⟩)
      (α β : (⟨pt F,z⟩ : tot) ⟶ d)
      (h : (L 1).carrier.val.map α.op (τ 1) = (L 1).carrier.val.map β.op (τ 1)) :
      α = β := by
    obtain ⟨r,hr,hs⟩ := (hm F z α).1 β
    have h1 := hs 1
    rw [zpow_one] at h1
    apply Eq.symm
    apply hr
    exact specSectionScalar_unit_eq_one (L 1) z _ (hn F z α 1) r (h.trans h1)
  refine ⟨τ,hn,shift,sep,?_⟩
  intro F _ z α β
  obtain ⟨r,_,hr⟩ := (hm F z α).1 β
  exact ⟨r,hr⟩

set_option backward.isDefEq.respectTransparency false in
/-- Propagate the marked orbit weight for the first character to simultaneous
transition equations for the full family. -/
theorem simultaneous_marked_weights
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    {D : StackInGroupoids.{0}} (q : StackInGroupoids.Hom Q.X D)
    (t : StackInGroupoids.Hom (schemeStack S) D)
    (sq : IsTwoCartesian k Y.toBase q t)
    (L : ℤ → StackFiniteLocallyFreeModule D)
    (hc : let d := schemePointObject t
      ∃ τ : ∀ n, (L n).carrier.val.obj (op d),
      (∀ (K : Type) [Field K] (z : D.toSchPseudofunctor.obj ⟨op (pt K)⟩)
        (α : (⟨pt K,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d) (n : ℤ), (L n).carrier.val.map α.op (τ n) ≠ 0) ∧
      (∀ (A : Type) [CommRing A] (u : Aˣ) (z : D.toSchPseudofunctor.obj ⟨op (pt A)⟩)
        (α : (⟨pt A,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d), ∃ β : (⟨pt A,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d,
          (L 1).carrier.val.map β.op (τ 1) =
            specSectionScalar (Q := D) z u.val • (L 1).carrier.val.map α.op (τ 1)) ∧
      (∀ (F : Type) [Field F] (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
        (α β : (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d),
        (L 1).carrier.val.map α.op (τ 1) = (L 1).carrier.val.map β.op (τ 1) → α = β) ∧
      ∀ (F : Type) [Field F] (z : D.toSchPseudofunctor.obj ⟨op (pt F)⟩)
        (α β : (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck) ⟶ d), ∃ r : Γ(pt F, ⊤)ˣ,
        ∀ n : ℤ, (L n).carrier.val.map β.op (τ n) =
          (show (TauCeti.SheafOfModules.ringCatSheaf (StackBigFlatSite.structureSheaf D.toSchPseudofunctor D.isGroupoid)).obj.obj (op (⟨pt F,z⟩ : D.toSchPseudofunctor.CoGrothendieck)) from (r ^ n).val) •
            (L n).carrier.val.map α.op (τ n))
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (P : StackFiniteLocallyFreeModule Q.X)
    (hP : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = 1)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (frame : let U := T_B.openComplement (V.W.toStackOver Y)
      Nonempty ((stackFiniteLocallyFree_pullback
        ((U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k) P).carrier ≅
          (stackFiniteLocallyFree_unit U.1.X).carrier)) :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)
      let χ := fun n => stackFiniteLocallyFree_pullback q (L n)
      ∃ (a : ℤ) (b : P.carrier.val.obj (op y))
        (v : ∀ n, (χ n).carrier.val.obj (op y)), b ≠ 0 ∧ (∀ n, v n ≠ 0) ∧
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, ∃ t : (R.obj.obj (op w))ˣ,
            P.carrier.val.map g.op b = (t ^ a).val • P.carrier.val.map f.op b ∧
            ∀ n, (χ n).carrier.val.map g.op (v n) =
              (t ^ n).val • (χ n).carrier.val.map f.op (v n) := by
  intro U j K _ x y R χ
  obtain ⟨τ,hn,shift,sep,hm⟩ := hc
  obtain ⟨α,a,b,hb,h⟩ := marked_orbit_leading_weight Y Q k q t sq (L 1) (τ 1)
    shift sep V C hV P hP B hB T_B hTB frame K x
  refine ⟨a,b,fun n => (L n).carrier.val.map α.op (τ n),hb,
    fun n => hn K ((M q).obj y).fiber α n,?_⟩
  intro F _ z w f g
  obtain ⟨r,hr⟩ := hm F ((M q).obj w).fiber ((M q).map f ≫ α) ((M q).map g ≫ α)
  refine ⟨r,h F z f g r ?_,?_⟩
  · have h1 := hr 1
    rw [zpow_one] at h1
    exact h1
  intro n
  exact ((specSectionScalar_map_comp (L n) ((M q).map g) α (τ n)).trans (hr n)).trans
    (congrArg (fun s : (L n).carrier.val.obj (op ((M q).obj w)) =>
      (show R.obj.obj (op w) from (r ^ n).val) • s)
      (specSectionScalar_map_comp (L n) ((M q).map f) α (τ n)).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Over a field in the frame domain there is a nonzero vector of integral weight.
The same transition parameter works for every power of the character. -/
theorem torus_orbit_frame_weight
    (Y Q : StackOver S) (k : StackInGroupoids.Hom Y.X Q.X)
    (q : StackInGroupoids.Hom Q.X (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (t : StackInGroupoids.Hom (schemeStack S) (quotientStackOver (T).X (Over.mk (𝟙 S))).X)
    (sq : IsTwoCartesian k Y.toBase q t)
    (ht : ∀ (U : Scheme.{0}) (x : U ⟶ S),
      ∃ e : (sliceExtensionTotalComparison (quotientSlice (T).X (Over.mk (𝟙 S)))).obj
          ⟨U, (t.app ⟨op U⟩).toFunctor.obj ⟨⟨x⟩⟩⟩ ≅ (trivialTorsorFunctor T).obj (Over.mk x),
        ∃ h, (totalProj (quotientSlice (T).X (Over.mk (𝟙 S)))).map e.hom = eqToHom h)
    (V : IntegralClosedSubstack Y)
    (C : Set (dmFiniteTypeProperStacks.points Q.X))
    (hV : ∀ a : StackFieldPoint Y.X.toSchPseudofunctor,
      V.W.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points Y.X from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∈ stackPointsMap k ⁻¹' C)
    (P : StackFiniteLocallyFreeModule Q.X)
    (hP : ∀ (x : Q.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (P.pullback x).rank t = 1)
    (B : Set (dmFiniteTypeProperStacks.points V.W.toStack))
    (hB : @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (hd : @Dense _ (dmFiniteTypeProperStacks.pointsTopology V.W.toStack) B)
    (T_B : ClosedSubstack V.W.toStack)
    (hTB : ∀ a : StackFieldPoint V.W.toStack.toSchPseudofunctor,
      T_B.objects.prop ⟨op a.S⟩ a.x ↔
        (show dmFiniteTypeProperStacks.points V.W.toStack from
          Quot.mk _ ⟨a.S, a.isSpecOfField, a.x⟩) ∉ B)
    (frame : let U := T_B.openComplement (V.W.toStackOver Y)
      Nonempty ((stackFiniteLocallyFree_pullback
        ((U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k) P).carrier ≅
          (stackFiniteLocallyFree_unit U.1.X).carrier)) :
    let U := T_B.openComplement (V.W.toStackOver Y)
    let j := (U.2.left.vcomp (V.W.inclusionOver Y).left).vcomp k
    ∀ (K : Type) [Field K] (x : U.1.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩),
      let y := (Pseudofunctor.CoGrothendieck.map j).obj ⟨Spec (CommRingCat.of K), x⟩
      let R := TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf Q.X.toSchPseudofunctor Q.X.isGroupoid)
      let split := (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      let χ := fun a : ℤ => stackFiniteLocallyFree_pullback q
        (torusCharacterLine split (Finsupp.single ⟨0⟩ a))
      ∃ (a : ℤ) (b : P.carrier.val.obj (op y))
        (v : ∀ n, (χ n).carrier.val.obj (op y)), b ≠ 0 ∧ (∀ n, v n ≠ 0) ∧
        ∀ (F : Type) [Field F] (z : Q.X.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of F))⟩),
          let w : Q.X.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of F), z⟩
          ∀ f g : w ⟶ y, ∃ t : (R.obj.obj (op w))ˣ,
            P.carrier.val.map g.op b = (t ^ a).val • P.carrier.val.map f.op b ∧
            ∀ n, (χ n).carrier.val.map g.op (v n) =
              (t ^ n).val • (χ n).carrier.val.map f.op (v n) := by
  clear hd
  exact simultaneous_marked_weights Y Q k q t sq
    (fun n : ℤ => torusCharacterLine split₁ (wt n)) (BT_character_coordinates t ht)
    V C hV P hP B hB T_B hTB frame

end HodgeAtoms.Stack
