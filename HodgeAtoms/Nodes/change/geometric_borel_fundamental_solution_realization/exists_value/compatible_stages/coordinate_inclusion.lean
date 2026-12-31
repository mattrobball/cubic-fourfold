module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts.slice.api
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry.coordinates
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "GTor(" r ")" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Rep" P:max => (StackOver.mk (schemeStack (Over.left P))
  (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Over.hom P))) : StackOver S)

/-- Between two rank-one standard pairs, extension by zero in marked coordinates is an equivariant
closed embedding of the punctured affine spaces. -/
theorem exists_coordinate_inclusion (v d : ℤ) (s t : ℕ) (hst : s ≤ t)
    (hs : d - v < ((s + 1 : ℕ) : ℤ)) (ht : d - v < ((t + 1 : ℕ) : ℤ)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hs
    let c := mkStandardStablePair (k := ℂ) (r := 1) v d (t + 1) ht
    letI := a.pair.action
    letI := c.pair.action
    letI := a.pair.torsorObject.act
    letI := c.pair.torsorObject.act
    ∀ (la : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (lc : ULift.{0} (Fin c.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (t + 1))),
    ∃ i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E,
      AlgebraicGeometry.IsClosedImmersion i.left ∧
      γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ i =
        ((GTor(1)).X ◁ i) ≫ γ[(GTor(1)).X, c.pair.torsorObject.E] ∧
      ∀ (u : ComplexPoint a.pair.torsorObject.E) (j : Fin (t + 1)),
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            (((u ≫ i) ≫ c.pair.openTorsor.eps).left.appTop
              (AffineSpace.coord S (lc.symm (⟨0⟩, ⟨j⟩)))) =
          if h : j.val < s + 1 then
            (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
              ((u ≫ a.pair.openTorsor.eps).left.appTop
                (AffineSpace.coord S (la.symm (⟨0⟩, ⟨⟨j.val, h⟩⟩))))
          else 0 := by
  intro a c la lc
  let Va : Over S := Over.mk ((AffineSpace (ULift.{0} (Fin a.pair.dimension)) S) ↘ S)
  let Vc : Over S := Over.mk ((AffineSpace (ULift.{0} (Fin c.pair.dimension)) S) ↘ S)
  letI : ModObj (GTor(1)).X Va := a.pair.action
  letI : ModObj (GTor(1)).X Vc := c.pair.action
  letI : ModObj (GTor(1)).X a.pair.torsorObject.E := a.pair.torsorObject.act
  letI : ModObj (GTor(1)).X c.pair.torsorObject.E := c.pair.torsorObject.act
  let vec : ULift.{0} (Fin c.pair.dimension) →
      Γ(AffineSpace (ULift.{0} (Fin a.pair.dimension)) S, ⊤) :=
    fun k =>
      let j : Fin (t + 1) := (lc k).2.down
      if h : j.val < s + 1 then
        AffineSpace.coord S
          (la.symm (ULift.up (0 : Fin 1), ULift.up (⟨j.val, h⟩ : Fin (s + 1))))
      else 0
  let F : AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ⟶
      AffineSpace (ULift.{0} (Fin c.pair.dimension)) S :=
    AffineSpace.homOfVector (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S) vec
  have hF_over : F ≫ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S ↘ S) =
      AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S :=
    AffineSpace.homOfVector_over _ _
  let Fov : Va ⟶ Vc := Over.homMk F hF_over
  let dataA := HodgeAtoms.mkStandardStablePair_rankOne_scale_range v d s hs
  let dataC := HodgeAtoms.mkStandardStablePair_rankOne_scale_range v d t ht
  have hrangeA : ∀ p : AffineSpace (ULift.{0} (Fin a.pair.dimension)) S,
      p ∈ Set.range a.pair.openTorsor.eps.left ↔
        ∃ j : Fin (s + 1),
          p ∈ (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S).basicOpen
            (AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1), ULift.up j))) := by
    intro p
    rw [show p ∈ Set.range a.pair.openTorsor.eps.left ↔
        ∃ k : ULift.{0} (Fin a.pair.dimension),
          p ∈ (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S).basicOpen
            (AffineSpace.coord S k) from dataA.2 p]
    constructor
    · rintro ⟨k, hk⟩
      let q := la k
      have hq : q.1 = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      have hup : ULift.up q.2.down = q.2 := by cases q.2; rfl
      have hpair : (ULift.up (0 : Fin 1), ULift.up q.2.down) = la k :=
        Prod.ext hq.symm hup
      have hk' : la.symm (ULift.up (0 : Fin 1), ULift.up q.2.down) = k := by
        rw [hpair, Equiv.symm_apply_apply]
      exact ⟨q.2.down, by simpa [hk'] using hk⟩
    · rintro ⟨j, hj⟩
      exact ⟨la.symm (ULift.up (0 : Fin 1), ULift.up j), hj⟩
  have hrangeC : ∀ p : AffineSpace (ULift.{0} (Fin c.pair.dimension)) S,
      p ∈ Set.range c.pair.openTorsor.eps.left ↔
        ∃ j : Fin (t + 1),
          p ∈ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S).basicOpen
            (AffineSpace.coord S (lc.symm (ULift.up (0 : Fin 1), ULift.up j))) := by
    intro p
    rw [show p ∈ Set.range c.pair.openTorsor.eps.left ↔
        ∃ k : ULift.{0} (Fin c.pair.dimension),
          p ∈ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S).basicOpen
            (AffineSpace.coord S k) from dataC.2 p]
    constructor
    · rintro ⟨k, hk⟩
      let q := lc k
      have hq : q.1 = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
      have hup : ULift.up q.2.down = q.2 := by cases q.2; rfl
      have hpair : (ULift.up (0 : Fin 1), ULift.up q.2.down) = lc k :=
        Prod.ext hq.symm hup
      have hk' : lc.symm (ULift.up (0 : Fin 1), ULift.up q.2.down) = k := by
        rw [hpair, Equiv.symm_apply_apply]
      exact ⟨q.2.down, by simpa [hk'] using hk⟩
    · rintro ⟨j, hj⟩
      exact ⟨lc.symm (ULift.up (0 : Fin 1), ULift.up j), hj⟩
  let gpoly : ULift.{0} (Fin c.pair.dimension) →
      MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ :=
    fun k =>
      let j : Fin (t + 1) := (lc k).2.down
      if h : j.val < s + 1 then
        MvPolynomial.X
          (la.symm (ULift.up (0 : Fin 1), ULift.up (⟨j.val, h⟩ : Fin (s + 1))))
      else 0
  let φalg : MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ →ₐ[ℂ]
      MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ := MvPolynomial.aeval gpoly
  let φ : CommRingCat.of (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ) ⟶
      CommRingCat.of (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ) :=
    CommRingCat.ofHom φalg.toRingHom
  have hvar : ∀ kA : ULift.{0} (Fin a.pair.dimension),
      ∃ kC : ULift.{0} (Fin c.pair.dimension),
        φalg (MvPolynomial.X kC) = MvPolynomial.X kA := by
    intro kA
    let q := la kA
    have hq : q.1 = ULift.up (0 : Fin 1) := Subsingleton.elim _ _
    let j0 : Fin (s + 1) := q.2.down
    have hup : ULift.up j0 = q.2 := by
      dsimp only [j0]
    let j1 : Fin (t + 1) := ⟨j0.val, by omega⟩
    let kC : ULift.{0} (Fin c.pair.dimension) :=
      lc.symm (ULift.up (0 : Fin 1), ULift.up j1)
    refine ⟨kC, ?_⟩
    have hlc : (lc kC) = (ULift.up (0 : Fin 1), ULift.up j1) := by
      dsimp only [kC]
      rw [Equiv.apply_symm_apply]
    have hval : ((lc kC).2.down).val < s + 1 := by
      rw [hlc]
      exact j0.isLt
    have hfin : (⟨((lc kC).2.down).val, hval⟩ : Fin (s + 1)) = j0 := by
      apply Fin.ext
      change ((lc kC).2.down).val = j0.val
      rw [hlc]
    have hsymm : la.symm (ULift.up (0 : Fin 1), ULift.up j0) = kA := by
      have hpair : (ULift.up (0 : Fin 1), ULift.up j0) = la kA :=
        Prod.ext hq.symm hup
      rw [hpair, Equiv.symm_apply_apply]
    have hg : gpoly kC = MvPolynomial.X kA := by
      dsimp only [gpoly]
      rw [dif_pos hval, hfin, hsymm]
    rw [show φalg (MvPolynomial.X kC) = gpoly kC from MvPolynomial.aeval_X (f := gpoly) kC, hg]
  have hsurj : Function.Surjective φalg := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C r => exact ⟨MvPolynomial.C r, by simp [φalg]⟩
    | add p q hp hq =>
        obtain ⟨p', hp'⟩ := hp
        obtain ⟨q', hq'⟩ := hq
        exact ⟨p' + q', by rw [map_add, hp', hq']⟩
    | mul_X p k hp =>
        obtain ⟨p', hp'⟩ := hp
        obtain ⟨kC, hkC⟩ := hvar k
        exact ⟨p' * MvPolynomial.X kC, by rw [map_mul, hp', hkC]⟩
  have hφ_surj : Function.Surjective φ := by
    simpa [φ] using hsurj
  let RHS : AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ⟶
      AffineSpace (ULift.{0} (Fin c.pair.dimension)) S :=
    (AffineSpace.SpecIso (ULift.{0} (Fin a.pair.dimension)) (CommRingCat.of ℂ)).hom ≫
      Spec.map φ ≫
    (AffineSpace.SpecIso (ULift.{0} (Fin c.pair.dimension)) (CommRingCat.of ℂ)).inv
  have hbase : RHS ≫ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S ↘ S) =
      AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S := by
    simp only [RHS, Category.assoc, AffineSpace.SpecIso_inv_over]
    have hC : (CommRingCat.ofHom MvPolynomial.C :
        CommRingCat.of ℂ ⟶
          CommRingCat.of (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ)) =
        CommRingCat.ofHom (algebraMap ℂ
          (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ)) := by
      ext1
      exact (MvPolynomial.algebraMap_eq ℂ
        (ULift.{0} (Fin c.pair.dimension))).symm
    rw [hC]
    dsimp only [φ]
    change (AffineSpace.SpecIso (ULift.{0} (Fin a.pair.dimension)) (CommRingCat.of ℂ)).hom ≫
      Spec.map (CommRingCat.ofHom (φalg :
        MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ →+*
        MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap ℂ
        (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ))) =
      AffineSpace (ULift.{0} (Fin a.pair.dimension)) S ↘ S
    rw [AlgebraicGeometry.Spec.map_algHom_comp_map_algebraMap (f := φalg)]
    have hCA : CommRingCat.ofHom (algebraMap ℂ
          (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ)) =
        (CommRingCat.ofHom MvPolynomial.C :
          CommRingCat.of ℂ ⟶
            CommRingCat.of (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ)) := by
      ext1
      exact MvPolynomial.algebraMap_eq ℂ (ULift.{0} (Fin a.pair.dimension))
    rw [hCA]
    rw [← AffineSpace.SpecIso_inv_over (n := ULift.{0} (Fin a.pair.dimension)) (CommRingCat.of ℂ)]
    rw [Iso.hom_inv_id_assoc]
  have hcomp : ∀ k : ULift.{0} (Fin c.pair.dimension),
      RHS.appTop (AffineSpace.coord S k) = vec k := by
    intro k
    change (AffineSpace.SpecIso (ULift.{0} (Fin a.pair.dimension)) (CommRingCat.of ℂ)).hom.appTop
      ((Spec.map (CommRingCat.ofHom φalg.toRingHom)).appTop
        ((AffineSpace.SpecIso (ULift.{0} (Fin c.pair.dimension)) (CommRingCat.of ℂ)).inv.appTop
          (AffineSpace.coord S k))) = vec k
    rw [show (AffineSpace.SpecIso (ULift.{0} (Fin c.pair.dimension)) (CommRingCat.of ℂ)).inv.appTop
          (AffineSpace.coord S k) =
        (Scheme.ΓSpecIso (CommRingCat.of
          (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ))).inv (MvPolynomial.X k) from
      AffineSpace.SpecIso_inv_appTop_coord (n := ULift.{0} (Fin c.pair.dimension))
        (CommRingCat.of ℂ) k]
    have hSpecApp (x : Γ(Spec (CommRingCat.of
        (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ)), ⊤)) :
        (Spec.map (CommRingCat.ofHom φalg.toRingHom)).appTop x =
          (Scheme.ΓSpecIso (CommRingCat.of
            (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ))).inv
              (φalg ((Scheme.ΓSpecIso (CommRingCat.of
                (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ))).hom x)) := by
      rw [AlgebraicGeometry.Spec.map_appTop]
      change (ConcreteCategory.hom
        ((Scheme.ΓSpecIso (CommRingCat.of
            (MvPolynomial (ULift.{0} (Fin c.pair.dimension)) ℂ))).hom ≫
          CommRingCat.ofHom φalg.toRingHom ≫
          (Scheme.ΓSpecIso (CommRingCat.of
            (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ))).inv)) x = _
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
      rw [ConcreteCategory.hom_ofHom]
      rfl
    rw [hSpecApp]
    rw [Iso.inv_hom_id_apply]
    change (AffineSpace.SpecIso (ULift.{0} (Fin a.pair.dimension)) (CommRingCat.of ℂ)).hom.appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
        (MvPolynomial (ULift.{0} (Fin a.pair.dimension)) ℂ))).inv
          (φalg (MvPolynomial.X k))) = vec k
    rw [show φalg (MvPolynomial.X k) = gpoly k from
      MvPolynomial.aeval_X (f := gpoly) k]
    by_cases h : ((lc k).2.down).val < s + 1
    · have hgpoly : gpoly k = MvPolynomial.X
          (la.symm (ULift.up (0 : Fin 1),
            ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))) := by
        dsimp only [gpoly]
        rw [dif_pos h]
      have hvec : vec k = AffineSpace.coord S
          (la.symm (ULift.up (0 : Fin 1),
            ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))) := by
        dsimp only [vec]
        rw [dif_pos h]
      rw [hgpoly, hvec]
      exact AlgebraicGeometry.ComplexPoint.SpecIso_hom_appTop_X
        (n := ULift.{0} (Fin a.pair.dimension)) _
    · have hgpoly : gpoly k = 0 := by
        dsimp only [gpoly]
        rw [dif_neg h]
      have hvec : vec k = 0 := by
        dsimp only [vec]
        rw [dif_neg h]
      rw [hgpoly, hvec]
      simp
  have hF_eq : F = RHS := by
    refine AffineSpace.hom_ext ?_ ?_
    · rw [AffineSpace.homOfVector_over, hbase]
    · intro k
      rw [AffineSpace.homOfVector_appTop_coord]
      exact (hcomp k).symm
  haveI : AlgebraicGeometry.IsClosedImmersion (Spec.map φ) :=
    AlgebraicGeometry.IsClosedImmersion.spec_of_surjective φ hφ_surj
  have hF_closed : AlgebraicGeometry.IsClosedImmersion F := by
    rw [hF_eq]
    infer_instance
  haveI : AlgebraicGeometry.IsClosedImmersion F := hF_closed
  let εA : a.pair.torsorObject.E ⟶ Va := a.pair.openTorsor.eps
  let εC : c.pair.torsorObject.E ⟶ Vc := c.pair.openTorsor.eps
  haveI : IsOpenImmersion εA.left := a.pair.isOpen
  haveI : IsOpenImmersion εC.left := c.pair.isOpen
  have hPre : ∀ p : AffineSpace (ULift.{0} (Fin a.pair.dimension)) S,
      p ∈ Set.range εA.left ↔ F p ∈ Set.range εC.left := by
    intro p
    change p ∈ Set.range a.pair.openTorsor.eps.left ↔
      F p ∈ Set.range c.pair.openTorsor.eps.left
    rw [hrangeA p, hrangeC (F p)]
    have hbasic : ∀ jC : Fin (t + 1),
        F p ∈ (AffineSpace (ULift.{0} (Fin c.pair.dimension)) S).basicOpen
          (AffineSpace.coord S (lc.symm (ULift.up (0 : Fin 1), ULift.up jC))) ↔
        p ∈ (AffineSpace (ULift.{0} (Fin a.pair.dimension)) S).basicOpen
          (vec (lc.symm (ULift.up (0 : Fin 1), ULift.up jC))) := by
      intro jC
      have h1 : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up jC)) =
          F.appTop (AffineSpace.coord S
            (lc.symm (ULift.up (0 : Fin 1), ULift.up jC))) :=
        (AffineSpace.homOfVector_appTop_coord _ _ _).symm
      rw [h1, ← Scheme.preimage_basicOpen_top F
        (AffineSpace.coord S (lc.symm (ULift.up (0 : Fin 1), ULift.up jC)))]
      rfl
    constructor
    · rintro ⟨j, hj⟩
      let jC : Fin (t + 1) := ⟨j.val, by omega⟩
      refine ⟨jC, (hbasic jC).mpr ?_⟩
      have hsub : (⟨jC.val, j.isLt⟩ : Fin (s + 1)) = j := Fin.ext rfl
      have hvec : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up jC)) =
          AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1), ULift.up j)) := by
        dsimp only [vec]
        simp only [Equiv.apply_symm_apply, ULift.down_up]
        rw [dif_pos (show jC.val < s + 1 from j.isLt), hsub]
      rw [hvec]
      exact hj
    · rintro ⟨jC, hjC⟩
      have hpvec := (hbasic jC).mp hjC
      by_cases h : jC.val < s + 1
      · refine ⟨⟨jC.val, h⟩, ?_⟩
        have hvec : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up jC)) =
            AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
              ULift.up (⟨jC.val, h⟩ : Fin (s + 1)))) := by
          dsimp only [vec]
          simp only [Equiv.apply_symm_apply, ULift.down_up]
          rw [dif_pos h]
        rwa [hvec] at hpvec
      · have hvec : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up jC)) = 0 := by
          dsimp only [vec]
          simp only [Equiv.apply_symm_apply, ULift.down_up]
          rw [dif_neg h]
        rw [hvec] at hpvec
        simp [Scheme.basicOpen_zero] at hpvec
  have hRangeEq : Set.range εA.left = Set.range (pullback.fst F εC.left) := by
    ext p
    rw [AlgebraicGeometry.IsOpenImmersion.range_pullbackFst εC.left F]
    have hmem : p ∈ F ⁻¹ᵁ εC.left.opensRange ↔ F p ∈ Set.range εC.left := by
      rw [← Scheme.Hom.coe_opensRange εC.left]
      rfl
    exact (hPre p).trans hmem.symm
  have hrange_sub : Set.range (εA.left ≫ F) ⊆ Set.range εC.left := by
    rintro y ⟨x, rfl⟩
    exact (hPre (εA.left x)).mp ⟨x, rfl⟩
  let lifted : a.pair.torsorObject.E.left ⟶ c.pair.torsorObject.E.left :=
    IsOpenImmersion.lift εC.left (εA.left ≫ F) hrange_sub
  have hlifted_fac : lifted ≫ εC.left = εA.left ≫ F :=
    IsOpenImmersion.lift_fac _ _ _
  let i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E :=
    Over.homMk lifted (by
      calc
        lifted ≫ (c.pair.torsorObject.E).hom
            = lifted ≫ (εC.left ≫ Vc.hom) := by rw [← εC.w]
        _ = (lifted ≫ εC.left) ≫ Vc.hom := by rw [Category.assoc]
        _ = (εA.left ≫ F) ≫ Vc.hom := by rw [hlifted_fac]
        _ = εA.left ≫ (F ≫ Vc.hom) := by rw [Category.assoc]
        _ = εA.left ≫ Va.hom := by rw [show F ≫ Vc.hom = Va.hom from hF_over]
        _ = (a.pair.torsorObject.E).hom := by rw [εA.w])
  have hi_closed : AlgebraicGeometry.IsClosedImmersion i.left := by
    let P := Limits.pullback F εC.left
    let e := AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq εA.left
      (pullback.fst F εC.left) hRangeEq
    let phi : a.pair.torsorObject.E.left ⟶ P :=
      pullback.lift εA.left lifted hlifted_fac.symm
    have hphi_fst : phi ≫ pullback.fst F εC.left = εA.left :=
      pullback.lift_fst _ _ _
    have hphi_snd : phi ≫ pullback.snd F εC.left = lifted :=
      pullback.lift_snd _ _ _
    have hphi_e : phi = e.hom := by
      apply (cancel_mono (pullback.fst F εC.left)).mp
      rw [hphi_fst, AlgebraicGeometry.IsOpenImmersion.isoOfRangeEq_hom_fac]
    have hlifted_eq : lifted = e.hom ≫ pullback.snd F εC.left := by
      rw [← hphi_snd, hphi_e]
    change AlgebraicGeometry.IsClosedImmersion lifted
    rw [hlifted_eq]
    exact AlgebraicGeometry.IsClosedImmersion.comp e.hom (pullback.snd F εC.left)
  let uA : Γ(((GTor(1)).X ⊗ Va).left, ⊤) :=
    (charUnit (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
      (Finsupp.single (ULift.up (0 : Fin 1)) 1)
      (CartesianMonoidalCategory.fst (GTor(1)).X Va)).val
  have hcoord_action_A : ∀ k : ULift.{0} (Fin a.pair.dimension),
      γ[(GTor(1)).X, Va].left.appTop (AffineSpace.coord S k) =
        uA * (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
          (AffineSpace.coord S k) := by
    intro k
    have hsm := HodgeAtoms.Stack.smul_coordinate_of_affine
      (K := ℂ) (σ := ULift.{0} (Fin 1)) (i := ULift.up (0 : Fin 1))
      (V := Va) (x := AffineSpace.coord S k)
      (hact := by
        intro R _ _ g w
        exact dataA.1 R g w k)
      (g := CartesianMonoidalCategory.fst (GTor(1)).X Va)
      (v := CartesianMonoidalCategory.snd (GTor(1)).X Va)
    simpa [uA, CategoryTheory.CartesianMonoidalCategory.lift_fst_snd] using hsm
  have hcoord_action_C : ∀ k : ULift.{0} (Fin c.pair.dimension),
      γ[(GTor(1)).X, Vc].left.appTop (AffineSpace.coord S k) =
        (charUnit (splitTorusOverSpecIso ℂ (ULift.{0} (Fin 1))).symm
          (Finsupp.single (ULift.up (0 : Fin 1)) 1)
          (CartesianMonoidalCategory.fst (GTor(1)).X Vc)).val *
        (CartesianMonoidalCategory.snd (GTor(1)).X Vc).left.appTop
          (AffineSpace.coord S k) := by
    intro k
    have hsm := HodgeAtoms.Stack.smul_coordinate_of_affine
      (K := ℂ) (σ := ULift.{0} (Fin 1)) (i := ULift.up (0 : Fin 1))
      (V := Vc) (x := AffineSpace.coord S k)
      (hact := by
        intro R _ _ g w
        exact dataC.1 R g w k)
      (g := CartesianMonoidalCategory.fst (GTor(1)).X Vc)
      (v := CartesianMonoidalCategory.snd (GTor(1)).X Vc)
    simpa [CategoryTheory.CartesianMonoidalCategory.lift_fst_snd] using hsm
  have hF_equiv : γ[(GTor(1)).X, Va] ≫ Fov =
      ((GTor(1)).X ◁ Fov) ≫ γ[(GTor(1)).X, Vc] := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (Over.w (γ[(GTor(1)).X, Va] ≫ Fov)).trans
        (Over.w (((GTor(1)).X ◁ Fov) ≫ γ[(GTor(1)).X, Vc])).symm
    · intro k
      have hlhs : (γ[(GTor(1)).X, Va] ≫ Fov).left.appTop (AffineSpace.coord S k) =
          if h : ((lc k).2.down).val < s + 1 then
            uA * (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
              (AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
                ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))))
          else 0 := by
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        change γ[(GTor(1)).X, Va].left.appTop (F.appTop (AffineSpace.coord S k)) = _
        rw [show F.appTop (AffineSpace.coord S k) = vec k from
          AffineSpace.homOfVector_appTop_coord _ _ k]
        by_cases h : ((lc k).2.down).val < s + 1
        · have hvec : vec k = AffineSpace.coord S
              (la.symm (ULift.up (0 : Fin 1),
                ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))) := by
            dsimp only [vec]
            rw [dif_pos h]
          rw [hvec, hcoord_action_A, dif_pos h]
        · have hvec : vec k = 0 := by
            dsimp only [vec]
            rw [dif_neg h]
          rw [hvec, dif_neg h]
          change (Scheme.Hom.appTop (Over.Hom.left
            γ[(GTor(1)).X, Va])).hom 0 = 0
          exact map_zero _
      have hRHS : (((GTor(1)).X ◁ Fov) ≫ γ[(GTor(1)).X, Vc]).left.appTop
          (AffineSpace.coord S k) =
          uA * (if h : ((lc k).2.down).val < s + 1 then
            (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
              (AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
                ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))))
          else 0) := by
        have hw : ((GTor(1)).X ◁ Fov) =
            CartesianMonoidalCategory.lift
              (CartesianMonoidalCategory.fst (GTor(1)).X Va)
              (CartesianMonoidalCategory.snd (GTor(1)).X Va ≫ Fov) := by
          have h := CategoryTheory.CartesianMonoidalCategory.lift_whiskerLeft
            (CartesianMonoidalCategory.fst (GTor(1)).X Va)
            (CartesianMonoidalCategory.snd (GTor(1)).X Va) Fov
          rw [CategoryTheory.CartesianMonoidalCategory.lift_fst_snd] at h
          simpa using h
        rw [hw]
        have hsmC := HodgeAtoms.Stack.smul_coordinate_of_affine
          (K := ℂ) (σ := ULift.{0} (Fin 1)) (i := ULift.up (0 : Fin 1))
          (V := Vc) (x := AffineSpace.coord S k)
          (hact := by
            intro R _ _ g w
            exact dataC.1 R g w k)
          (g := CartesianMonoidalCategory.fst (GTor(1)).X Va)
          (v := CartesianMonoidalCategory.snd (GTor(1)).X Va ≫ Fov)
        rw [hsmC]
        congr 1
        rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        change (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
          (F.appTop (AffineSpace.coord S k)) = _
        rw [show F.appTop (AffineSpace.coord S k) = vec k from
          AffineSpace.homOfVector_appTop_coord _ _ k]
        by_cases h : ((lc k).2.down).val < s + 1
        · have hvec : vec k = AffineSpace.coord S
              (la.symm (ULift.up (0 : Fin 1),
                ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))) := by
            dsimp only [vec]
            rw [dif_pos h]
          rw [hvec, dif_pos h]
        · have hvec : vec k = 0 := by
            dsimp only [vec]
            rw [dif_neg h]
          rw [hvec, dif_neg h]
          change (Scheme.Hom.appTop (Over.Hom.left
            (CartesianMonoidalCategory.snd (GTor(1)).X Va))).hom 0 = 0
          exact map_zero _
      calc
        (γ[(GTor(1)).X, Va] ≫ Fov).left.appTop (AffineSpace.coord S k)
            = (if h : ((lc k).2.down).val < s + 1 then
                uA * (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
                  (AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
                    ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))))
              else 0) := hlhs
        _ = uA * (if h : ((lc k).2.down).val < s + 1 then
                (CartesianMonoidalCategory.snd (GTor(1)).X Va).left.appTop
                  (AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
                    ULift.up (⟨((lc k).2.down).val, h⟩ : Fin (s + 1)))))
              else 0) := by
              by_cases h : ((lc k).2.down).val < s + 1
              · rw [dif_pos h, dif_pos h]
              · rw [dif_neg h, dif_neg h, mul_zero]
        _ = (((GTor(1)).X ◁ Fov) ≫ γ[(GTor(1)).X, Vc]).left.appTop
              (AffineSpace.coord S k) := hRHS.symm
  have heqA : γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ εA =
      ((GTor(1)).X ◁ εA) ≫ γ[(GTor(1)).X, Va] := by
    simpa [εA] using a.pair.openTorsor.isEquivariant.smul_hom
  have heqC : γ[(GTor(1)).X, c.pair.torsorObject.E] ≫ εC =
      ((GTor(1)).X ◁ εC) ≫ γ[(GTor(1)).X, Vc] := by
    simpa [εC] using c.pair.openTorsor.isEquivariant.smul_hom
  have hi_eps : i ≫ εC = εA ≫ Fov := by
    apply Over.OverMorphism.ext
    rw [Over.comp_left, Over.comp_left]
    exact hlifted_fac
  have hi_equiv : γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ i =
      ((GTor(1)).X ◁ i) ≫ γ[(GTor(1)).X, c.pair.torsorObject.E] := by
    have hcomp_eq : (γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ i) ≫ εC =
        (((GTor(1)).X ◁ i) ≫ γ[(GTor(1)).X, c.pair.torsorObject.E]) ≫ εC := by
      calc
        (γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ i) ≫ εC
            = γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ (i ≫ εC) := by
              rw [Category.assoc]
        _ = γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ (εA ≫ Fov) := by rw [hi_eps]
        _ = (γ[(GTor(1)).X, a.pair.torsorObject.E] ≫ εA) ≫ Fov := by
              rw [Category.assoc]
        _ = (((GTor(1)).X ◁ εA) ≫ γ[(GTor(1)).X, Va]) ≫ Fov := by rw [heqA]
        _ = ((GTor(1)).X ◁ εA) ≫ (γ[(GTor(1)).X, Va] ≫ Fov) := by
              rw [Category.assoc]
        _ = ((GTor(1)).X ◁ εA) ≫
              (((GTor(1)).X ◁ Fov) ≫ γ[(GTor(1)).X, Vc]) := by rw [hF_equiv]
        _ = (((GTor(1)).X ◁ εA) ≫ ((GTor(1)).X ◁ Fov)) ≫
              γ[(GTor(1)).X, Vc] := by rw [Category.assoc]
        _ = ((GTor(1)).X ◁ (εA ≫ Fov)) ≫ γ[(GTor(1)).X, Vc] := by
              rw [CategoryTheory.MonoidalCategory.whiskerLeft_comp]
        _ = ((GTor(1)).X ◁ (i ≫ εC)) ≫ γ[(GTor(1)).X, Vc] := by rw [← hi_eps]
        _ = (((GTor(1)).X ◁ i) ≫ ((GTor(1)).X ◁ εC)) ≫
              γ[(GTor(1)).X, Vc] := by
              rw [CategoryTheory.MonoidalCategory.whiskerLeft_comp]
        _ = ((GTor(1)).X ◁ i) ≫
              (((GTor(1)).X ◁ εC) ≫ γ[(GTor(1)).X, Vc]) := by
              rw [Category.assoc]
        _ = ((GTor(1)).X ◁ i) ≫
              (γ[(GTor(1)).X, c.pair.torsorObject.E] ≫ εC) := by rw [← heqC]
        _ = (((GTor(1)).X ◁ i) ≫ γ[(GTor(1)).X, c.pair.torsorObject.E]) ≫ εC := by
              rw [Category.assoc]
    apply Over.OverMorphism.ext
    apply (cancel_mono εC.left).mp
    have h := congrArg Over.Hom.left hcomp_eq
    simpa only [Over.comp_left] using h
  have hi_coord : ∀ (u : ComplexPoint a.pair.torsorObject.E) (j : Fin (t + 1)),
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
          (((u ≫ i) ≫ c.pair.openTorsor.eps).left.appTop
            (AffineSpace.coord S (lc.symm (⟨0⟩, ⟨j⟩)))) =
        if h : j.val < s + 1 then
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom
            ((u ≫ a.pair.openTorsor.eps).left.appTop
              (AffineSpace.coord S (la.symm (⟨0⟩, ⟨⟨j.val, h⟩⟩))))
        else 0 := by
    intro u j
    have hmap : (u ≫ i) ≫ c.pair.openTorsor.eps =
        (u ≫ a.pair.openTorsor.eps) ≫ Fov := by
      change (u ≫ i) ≫ εC = (u ≫ εA) ≫ Fov
      rw [Category.assoc, hi_eps, ← Category.assoc]
    rw [show (u ≫ i) ≫ c.pair.openTorsor.eps =
        (u ≫ a.pair.openTorsor.eps) ≫ Fov from hmap]
    have hleft : ((((u ≫ a.pair.openTorsor.eps) ≫ Fov).left).appTop
        (AffineSpace.coord S (lc.symm (⟨0⟩, ⟨j⟩)))) =
        ((u ≫ a.pair.openTorsor.eps).left).appTop
          (vec (lc.symm (ULift.up (0 : Fin 1), ULift.up j))) := by
      rw [Over.comp_left, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      change ((u ≫ a.pair.openTorsor.eps).left).appTop
        (F.appTop (AffineSpace.coord S (lc.symm (ULift.up (0 : Fin 1), ULift.up j)))) = _
      rw [show F.appTop (AffineSpace.coord S
            (lc.symm (ULift.up (0 : Fin 1), ULift.up j))) =
          vec (lc.symm (ULift.up (0 : Fin 1), ULift.up j)) from
        AffineSpace.homOfVector_appTop_coord _ _ _]
    rw [hleft]
    by_cases h : j.val < s + 1
    · have hvec : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up j)) =
          AffineSpace.coord S (la.symm (ULift.up (0 : Fin 1),
            ULift.up (⟨j.val, h⟩ : Fin (s + 1)))) := by
        dsimp only [vec]
        simp only [Equiv.apply_symm_apply, ULift.down_up]
        rw [dif_pos h]
      rw [hvec, dif_pos h]
    · have hvec : vec (lc.symm (ULift.up (0 : Fin 1), ULift.up j)) = 0 := by
        dsimp only [vec]
        simp only [Equiv.apply_symm_apply, ULift.down_up]
        rw [dif_neg h]
      rw [hvec, dif_neg h]
      simp
  refine ⟨i, hi_closed, hi_equiv, hi_coord⟩

end HodgeAtoms.Stack
