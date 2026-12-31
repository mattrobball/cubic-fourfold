module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.stage
public import HodgeAtoms.Nodes.«def».iritani.trivial_torus_borel_rational_coordinates.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth
import HodgeAtoms.Nodes.«def».iritani.master_normal_grothendieck_chern_public.ordinaryCohomologyPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.weight_one_chern_class.api
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.cup_power.api.singularCohomologyCupPower_succ
public import TauCeti.AlgebraicTopology.Cohomology.Cup.Ring

public noncomputable section

open CategoryTheory MonoidalCategory

namespace HodgeAtoms

/-- Complex singular cohomology in degree `d`, as a type. -/
abbrev stageCoh (X : TopCat) (d : ℕ) : Type :=
  ↥(X.singularCohomology (𝟙_ (ModuleCat ℂ)) ℂ (𝟙_ (ModuleCat ℂ)) d)

theorem weightPower_eq_cupPower (n j : ℕ) :
    Nat.rec
      (((TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCochainComplex
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ)).homologyπ 0
        ((TopCat.of (TauCeti.ComplexProjectiveSpace n)).constSingularCocycle ℂ
          (𝟙 (ModuleCat.of ℂ ℂ))))
      (fun m previous => (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup ℂ
        (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * m) 2 (2 * (m + 1))
        (by omega) previous (weightOneChernClass n)) j =
      (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
        (weightOneChernClass n)).1 j := by
  induction j with
  | zero => exact (singularCohomologyCupPower _ _).2.1.symm
  | succ j ih =>
    rw [singularCohomologyCupPower_succ]
    exact congrArg (fun z => (TopCat.of (TauCeti.ComplexProjectiveSpace n)).singularCup ℂ
      (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom (2 * j) 2 (2 * (j + 1))
      (by omega) z (weightOneChernClass n)) ih

theorem cupPower_map {X Y : TopCat} (f : X ⟶ Y)
    (P : stageCoh Y 2) (j : ℕ) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f (2 * j)).hom
        ((singularCohomologyCupPower Y (K := ℂ) P).1 j) =
      (singularCohomologyCupPower X (K := ℂ)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f 2).hom P)).1 j := by
  induction j with
  | zero =>
    rw [(singularCohomologyCupPower Y (K := ℂ) P).2.1,
      (singularCohomologyCupPower X (K := ℂ) _).2.1]
    exact TopCat.singularCohomologyMap_homologyπ_constSingularCocycle f ℂ (𝟙 _)
  | succ j ih =>
    rw [singularCohomologyCupPower_succ, singularCohomologyCupPower_succ]
    exact (TopCat.singularCup_naturality f ℂ (λ_ _).inv (λ_ _).hom (2 * j) 2
        (2 * (j + 1)) (by omega) ((singularCohomologyCupPower Y (K := ℂ) P).1 j) P).symm.trans
      (congrArg₂ (fun a b => X.singularCup ℂ (λ_ _).inv (λ_ _).hom (2 * j) 2
        (2 * (j + 1)) (by omega) a b) ih rfl)

theorem weightOneChernClass_cupPower_eq_zero {n j : ℕ} (hj : n < j) :
    (singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
      (weightOneChernClass n)).1 j = 0 := by
  have h0 := TauCeti.ComplexProjectiveSpace.isZero_singularCohomology_of_lt (n := n)
    (m := 2 * j) (ModuleCat.of ℂ ℂ) (ModuleCat.of ℂ ℂ) (by omega)
  have := ModuleCat.subsingleton_of_isZero h0
  exact Subsingleton.elim _ 0

theorem weightOneChernClass_cpIncl {n m : ℕ} (h : n ≤ m) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (cpIncl h)) 2).hom
        (weightOneChernClass m) =
      weightOneChernClass n := by
  induction m, h using Nat.le_induction with
  | base =>
    rw [cpIncl_refl]
    simp
  | succ m h ih =>
    rw [cpIncl_succ]
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ)
        ((TopCat.ofHom (cpIncl h)) ≫ (TopCat.ofHom
          (TauCeti.ComplexProjectiveSpace.inclusion m))) 2).hom
        (weightOneChernClass (m + 1)) = _
    rw [TopCat.singularCohomologyMap_comp]
    change (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (cpIncl h)) 2).hom
      ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom
          (TauCeti.ComplexProjectiveSpace.inclusion m)) 2).hom
        (weightOneChernClass (m + 1))) = _
    rw [weightOneChernClass_pullback_succ, ih]

theorem of_mul_three_component {X : TopCat} {d1 d2 d3 k : ℕ} (h : d1 + d2 + d3 = k)
    (x : stageCoh X d1) (y : stageCoh X d2) (z : stageCoh X d3) :
    ((DirectSum.of (fun t => stageCoh X t) d1 x *
        DirectSum.of (fun t => stageCoh X t) d2 y) *
      DirectSum.of (fun t => stageCoh X t) d3 z) k =
    X.singularCup ℂ (λ_ _).inv (λ_ _).hom (d1 + d2) d3 k (by omega)
      (X.singularCup ℂ (λ_ _).inv (λ_ _).hom d1 d2 (d1 + d2) (by omega) x y) z := by
  subst h
  change ((DirectSum.of (fun t => stageCoh X t) d1 x *
        DirectSum.of (fun t => stageCoh X t) d2 y) *
      DirectSum.of (fun t => stageCoh X t) d3 z) (d1 + d2 + d3) =
    X.singularCup ℂ (λ_ _).inv (λ_ _).hom (d1 + d2) d3 (d1 + d2 + d3) rfl
      (X.singularCup ℂ (λ_ _).inv (λ_ _).hom d1 d2 (d1 + d2) rfl x y) z
  rw [show ((DirectSum.of (fun t => stageCoh X t) d1 x *
        DirectSum.of (fun t => stageCoh X t) d2 y) *
      DirectSum.of (fun t => stageCoh X t) d3 z) =
    DirectSum.of (fun t => stageCoh X t) (d1 + d2 + d3)
      (X.singularCup ℂ (λ_ _).inv (λ_ _).hom (d1 + d2) d3 (d1 + d2 + d3) rfl
        (X.singularCup ℂ (λ_ _).inv (λ_ _).hom d1 d2 (d1 + d2) rfl x y) z) from
    (congrArg (· * DirectSum.of (fun t => stageCoh X t) d3 z)
      (TopCat.of_mul_of_singularCohomology (k := ℂ) X x y)).trans
      (TopCat.of_mul_of_singularCohomology (k := ℂ) X _ _)]
  exact DirectSum.of_eq_same _ _

theorem cast_singularCohomologyMap {X Y : TopCat} (f : X ⟶ Y) {s t : ℕ} (h : s = t)
    (x : stageCoh Y s) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f t).hom (cast (congrArg (fun u => stageCoh Y u) h) x) =
      cast (congrArg (fun u => stageCoh X u) h)
        ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f s).hom x) := by
  subst h; rfl

/-- The finite projective-space Künneth equivalence, restated with `stageCoh` as the
cohomology type and with cup powers of the weight-one class. -/
theorem finiteKunneth_stageCoh (n k' : ℕ) (Z : Type) [TopologicalSpace Z] :
    ∃ E : DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k'}
        (fun j => stageCoh (TopCat.of Z) (k' - 2 * j.1)) ≃ₗ[ℂ]
        stageCoh (TopCat.of (TauCeti.ComplexProjectiveSpace n × Z)) k',
      ∀ (j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k'}) (a : stageCoh (TopCat.of Z) (k' - 2 * j.1)),
        E (DirectSum.of _ j a) =
          (TopCat.of (TauCeti.ComplexProjectiveSpace n × Z)).singularCup ℂ
            (λ_ _).inv (λ_ _).hom (k' - 2 * j.1) (2 * j.1) k' (by omega)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨Prod.snd, continuous_snd⟩)
              (k' - 2 * j.1)).hom a)
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom ⟨Prod.fst, continuous_fst⟩)
              (2 * j.1)).hom
              ((singularCohomologyCupPower (TopCat.of (TauCeti.ComplexProjectiveSpace n))
                (K := ℂ) (weightOneChernClass n)).1 j.1)) := by
  obtain ⟨E, hE⟩ := finiteProjectiveCohomologyKunneth n k' Z
  refine ⟨E, fun j a => ?_⟩
  rw [← weightPower_eq_cupPower]
  exact hE j a

/-- Two nested cup products whose middle degree is written as a sum or as the
summed value agree. -/
theorem singularCup_two_cast {X : TopCat} {d1 d2 d3 m t : ℕ} (h : d1 + d2 = m)
    (ht : m + d3 = t) (α : stageCoh X d1) (β : stageCoh X d2) (γ : stageCoh X d3) :
    X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom m d3 t
        (by omega)
        (X.singularCup ℂ (λ_ (ModuleCat.of ℂ ℂ)).inv (λ_ (ModuleCat.of ℂ ℂ)).hom d1 d2 m h
          α β) γ =
      X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom (d1 + d2) d3 t
        (by omega)
        (X.singularCup ℂ (λ_ (𝟙_ (ModuleCat ℂ))).inv (λ_ (𝟙_ (ModuleCat ℂ))).hom d1 d2 (d1 + d2)
          rfl α β) γ := by
  subst h
  subst ht
  rfl

variable (Y : Type) [TopologicalSpace Y] [MulAction (Bool → ℂˣ) Y]
  (htrivial : ∀ (t : Bool → ℂˣ) (y : Y), t • y = y)

/-- The stage Künneth decomposition: degree-`k` cohomology of the rank-two
finite Borel model is the direct sum over exponent pairs. -/
theorem stageKunneth_exists (n k : ℕ) :
    ∃ E : DirectSum (stageIndex n k)
        (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) ≃ₗ[ℂ]
        stageCoh (torusBorelApproximation Bool Y n) k,
      ∀ (p : stageIndex n k) (a : stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)),
        E (DirectSum.of _ p a) =
          ((DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
              (k - 2 * p.1.1 - 2 * p.1.2)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) _).hom a) *
            DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
              (2 * p.1.2)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y false n)) _).hom
                ((singularCohomologyCupPower
                  (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
                  (weightOneChernClass n)).1 p.1.2))) *
            DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
              (2 * p.1.1)
              ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
                (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y true n)) _).hom
                ((singularCohomologyCupPower
                  (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
                  (weightOneChernClass n)).1 p.1.1))) k := by
  choose E1 hE1 using fun k' => finiteKunneth_stageCoh n k' Y
  obtain ⟨E2, hE2⟩ := finiteKunneth_stageCoh n k (TauCeti.ComplexProjectiveSpace n × Y)
  have hmapcomp : ∀ {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z) (s : ℕ)
      (x : stageCoh Z s),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f s).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) g s).hom x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (f ≫ g) s).hom x := by
    intro X Y Z f g s x
    have h := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f g s) x
    simp only [ModuleCat.comp_apply] at h
    exact h.symm
  have hΦp2 : ((stageIso Y htrivial n).hom ≫ TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) ≫
        TopCat.ofHom ⟨Prod.snd, continuous_snd⟩ = stageProjY Y htrivial n := by
    ext z
    exact congrArg (fun w => w.2.2) (stageIso_hom_apply Y htrivial n z)
  have hΦp1 : ((stageIso Y htrivial n).hom ≫ TopCat.ofHom ⟨Prod.snd, continuous_snd⟩) ≫
        TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ =
      TopCat.ofHom (stageProjCP Y false n) := by
    ext z
    exact congrArg (fun w => w.2.1) (stageIso_hom_apply Y htrivial n z)
  have hΦP1 : (stageIso Y htrivial n).hom ≫ TopCat.ofHom ⟨Prod.fst, continuous_fst⟩ =
      TopCat.ofHom (stageProjCP Y true n) := by
    ext z
    exact congrArg Prod.fst (stageIso_hom_apply Y htrivial n z)
  obtain ⟨σ, hσ⟩ := stageIndexDirectSumEquiv (M := fun d => stageCoh (TopCat.of Y) d) n k
  set μ : DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
        (fun i => DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}
          (fun j => stageCoh (TopCat.of Y) (k - 2 * i.1 - 2 * j.1))) ≃ₗ[ℂ]
      DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
        (fun i => stageCoh (TopCat.of (TauCeti.ComplexProjectiveSpace n × Y))
          (k - 2 * i.1)) :=
    DirectSum.congrLinearEquiv (fun i => E1 (k - 2 * i.1)) with hμdef
  have hμof : ∀ (i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k})
      (z : DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * i.1}
        (fun j => stageCoh (TopCat.of Y) (k - 2 * i.1 - 2 * j.1))),
      μ (DirectSum.of _ i z) = DirectSum.of _ i (E1 (k - 2 * i.1) z) := by
    intro i z
    rw [hμdef, DirectSum.coe_congrLinearEquiv]
    exact DirectSum.lmap_of _ _ _
  have hΦbij : Function.Bijective
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (stageIso Y htrivial n).hom k).hom :=
    ConcreteCategory.bijective_of_isIso _
  set L0 : DirectSum (stageIndex n k)
        (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) →ₗ[ℂ]
      stageCoh (torusBorelApproximation Bool Y n) k :=
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (stageIso Y htrivial n).hom k).hom.comp
      (E2.toLinearMap.comp (μ.toLinearMap.comp σ.toLinearMap)) with hL0Def
  refine ⟨LinearEquiv.ofBijective L0 ?_, fun p a => ?_⟩
  · rw [hL0Def]
    exact hΦbij.comp (E2.bijective.comp (μ.bijective.comp σ.bijective))
  · set ha1 : DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * p.1.1}
        (fun j => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * j.1)) :=
      DirectSum.of (fun j : {j : ℕ // j ≤ n ∧ 2 * j ≤ k - 2 * p.1.1} =>
        stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * j.1))
        ⟨p.1.2, p.2.2.1, by have := p.2.2; omega⟩ a with hha1
    set ha2 : DirectSum {j : ℕ // j ≤ n ∧ 2 * j ≤ k}
        (fun i => stageCoh (TopCat.of (TauCeti.ComplexProjectiveSpace n × Y))
          (k - 2 * i.1)) :=
      DirectSum.of (fun i : {j : ℕ // j ≤ n ∧ 2 * j ≤ k} =>
        stageCoh (TopCat.of (TauCeti.ComplexProjectiveSpace n × Y)) (k - 2 * i.1))
        ⟨p.1.1, p.2.1, by have := p.2.2; omega⟩ (E1 (k - 2 * p.1.1) ha1)
      with hha2
    have hLapply : L0 (DirectSum.of _ p a) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageIso Y htrivial n).hom k).hom
          (E2 ha2) := by
      rw [hL0Def]
      simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hσ, hμof, hha2, hha1]
    rw [LinearEquiv.ofBijective_apply, hLapply, hha2, hE2, hha1, hE1,
      of_mul_three_component (show (k - 2 * p.1.1 - 2 * p.1.2) + 2 * p.1.2 +
          2 * p.1.1 = k by have := p.2.2; omega),
      ← TopCat.singularCup_naturality, hmapcomp, ← TopCat.singularCup_naturality,
      hmapcomp, hΦp2, hmapcomp, hΦp1, hmapcomp, hΦP1]
    rw [singularCup_two_cast (show (k - 2 * p.1.1 - 2 * p.1.2) + 2 * p.1.2 = k - 2 * p.1.1 by
        have := p.2.2; omega)
      (show (k - 2 * p.1.1) + 2 * p.1.1 = k by have := p.2.2; omega)]

/-- The chosen stage Künneth equivalence. -/
def stageKunnethEquiv (n k : ℕ) :
    DirectSum (stageIndex n k)
        (fun p => stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) ≃ₗ[ℂ]
        stageCoh (torusBorelApproximation Bool Y n) k :=
  (stageKunneth_exists Y htrivial n k).choose

theorem stageKunnethEquiv_of (n k : ℕ) (p : stageIndex n k)
    (a : stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) :
    stageKunnethEquiv Y htrivial n k (DirectSum.of _ p a) =
      ((DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
          (k - 2 * p.1.1 - 2 * p.1.2)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) _).hom a) *
        DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
          (2 * p.1.2)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y false n)) _).hom
            ((singularCohomologyCupPower
              (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
              (weightOneChernClass n)).1 p.1.2))) *
        DirectSum.of (fun t => stageCoh (torusBorelApproximation Bool Y n) t)
          (2 * p.1.1)
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y true n)) _).hom
            ((singularCohomologyCupPower
              (TopCat.of (TauCeti.ComplexProjectiveSpace n)) (K := ℂ)
              (weightOneChernClass n)).1 p.1.1))) k :=
  (stageKunneth_exists Y htrivial n k).choose_spec p a

/-- Restriction of stage Künneth decompositions along inclusions truncates
exponent pairs. -/
theorem stageKunnethEquiv_incl_pullback {n m : ℕ} (h : n ≤ m) (k : ℕ)
    (p : stageIndex m k)
    (a : stageCoh (TopCat.of Y) (k - 2 * p.1.1 - 2 * p.1.2)) :
    (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y h) k).hom
        (stageKunnethEquiv Y htrivial m k (DirectSum.of _ p a)) =
      if hpn : p.1.1 ≤ n ∧ p.1.2 ≤ n then
        stageKunnethEquiv Y htrivial n k
          (DirectSum.of (fun q : stageIndex n k =>
            stageCoh (TopCat.of Y) (k - 2 * q.1.1 - 2 * q.1.2))
            ⟨p.1, hpn.1, hpn.2, p.2.2.2⟩ a)
      else 0 := by
  have hcomp : ∀ {X Y Z : TopCat} (f : X ⟶ Y) (g : Y ⟶ Z) (s : ℕ)
      (x : stageCoh Z s),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) f s).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) g s).hom x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (f ≫ g) s).hom x := by
    intro X Y Z f g s x
    have hh := ConcreteCategory.congr_hom
      (TopCat.singularCohomologyMap_comp (R := ModuleCat.of ℂ ℂ) (k := ℂ)
        (M := ModuleCat.of ℂ ℂ) f g s) x
    simp only [ModuleCat.comp_apply] at hh
    exact hh.symm
  have hY : ∀ (s : ℕ) (x : stageCoh (TopCat.of Y) s),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y h) s).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial m) s).hom x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (stageProjY Y htrivial n) s).hom x := by
    intro s x
    rw [hcomp, stageProjY_comp_inclusion]
  have hCP : ∀ (i : Bool) (s : ℕ)
      (x : stageCoh (TopCat.of (TauCeti.ComplexProjectiveSpace m)) s),
      (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y h) s).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i m)) s).hom x) =
        (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) s).hom
          ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (cpIncl h)) s).hom x) := by
    intro i s x
    have hci : torusBorelInclusion Bool Y h ≫ TopCat.ofHom (stageProjCP Y i m) =
        TopCat.ofHom (stageProjCP Y i n) ≫ TopCat.ofHom (cpIncl h) := by
      ext z
      show stageProjCP Y i m ((torusBorelInclusion Bool Y h).hom z) =
        cpIncl h (stageProjCP Y i n z)
      exact ContinuousMap.congr_fun (stageProjCP_comp_inclusion Y i h) z
    calc (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (torusBorelInclusion Bool Y h) s).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i m)) s).hom x) =
          (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (torusBorelInclusion Bool Y h ≫ TopCat.ofHom (stageProjCP Y i m)) s).hom x :=
        hcomp _ _ _ _
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ)
            (TopCat.ofHom (stageProjCP Y i n) ≫ TopCat.ofHom (cpIncl h)) s).hom x :=
        congrArg (fun g => (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
          (M := ModuleCat.of ℂ ℂ) g s).hom x) hci
      _ = (TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
            (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (stageProjCP Y i n)) s).hom
            ((TopCat.singularCohomologyMap (R := ModuleCat.of ℂ ℂ) (k := ℂ)
              (M := ModuleCat.of ℂ ℂ) (TopCat.ofHom (cpIncl h)) s).hom x) :=
        (hcomp _ _ _ _).symm
  rw [stageKunnethEquiv_of,
    of_mul_three_component (show (k - 2 * p.1.1 - 2 * p.1.2) + 2 * p.1.2 +
        2 * p.1.1 = k by have := p.2.2; omega),
    ← TopCat.singularCup_naturality, ← TopCat.singularCup_naturality,
    hY, hCP true, hCP false, cupPower_map (TopCat.ofHom (cpIncl h)),
    cupPower_map (TopCat.ofHom (cpIncl h)), weightOneChernClass_cpIncl]
  by_cases hpn : p.1.1 ≤ n ∧ p.1.2 ≤ n
  · rw [dif_pos hpn, stageKunnethEquiv_of,
      of_mul_three_component (show (k - 2 * p.1.1 - 2 * p.1.2) + 2 * p.1.2 +
          2 * p.1.1 = k by have := p.2.2; omega)]
  · rw [dif_neg hpn]
    by_cases h2 : n < p.1.2
    · simp only [weightOneChernClass_cupPower_eq_zero h2, map_zero, LinearMap.zero_apply]
    · have h1 : n < p.1.1 := by
        have hh := p.2.2
        omega
      simp only [weightOneChernClass_cupPower_eq_zero h1, map_zero, LinearMap.zero_apply]

end HodgeAtoms
