module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_step1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_pole_chart_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_factN_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_expansion_uniqueness_ratio_affine
import StacksFrontier.AlgebraicGeometry.Divisors.FittingIdeals.Basic
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierWeilDivisor
import StacksFrontier.AlgebraicGeometry.Groupoids.IdealSheafComap
import StacksFrontier.AlgebraicGeometry.GroupScheme.OverField.ReducedOfStalkUnit
import StacksFrontier.AlgebraicGeometry.Spaces.GeometricEvaluationSections
import TauCeti.AlgebraicGeometry.IdealSheaf.Affine
import TauCeti.AlgebraicGeometry.IdealSheaf.Stalk

public section

open CategoryTheory AlgebraicGeometry Limits Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Pullback of a function along a geometric point vanishes exactly outside the basic open of
the function. -/
theorem appLE_eq_zero_iff_notMem_basicOpen {X : Scheme.{u}} {W : X.Opens} (u : Γ(X, W))
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ X) (ha : ⊤ ≤ a ⁻¹ᵁ W) :
    a.appLE W ⊤ ha u = 0 ↔ a (IsLocalRing.closedPoint K) ∉ X.basicOpen u := by
  have hb : (Spec (.of K)).basicOpen (a.appLE W ⊤ ha u) =
      a ⁻¹ᵁ (X.basicOpen u) := by
    rw [Scheme.basicOpen_appLE]
    simp
  constructor
  · intro hzero hmem
    have hpre : a ⁻¹ᵁ (X.basicOpen u) = ⊤ := by
      apply le_antisymm le_top
      intro z _
      have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
      rw [hz]
      exact hmem
    rw [hzero, Scheme.basicOpen_zero, hpre] at hb
    have hmemBot : IsLocalRing.closedPoint K ∈ (⊥ : (Spec (.of K)).Opens) := by
      rw [hb]
      trivial
    exact hmemBot
  · intro hnot
    by_contra hne
    let ι : Γ(Spec (.of K), ⊤) ≃+* K :=
      CategoryTheory.Iso.commRingCatIsoToRingEquiv (Scheme.ΓSpecIso (.of K))
    have hKne : ι (a.appLE W ⊤ ha u) ≠ 0 := by
      intro h0
      apply hne
      have h1 : ι.symm (ι (a.appLE W ⊤ ha u)) = ι.symm 0 := congrArg ι.symm h0
      simpa using h1
    obtain ⟨u0, hu0⟩ := (isUnit_iff_ne_zero.mpr hKne : IsUnit (ι (a.appLE W ⊤ ha u)))
    have hval : (↑(Units.map ι.symm.toMonoidHom u0) : Γ(Spec (.of K), ⊤)) =
        a.appLE W ⊤ ha u := by
      change ι.symm (↑u0 : K) = a.appLE W ⊤ ha u
      rw [hu0]
      exact ι.symm_apply_apply _
    have hunit : IsUnit (a.appLE W ⊤ ha u) := ⟨_, hval⟩
    have htop : (Spec (.of K)).basicOpen (a.appLE W ⊤ ha u) = ⊤ :=
      Scheme.basicOpen_of_isUnit (Spec (.of K)) hunit
    rw [hb] at htop
    have hmem : IsLocalRing.closedPoint K ∈ a ⁻¹ᵁ (X.basicOpen u) := by
      rw [htop]
      trivial
    exact hnot hmem

/-- The pullbacks of reciprocal functions along a geometric point with image in both opens
multiply to one. -/
theorem appLE_mul_eq_one {X : Scheme.{u}} {D W : X.Opens} {f : Γ(X, D)} {u : Γ(X, W)}
    (huf : X.presheaf.map (homOfLE (inf_le_left : D ⊓ W ≤ D)).op f *
      X.presheaf.map (homOfLE (inf_le_right : D ⊓ W ≤ W)).op u = 1)
    {K : Type u} [Field K] (a : Spec (.of K) ⟶ X)
    (hD : ⊤ ≤ a ⁻¹ᵁ D) (hW : ⊤ ≤ a ⁻¹ᵁ W) :
    a.appLE D ⊤ hD f * a.appLE W ⊤ hW u = 1 := by
  have hI : ⊤ ≤ a ⁻¹ᵁ (D ⊓ W) := fun z _ =>
    ⟨hD (show z ∈ (⊤ : (Spec (.of K)).Opens) from trivial),
      hW (show z ∈ (⊤ : (Spec (.of K)).Opens) from trivial)⟩
  have h1 := congrArg (fun s => (a.appLE (D ⊓ W) ⊤ hI).hom s) huf
  rw [map_mul, map_one] at h1
  rw [appLE_functionRestrict a hI (inf_le_left : D ⊓ W ≤ D) f,
    appLE_functionRestrict a hI (inf_le_right : D ⊓ W ≤ W) u] at h1
  exact h1

/-- **A pole chart from the first marking.** For a forgotten-first-mark contraction of
genus-zero prestable maps, every point of the target has an affine neighbourhood over which
there exists a pole chart for the first marking. -/
theorem exists_poleData_of_isForgottenMarkFiberContraction
    {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ}
    {F : PrestableMap q (n + 1)} {G : PrestableMap q n}
    {r : F.curve.total ⟶ G.curve.total} {hr : r ≫ G.curve.toBase = F.curve.toBase}
    (hfib : IsForgottenMarkFiberContraction F G 0 r hr)
    (hF : Stack.GenusZero F.curve.toBase)
    (Um : F.curve.total.Opens)
    (hUm : ∀ x, x ∈ Um ↔ x ∉ Set.range (F.curve.marking 0))
    (y : G.curve.total) :
    ∃ A : G.curve.total.Opens, IsAffineOpen A ∧ y ∈ A ∧
      Nonempty (PoleData r (F.curve.marking 0) Um A) := by
  obtain ⟨σ, hσ, hbasis⟩ := exists_affine_basis_first_markingSection F.curve 0 hF
  obtain ⟨B, hB, hyB, b, hb0⟩ := hbasis (G.curve.toBase y)
  obtain ⟨A, hA, hyA, hAB'⟩ :=
    (Opens.isBasis_iff_nbhd.mp G.curve.total.isBasis_affineOpens)
      (show y ∈ G.curve.toBase ⁻¹ᵁ B from hyB)
  obtain ⟨W, uW, f0, hWP, huf, hSP, hbasic_u, hbasic_f, hregular⟩ :=
    exists_pole_chart_data F.curve 0 σ hσ B hB b hb0 hF Um hUm
  let P : F.curve.total.Opens := F.curve.toBase ⁻¹ᵁ B
  let D0 : F.curve.total.Opens := P ⊓ Um
  let X : F.curve.total.Opens := r ⁻¹ᵁ A
  have hXP : X ≤ P := by
    intro z hz
    show F.curve.toBase z ∈ B
    rw [← hr, Scheme.Hom.comp_apply]
    exact hAB' hz
  have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
  have : IsProper G.curve.toBase := G.curve.prestableFamily.toIsProper
  have : IsProper (r ≫ G.curve.toBase) := by rw [hr]; infer_instance
  have : IsProper r := IsProper.of_comp r G.curve.toBase
  let WA : F.curve.total.Opens := X ⊓ W
  let DA : F.curve.total.Opens := X ⊓ Um
  let uA : Γ(F.curve.total, WA) :=
    F.curve.total.presheaf.map (homOfLE (inf_le_right : X ⊓ W ≤ W)).op uW
  let hAsec : Γ(F.curve.total, DA) :=
    F.curve.total.presheaf.map
      (homOfLE (le_inf (fun z hz => hXP hz.1) (inf_le_right : DA ≤ Um))).op f0
  -- affine open of the pole chart
  have hWAaff : IsAffineOpen WA := by
    let W' : X.toScheme.Opens := X.ι ⁻¹ᵁ W
    let D' : X.toScheme.Opens := X.ι ⁻¹ᵁ D0
    let u' : Γ(X.toScheme, W') := X.ι.app W uW
    let f' : Γ(X.toScheme, D') := X.ι.app D0 f0
    have hcov : D' ⊔ W' = ⊤ := by
      rw [eq_top_iff]
      intro z _
      by_cases hz : X.ι z ∈ Set.range (F.curve.marking 0)
      · right
        obtain ⟨N, hN, hzN, -⟩ := hSP (X.ι z) hz (hXP z.2)
        exact hN hzN
      · left
        exact ⟨hXP z.2, (hUm _).mpr hz⟩
    have huf_swap : X.toScheme.presheaf.map (homOfLE (inf_le_left : W' ⊓ D' ≤ W')).op u' *
        X.toScheme.presheaf.map (homOfLE (inf_le_right : W' ⊓ D' ≤ D')).op f' = 1 := by
      have hZ : W' ⊓ D' ≤ X.ι ⁻¹ᵁ (D0 ⊓ W) := fun z hz => ⟨hz.2, hz.1⟩
      have h1 := congrArg (X.ι.appLE (D0 ⊓ W) (W' ⊓ D') hZ) huf
      rw [map_mul, map_one,
        appLE_restrict_eq X.ι (inf_le_left : D0 ⊓ W ≤ D0) hZ
          (inf_le_right : W' ⊓ D' ≤ D'),
        appLE_restrict_eq X.ι (inf_le_right : D0 ⊓ W ≤ W) hZ
          (inf_le_left : W' ⊓ D' ≤ W')] at h1
      have e1 : X.toScheme.presheaf.map (homOfLE (inf_le_left : W' ⊓ D' ≤ W')).op u' =
          X.ι.appLE W (W' ⊓ D') inf_le_left uW := rfl
      have e2 : X.toScheme.presheaf.map (homOfLE (inf_le_right : W' ⊓ D' ≤ D')).op f' =
          X.ι.appLE D0 (W' ⊓ D') inf_le_right f0 := rfl
      rw [e1, e2, mul_comm]
      exact h1
    have huD : X.toScheme.basicOpen f' ≤ W' := by
      have hbf : X.toScheme.basicOpen f' = X.ι ⁻¹ᵁ (F.curve.total.basicOpen f0) := by
        rw [← Scheme.preimage_basicOpen X.ι f0]
      rw [hbf, hbasic_f]
      exact X.ι.preimage_mono (inf_le_left : W ⊓ Um ≤ W)
    have hpts : ∀ (K : Type u) [Field K] [IsAlgClosed K]
        (a b : Spec (.of K) ⟶ X.toScheme),
        a ≫ (r ∣_ A) = b ≫ (r ∣_ A) →
        (a (IsLocalRing.closedPoint K) ∈ W' ↔ b (IsLocalRing.closedPoint K) ∈ W') →
        (∀ (ha : ⊤ ≤ a ⁻¹ᵁ W') (hb : ⊤ ≤ b ⁻¹ᵁ W'),
          a.appLE W' ⊤ ha u' = b.appLE W' ⊤ hb u') → a = b := by
      intro K _ _ a b hab hmem hval
      let aX : Spec (.of K) ⟶ F.curve.total := a ≫ X.ι
      let bX : Spec (.of K) ⟶ F.curve.total := b ≫ X.ι
      have hr' : aX ≫ r = bX ≫ r := by
        rw [Category.assoc, Category.assoc, ← morphismRestrict_ι r A, ← Category.assoc,
          ← Category.assoc, hab]
      have hbaseX : aX ≫ F.curve.toBase = bX ≫ F.curve.toBase := by
        rw [← hr, ← Category.assoc, ← Category.assoc, hr']
      have hmem_um : ∀ (c : Spec (.of K) ⟶ F.curve.total),
          c (IsLocalRing.closedPoint K) ∈ W →
          (c (IsLocalRing.closedPoint K) ∈ F.curve.total.basicOpen uW ↔
            c (IsLocalRing.closedPoint K) ∈ Um) := by
        intro c hcW
        rw [hbasic_u]
        exact ⟨fun h => h.2, fun h => ⟨hcW, h⟩⟩
      by_cases haD : a (IsLocalRing.closedPoint K) ∈ W'
      · have hbD : b (IsLocalRing.closedPoint K) ∈ W' := hmem.mp haD
        have ha_le : ⊤ ≤ a ⁻¹ᵁ W' := by
          intro z hz
          have hz' : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          rw [hz']
          exact haD
        have hb_le : ⊤ ≤ b ⁻¹ᵁ W' := by
          intro z hz
          have hz' : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          rw [hz']
          exact hbD
        have haXle : ⊤ ≤ aX ⁻¹ᵁ W := fun z hz => ha_le hz
        have hbXle : ⊤ ≤ bX ⁻¹ᵁ W := fun z hz => hb_le hz
        have haXW : aX (IsLocalRing.closedPoint K) ∈ W :=
          haXle (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
        have hbXW : bX (IsLocalRing.closedPoint K) ∈ W :=
          hbXle (show IsLocalRing.closedPoint K ∈ (⊤ : (Spec (.of K)).Opens) from trivial)
        have hrel_a : aX.appLE W ⊤ haXle uW = a.appLE W' ⊤ ha_le u' := by
          rw [Scheme.Hom.comp_appLE]
          rfl
        have hrel_b : bX.appLE W ⊤ hbXle uW = b.appLE W' ⊤ hb_le u' := by
          rw [Scheme.Hom.comp_appLE]
          rfl
        have hu_eq : aX.appLE W ⊤ haXle uW = bX.appLE W ⊤ hbXle uW := by
          rw [hrel_a, hrel_b]
          exact hval ha_le hb_le
        by_cases hxa : aX (IsLocalRing.closedPoint K) ∈ Set.range (F.curve.marking 0)
        · have hxb : bX (IsLocalRing.closedPoint K) ∈ Set.range (F.curve.marking 0) := by
            by_contra hxb
            have hbUm : bX (IsLocalRing.closedPoint K) ∈ Um := (hUm _).mpr hxb
            have hbBasic : bX (IsLocalRing.closedPoint K) ∈ F.curve.total.basicOpen uW :=
              (hmem_um bX hbXW).mpr hbUm
            have hUb_ne : bX.appLE W ⊤ hbXle uW ≠ 0 := by
              intro h0
              exact (appLE_eq_zero_iff_notMem_basicOpen uW bX hbXle).mp h0 hbBasic
            have hUa_zero : aX.appLE W ⊤ haXle uW = 0 := by
              apply (appLE_eq_zero_iff_notMem_basicOpen uW aX haXle).mpr
              intro hmemW
              have hUmA : aX (IsLocalRing.closedPoint K) ∈ Um :=
                (hmem_um aX haXW).mp hmemW
              exact (hUm _).mp hUmA hxa
            exact hUb_ne (hu_eq.symm.trans hUa_zero)
          obtain ⟨s0, hs0⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion
            (F.curve.marking 0) aX (by
              rintro _ ⟨z, rfl⟩
              have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
              rw [hz]
              exact hxa)
          obtain ⟨s1, hs1⟩ := Stacks.AlgebraicGeometry.exists_lift_of_isClosedImmersion
            (F.curve.marking 0) bX (by
              rintro _ ⟨z, rfl⟩
              have hz : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
              rw [hz]
              exact hxb)
          have hs01 : s0 = s1 := by
            calc s0 = s0 ≫ (F.curve.marking 0 ≫ F.curve.toBase) := by
                  rw [F.curve.marking_comp_toBase 0, Category.comp_id]
              _ = (s0 ≫ F.curve.marking 0) ≫ F.curve.toBase := by rw [Category.assoc]
              _ = aX ≫ F.curve.toBase := by rw [hs0]
              _ = bX ≫ F.curve.toBase := hbaseX
              _ = (s1 ≫ F.curve.marking 0) ≫ F.curve.toBase := by rw [hs1]
              _ = s1 ≫ (F.curve.marking 0 ≫ F.curve.toBase) := by rw [Category.assoc]
              _ = s1 := by rw [F.curve.marking_comp_toBase 0, Category.comp_id]
          have haXbX : aX = bX := by
            rw [← hs0, ← hs1, hs01]
          exact (cancel_mono X.ι).1 haXbX
        · have hxb : ¬ bX (IsLocalRing.closedPoint K) ∈ Set.range (F.curve.marking 0) := by
            intro hxb
            have hUa_ne : aX.appLE W ⊤ haXle uW ≠ 0 := by
              intro h0
              have hnmem : aX (IsLocalRing.closedPoint K) ∉ F.curve.total.basicOpen uW :=
                (appLE_eq_zero_iff_notMem_basicOpen uW aX haXle).mp h0
              have hmemA : aX (IsLocalRing.closedPoint K) ∈ F.curve.total.basicOpen uW :=
                (hmem_um aX haXW).mpr ((hUm _).mpr hxa)
              exact hnmem hmemA
            have hUb_zero : bX.appLE W ⊤ hbXle uW = 0 := by
              apply (appLE_eq_zero_iff_notMem_basicOpen uW bX hbXle).mpr
              intro hmemW
              have hUmB : bX (IsLocalRing.closedPoint K) ∈ Um :=
                (hmem_um bX hbXW).mp hmemW
              exact (hUm _).mp hUmB hxb
            exact hUa_ne (hu_eq.trans hUb_zero)
          have haD0 : aX (IsLocalRing.closedPoint K) ∈ D0 :=
            ⟨hXP (a (IsLocalRing.closedPoint K)).2, (hUm _).mpr hxa⟩
          have hbD0 : bX (IsLocalRing.closedPoint K) ∈ D0 :=
            ⟨hXP (b (IsLocalRing.closedPoint K)).2, (hUm _).mpr hxb⟩
          have hmemD : aX (IsLocalRing.closedPoint K) ∈ D0 ↔
              bX (IsLocalRing.closedPoint K) ∈ D0 :=
            ⟨fun _ => hbD0, fun _ => haD0⟩
          have hval_step1 : ∀ (haD0' : ⊤ ≤ aX ⁻¹ᵁ D0) (hbD0' : ⊤ ≤ bX ⁻¹ᵁ D0),
              aX.appLE D0 ⊤ haD0' f0 = bX.appLE D0 ⊤ hbD0' f0 := by
            intro haD0' hbD0'
            have h1 := appLE_mul_eq_one huf aX haD0' haXle
            have h2 := appLE_mul_eq_one huf bX hbD0' hbXle
            have h3 : aX.appLE D0 ⊤ haD0' f0 * bX.appLE W ⊤ hbXle uW = 1 := by
              rw [← hu_eq]
              exact h1
            have hu : IsUnit (bX.appLE W ⊤ hbXle uW) :=
              IsUnit.of_mul_eq_one_right (bX.appLE D0 ⊤ hbD0' f0) h2
            obtain ⟨v, hv⟩ := hu
            rw [← hv] at h2 h3
            calc aX.appLE D0 ⊤ haD0' f0
                = (aX.appLE D0 ⊤ haD0' f0 * (v : Γ(Spec (.of K), ⊤))) *
                    (↑v⁻¹ : Γ(Spec (.of K), ⊤)) := by
                    rw [mul_assoc, Units.mul_inv, mul_one]
              _ = (1 : Γ(Spec (.of K), ⊤)) * (↑v⁻¹ : Γ(Spec (.of K), ⊤)) := by rw [h3]
              _ = (bX.appLE D0 ⊤ hbD0' f0 * (v : Γ(Spec (.of K), ⊤))) *
                    (↑v⁻¹ : Γ(Spec (.of K), ⊤)) := by rw [h2]
              _ = bX.appLE D0 ⊤ hbD0' f0 := by rw [mul_assoc, Units.mul_inv, mul_one]
          have haB : F.curve.toBase (aX (IsLocalRing.closedPoint K)) ∈ B :=
            hXP (a (IsLocalRing.closedPoint K)).2
          have key : aX = bX :=
            eq_of_contraction_eq_of_pole hfib hF B D0 W uW f0
              (fun z hzB => ⟨fun hz => (hUm z).mp hz.2, fun hz => ⟨hzB, (hUm z).mpr hz⟩⟩)
              hSP huf K aX bX hbaseX haB hr' hmemD hval_step1
          exact (cancel_mono X.ι).1 key
      · have hbD : b (IsLocalRing.closedPoint K) ∉ W' := fun h => haD (hmem.mpr h)
        have haXnotW : aX (IsLocalRing.closedPoint K) ∉ W := fun h => haD h
        have hbXnotW : bX (IsLocalRing.closedPoint K) ∉ W := fun h => hbD h
        have haXleD0 : ⊤ ≤ aX ⁻¹ᵁ D0 := by
          have hxP : aX (IsLocalRing.closedPoint K) ∈ P :=
            hXP (a (IsLocalRing.closedPoint K)).2
          have hxnotr : aX (IsLocalRing.closedPoint K) ∉ Set.range (F.curve.marking 0) := by
            intro hxr
            obtain ⟨N, hN, hxN, -⟩ := hSP _ hxr hxP
            exact haXnotW (hN hxN)
          intro z hz
          have hz' : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          rw [hz']
          exact ⟨hxP, (hUm _).mpr hxnotr⟩
        have hbXleD0 : ⊤ ≤ bX ⁻¹ᵁ D0 := by
          have hxP : bX (IsLocalRing.closedPoint K) ∈ P :=
            hXP (b (IsLocalRing.closedPoint K)).2
          have hxnotr : bX (IsLocalRing.closedPoint K) ∉ Set.range (F.curve.marking 0) := by
            intro hxr
            obtain ⟨N, hN, hxN, -⟩ := hSP _ hxr hxP
            exact hbXnotW (hN hxN)
          intro z hz
          have hz' : z = IsLocalRing.closedPoint K := Subsingleton.elim _ _
          rw [hz']
          exact ⟨hxP, (hUm _).mpr hxnotr⟩
        have haXzero : aX.appLE D0 ⊤ haXleD0 f0 = 0 := by
          apply (appLE_eq_zero_iff_notMem_basicOpen f0 aX haXleD0).mpr
          intro hmem0
          have hmemW : aX (IsLocalRing.closedPoint K) ∈ W := by
            have h := hmem0
            rw [hbasic_f] at h
            exact h.1
          exact haXnotW hmemW
        have hbXzero : bX.appLE D0 ⊤ hbXleD0 f0 = 0 := by
          apply (appLE_eq_zero_iff_notMem_basicOpen f0 bX hbXleD0).mpr
          intro hmem0
          have hmemW : bX (IsLocalRing.closedPoint K) ∈ W := by
            have h := hmem0
            rw [hbasic_f] at h
            exact h.1
          exact hbXnotW hmemW
        have haD0 : aX (IsLocalRing.closedPoint K) ∈ D0 := haXleD0 trivial
        have hbD0 : bX (IsLocalRing.closedPoint K) ∈ D0 := hbXleD0 trivial
        have hmemD : aX (IsLocalRing.closedPoint K) ∈ D0 ↔
            bX (IsLocalRing.closedPoint K) ∈ D0 :=
          ⟨fun _ => hbD0, fun _ => haD0⟩
        have hval_step1 : ∀ (haD0' : ⊤ ≤ aX ⁻¹ᵁ D0) (hbD0' : ⊤ ≤ bX ⁻¹ᵁ D0),
            aX.appLE D0 ⊤ haD0' f0 = bX.appLE D0 ⊤ hbD0' f0 := by
          intro haD0' hbD0'
          have hza : aX.appLE D0 ⊤ haD0' f0 = 0 := by
            have : aX.appLE D0 ⊤ haD0' f0 = aX.appLE D0 ⊤ haXleD0 f0 := by rfl
            rw [this, haXzero]
          have hzb : bX.appLE D0 ⊤ hbD0' f0 = 0 := by
            have : bX.appLE D0 ⊤ hbD0' f0 = bX.appLE D0 ⊤ hbXleD0 f0 := by rfl
            rw [this, hbXzero]
          rw [hza, hzb]
        have haB : F.curve.toBase (aX (IsLocalRing.closedPoint K)) ∈ B :=
          hXP (a (IsLocalRing.closedPoint K)).2
        have key : aX = bX :=
          eq_of_contraction_eq_of_pole hfib hF B D0 W uW f0
            (fun z hzB => ⟨fun hz => (hUm z).mp hz.2, fun hz => ⟨hzB, (hUm z).mpr hz⟩⟩)
            hSP huf K aX bX hbaseX haB hr' hmemD hval_step1
        exact (cancel_mono X.ι).1 key
    have : IsAffine (Scheme.Opens.toScheme A) := hA
    have : IsProper (r ∣_ A) := MorphismProperty.of_isPullback (P := @IsProper)
      (isPullback_morphismRestrict r A).flip inferInstance
    have haff : IsAffineOpen W' := by
      refine isAffineOpen_of_simple_pole_ratio (r ∣_ A) W' D' ?_ f' u' huf_swap huD hpts
      rw [sup_comm]
      exact hcov
    have himg : X.ι ''ᵁ W' = WA := by
      change X.ι ''ᵁ (X.ι ⁻¹ᵁ W) = X ⊓ W
      rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    have h1 := (X.ι.isAffineOpen_iff_of_isOpenImmersion).mpr haff
    rw [himg] at h1
    exact h1
  -- basic open of u
  have hbasic_uA : F.curve.total.basicOpen uA = WA ⊓ Um := by
    change F.curve.total.basicOpen
      (F.curve.total.presheaf.map (homOfLE (inf_le_right : X ⊓ W ≤ W)).op uW) = X ⊓ W ⊓ Um
    rw [Scheme.basicOpen_res, hbasic_u]
    ext z
    constructor
    · rintro ⟨⟨hzX, _⟩, hzW, hzU⟩
      exact ⟨⟨hzX, hzW⟩, hzU⟩
    · rintro ⟨⟨hzX, hzW⟩, hzU⟩
      exact ⟨⟨hzX, hzW⟩, hzW, hzU⟩
  have hbasic_hA : F.curve.total.basicOpen hAsec = WA ⊓ Um := by
    change F.curve.total.basicOpen
      (F.curve.total.presheaf.map
        (homOfLE (le_inf (fun z hz => hXP hz.1) (inf_le_right : DA ≤ Um))).op f0) =
        X ⊓ W ⊓ Um
    rw [Scheme.basicOpen_res, hbasic_f]
    ext z
    constructor
    · rintro ⟨⟨hzX, hzU⟩, hzW, hzU'⟩
      exact ⟨⟨hzX, hzW⟩, hzU⟩
    · rintro ⟨⟨hzX, hzW⟩, hzU⟩
      exact ⟨⟨hzX, hzU⟩, hzW, hzU⟩
  -- cover
  have hcover : r ⁻¹ᵁ A ≤ Um ⊔ WA := by
    intro z hz
    by_cases hzU : z ∈ Um
    · exact Opens.mem_sup.mpr (Or.inl hzU)
    · have hzr : z ∈ Set.range (F.curve.marking 0) := by
        by_contra h
        exact hzU ((hUm z).mpr h)
      have hzP : z ∈ P := hXP hz
      obtain ⟨N, hN, hzN, -⟩ := hSP z hzr hzP
      exact Opens.mem_sup.mpr (Or.inr ⟨hz, hN hzN⟩)
  -- inverse relation on the basic open
  have hmul : F.curve.total.presheaf.map
      (homOfLE (hbasic_uA.le.trans (inf_le_inf_right Um inf_le_left))).op hAsec *
      F.curve.total.presheaf.map (homOfLE (F.curve.total.basicOpen_le uA)).op uA = 1 := by
    have hle1 : F.curve.total.basicOpen uA ≤ D0 ⊓ W := by
      rw [hbasic_uA]
      refine le_inf ?_ ?_
      · exact le_inf (le_trans inf_le_left (le_trans inf_le_left hXP)) inf_le_right
      · exact le_trans inf_le_left inf_le_right
    have h1 := congrArg
      (fun s => (F.curve.total.presheaf.map (homOfLE hle1).op).hom s) huf
    rw [map_mul, map_one] at h1
    have eL : F.curve.total.presheaf.map (homOfLE (F.curve.total.basicOpen_le uA)).op uA =
        F.curve.total.presheaf.map (homOfLE hle1).op
          (F.curve.total.presheaf.map (homOfLE (inf_le_right : D0 ⊓ W ≤ W)).op uW) := by
      change F.curve.total.presheaf.map (homOfLE (F.curve.total.basicOpen_le uA)).op
          (F.curve.total.presheaf.map (homOfLE (inf_le_right : X ⊓ W ≤ W)).op uW) =
        F.curve.total.presheaf.map (homOfLE hle1).op
          (F.curve.total.presheaf.map (homOfLE (inf_le_right : D0 ⊓ W ≤ W)).op uW)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 1
    have eR : F.curve.total.presheaf.map
        (homOfLE (hbasic_uA.le.trans (inf_le_inf_right Um inf_le_left))).op hAsec =
        F.curve.total.presheaf.map (homOfLE hle1).op
          (F.curve.total.presheaf.map (homOfLE (inf_le_left : D0 ⊓ W ≤ D0)).op f0) := by
      change F.curve.total.presheaf.map
          (homOfLE (hbasic_uA.le.trans (inf_le_inf_right Um inf_le_left))).op
          (F.curve.total.presheaf.map
            (homOfLE (le_inf (fun z hz => hXP hz.1) (inf_le_right : DA ≤ Um))).op f0) =
        F.curve.total.presheaf.map (homOfLE hle1).op
          (F.curve.total.presheaf.map (homOfLE (inf_le_left : D0 ⊓ W ≤ D0)).op f0)
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 1
    rw [eL, eR]
    exact h1
  -- regularity of u
  have hregularA : ∀ (T : F.curve.total.Opens) (hT : T ≤ WA) (a : Γ(F.curve.total, T)),
      a * F.curve.total.presheaf.map (homOfLE hT).op uA = 0 → a = 0 := by
    intro T hT a ha
    apply hregular T (hT.trans inf_le_right) a
    have hres : F.curve.total.presheaf.map (homOfLE hT).op uA =
        F.curve.total.presheaf.map (homOfLE (hT.trans inf_le_right)).op uW := by
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      congr 1
    rw [← hres]
    exact ha
  -- the kernel of the marking on the affine chart
  have hmcl : IsClosedImmersion (F.curve.marking 0) := by
    have : IsProper F.curve.toBase := F.curve.prestableFamily.toIsProper
    have : IsClosedImmersion (F.curve.marking 0 ≫ F.curve.toBase) := by
      rw [F.curve.marking_comp_toBase 0]; infer_instance
    exact IsClosedImmersion.of_comp (F.curve.marking 0) F.curve.toBase
  have hsupp : ∀ z : F.curve.total,
      z ∈ ((F.curve.marking 0).ker).support ↔ z ∈ Set.range (F.curve.marking 0) := by
    intro z
    change z ∈ (↑((F.curve.marking 0).ker).support : Set F.curve.total) ↔ _
    rw [Scheme.Hom.support_ker, hmcl.isClosedEmbedding.isClosed_range.closure_eq]
  have hker : (F.curve.marking 0).ker.ideal ⟨WA, hWAaff⟩ = Ideal.span {uA} := by
    have : IsAffine WA.toScheme := hWAaff
    let hWAapp : ⊤ ≤ WA.ι ⁻¹ᵁ WA := fun z _ => z.2
    let hUtopW : ⊤ ≤ WA.ι ⁻¹ᵁ W :=
      fun z _ => (inf_le_right : X ⊓ W ≤ W) z.2
    let uTop : Γ(WA.toScheme, ⊤) := WA.ι.appLE W ⊤ hUtopW uW
    let φ : Γ(F.curve.total, WA) ⟶ Γ(WA.toScheme, ⊤) := WA.ι.appLE WA ⊤ hWAapp
    let J : WA.toScheme.IdealSheafData :=
      Scheme.IdealSheafData.ofIdealTop (Ideal.span {uTop})
    have hJtop : J.ideal ⟨⊤, isAffineOpen_top WA.toScheme⟩ = Ideal.span {uTop} := by
      have hid : (WA.toScheme.presheaf.map
          (homOfLE (le_top : (⊤ : WA.toScheme.Opens) ≤ ⊤)).op).hom =
          RingHom.id _ := by
        have h1 : (homOfLE (le_top : (⊤ : WA.toScheme.Opens) ≤ ⊤)).op =
            𝟙 (Opposite.op (⊤ : WA.toScheme.Opens)) := Subsingleton.elim _ _
        have hmapid := CategoryTheory.Functor.map_id (WA.toScheme.presheaf)
          (Opposite.op (⊤ : WA.toScheme.Opens))
        rw [h1, hmapid]
        rfl
      rw [show J = Scheme.IdealSheafData.ofIdealTop (Ideal.span {uTop}) from rfl]
      rw [Scheme.IdealSheafData.ofIdealTop_ideal, hid]
      simp
    have hJstalk : ∀ z : WA.toScheme, J.stalkIdeal z =
        Ideal.span {((WA.toScheme.presheaf.germ ⊤ z trivial).hom uTop)} := by
      intro z
      rw [Scheme.IdealSheafData.stalkIdeal_eq_map J ⟨⊤, isAffineOpen_top _⟩ z trivial]
      rw [hJtop, Ideal.map_span, Set.image_singleton]
    have hcomap_stalk : ∀ z : WA.toScheme,
        ((F.curve.marking 0).ker.comap WA.ι).stalkIdeal z = J.stalkIdeal z := by
      intro z
      let x : F.curve.total := WA.ι z
      have hxWA : x ∈ WA := z.2
      have hxX : x ∈ X := (inf_le_left : X ⊓ W ≤ X) hxWA
      have hxW : x ∈ W := (inf_le_right : X ⊓ W ≤ W) hxWA
      have hxP : x ∈ P := hWP hxW
      rw [Scheme.IdealSheafData.stalkIdeal_comap (F.curve.marking 0).ker WA.ι z]
      rw [hJstalk z]
      by_cases hxr : x ∈ Set.range (F.curve.marking 0)
      · obtain ⟨N, hN, hxN, hkerN⟩ := hSP x hxr hxP
        have hker0 : (F.curve.marking 0).ker.stalkIdeal x =
            Ideal.span {((F.curve.total.presheaf.germ N x hxN).hom
              (F.curve.total.presheaf.map (homOfLE hN).op uW))} := by
          rw [Scheme.IdealSheafData.stalkIdeal_eq_map (F.curve.marking 0).ker N x hxN]
          rw [hkerN, Ideal.map_span, Set.image_singleton]
        rw [hker0, Ideal.map_span, Set.image_singleton]
        congr 1
        congr 1
        have huN_eq : (F.curve.total.presheaf.germ N x hxN).hom
            (F.curve.total.presheaf.map (homOfLE hN).op uW) =
            (F.curve.total.presheaf.germ W x hxW).hom uW := by
          rw [TopCat.Presheaf.germ_res_apply F.curve.total.presheaf (homOfLE hN) x hxN uW]
        have hmap_eq := Stacks.AlgebraicGeometry.germ_stalkMap_appLE_apply
          (WA.ι) (hUW := hUtopW) (u := z) (hu := trivial) (r := uW)
        change (WA.ι.stalkMap z).hom ((F.curve.total.presheaf.germ W x hxW).hom uW) =
          ((WA.toScheme).presheaf.germ ⊤ z trivial).hom uTop at hmap_eq
        exact (congrArg (fun t => (WA.ι.stalkMap z).hom t) huN_eq).trans hmap_eq
      · have hxsup_not : x ∉ ((F.curve.marking 0).ker).support :=
          fun h => hxr ((hsupp x).mp h)
        have hp_top : (F.curve.marking 0).ker.stalkIdeal x = ⊤ :=
          Scheme.IdealSheafData.stalkIdeal_eq_top_of_notMem_support
            (F.curve.marking 0).ker hxsup_not
        rw [hp_top, Ideal.map_top]
        have hxbasic : x ∈ F.curve.total.basicOpen uW := by
          rw [hbasic_u]
          exact ⟨hxW, (hUm x).mpr hxr⟩
        have hzBasic : z ∈ (WA.toScheme).basicOpen uTop := by
          have hb := Scheme.basicOpen_appLE WA.ι (⊤ : (WA.toScheme).Opens) W hUtopW uW
          change z ∈ (WA.toScheme).basicOpen (WA.ι.appLE W ⊤ hUtopW uW)
          rw [hb]
          exact ⟨trivial, hxbasic⟩
        have hunit : IsUnit (((WA.toScheme).presheaf.germ ⊤ z trivial).hom uTop) :=
          ((WA.toScheme).mem_basicOpen uTop z trivial).mp hzBasic
        symm
        rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton']
        obtain ⟨u, hu⟩ := hunit
        refine ⟨↑u⁻¹, ?_⟩
        rw [← hu]
        simp
    have hEqI1J : (F.curve.marking 0).ker.comap WA.ι = J := by
      apply le_antisymm
      · rw [Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le]
        intro z
        rw [hcomap_stalk z]
      · rw [Scheme.IdealSheafData.le_iff_forall_stalkIdeal_le]
        intro z
        rw [hcomap_stalk z]
    have hφu : φ.hom uA = uTop := by
      change WA.ι.appLE WA ⊤ hWAapp
        (F.curve.total.presheaf.map (homOfLE (inf_le_right : X ⊓ W ≤ W)).op uW) =
        WA.ι.appLE W ⊤ hUtopW uW
      have h := appLE_functionRestrict WA.ι hWAapp (inf_le_right : WA ≤ W) uW
      exact h
    have hmap_eq : Ideal.map φ.hom (((F.curve.marking 0).ker).ideal ⟨WA, hWAaff⟩) =
        Ideal.span {uTop} := by
      have hc := congrArg (fun K : WA.toScheme.IdealSheafData =>
        K.ideal ⟨⊤, isAffineOpen_top WA.toScheme⟩) hEqI1J
      rw [Scheme.IdealSheafData.ideal_comap_of_le (F.curve.marking 0).ker WA.ι
        ⟨WA, hWAaff⟩ ⟨⊤, isAffineOpen_top WA.toScheme⟩ hWAapp] at hc
      rw [hJtop] at hc
      exact hc
    have hmap_eq' : Ideal.map φ.hom (((F.curve.marking 0).ker).ideal ⟨WA, hWAaff⟩) =
        Ideal.map φ.hom (Ideal.span {uA}) := by
      rw [hmap_eq, Ideal.map_span, Set.image_singleton, hφu]
    let e : Γ(F.curve.total, WA) ≅ Γ(WA.toScheme, ⊤) := asIso φ
    exact Stacks.IdealSheaf.ideal_map_hom_injective e (by simpa [e] using hmap_eq')
  refine ⟨A, hA, hyA, ⟨{
    W := WA
    isAffine := hWAaff
    le := inf_le_left
    cover := hcover
    u := uA
    h := hAsec
    basic_u := hbasic_uA
    basic_h := by rw [hbasic_hA, hbasic_uA]
    mul := hmul
    ker := hker
    regular := hregularA }⟩⟩

end HodgeAtoms
