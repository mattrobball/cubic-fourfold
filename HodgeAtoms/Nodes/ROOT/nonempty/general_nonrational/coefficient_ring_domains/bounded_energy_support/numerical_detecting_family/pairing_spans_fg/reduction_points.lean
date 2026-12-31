module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Reduction
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal

public section

open AlgebraicGeometry CategoryTheory

/-- Lift a complex point to the reduction subscheme. -/
noncomputable def reductionLiftPoint (Y : Over (Spec ↧ℂ)) (z : ComplexPoint Y) :
    ComplexPoint (Over.mk (Y.left.nilradical.subschemeι ≫ Y.hom)) :=
  Over.homMk (IsClosedImmersion.lift Y.left.nilradical.subschemeι z.left (by
    haveI : AlgebraicGeometry.IsReduced (Over.mk (𝟙 (Spec ↧ℂ))).left :=
      inferInstanceAs (AlgebraicGeometry.IsReduced (Spec ↧ℂ))
    rw [Scheme.IdealSheafData.ker_subschemeι]
    exact AlgebraicGeometry.Scheme.Hom.nilradical_le_ker z.left))
    (by
      show IsClosedImmersion.lift Y.left.nilradical.subschemeι z.left _ ≫
          (Y.left.nilradical.subschemeι ≫ Y.hom) = 𝟙 (Spec ↧ℂ)
      rw [← Category.assoc, IsClosedImmersion.lift_fac]
      simpa using z.w)

/-- Evaluation at a lifted point of a section pulled back from the ambient scheme agrees
with evaluation at the original point. -/
theorem evaluate_reductionLiftPoint (Y : Over (Spec ↧ℂ)) (A : Y.left.Opens)
    (t : Γ(Y.left, A)) (w : ComplexPoint Y)
    (hwA : (reductionLiftPoint Y w).underlying ∈
      Y.left.nilradical.subschemeι ⁻¹ᵁ A) :
    Point.evaluate (Y.left.nilradical.subschemeι ⁻¹ᵁ A)
        (Y.left.nilradical.subschemeι.app A t) (reductionLiftPoint Y w) =
      Point.evaluate A t w := by
  have hright : Point.map (Over.homMk Y.left.nilradical.subschemeι rfl)
      (reductionLiftPoint Y w) = w := by
    obtain ⟨f, r, ww⟩ := w
    show Over.homMk ((IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
      Y.left.nilradical.subschemeι) (by
        show (IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
            Y.left.nilradical.subschemeι ≫ Y.hom = 𝟙 (Spec ↧ℂ)
        rw [← Category.assoc, IsClosedImmersion.lift_fac]
        simpa using ww) = Over.homMk f ww
    congr 1
    exact IsClosedImmersion.lift_fac _ _ _
  have hmap := Point.evaluate_map (Over.homMk Y.left.nilradical.subschemeι rfl) A t
    (reductionLiftPoint Y w)
  simp only [Over.homMk_left] at hmap
  rw [hright] at hmap
  exact hmap.symm

/-- Lifting a complex point to the reduction is continuous. -/
theorem continuous_reductionLiftPoint (Y : Over (Spec ↧ℂ)) :
    Continuous (reductionLiftPoint Y) := by
  classical
  have hright : ∀ z : ComplexPoint Y,
      Point.map (Over.homMk Y.left.nilradical.subschemeι rfl) (reductionLiftPoint Y z) = z := by
    intro z
    obtain ⟨f, r, w⟩ := z
    show Over.homMk ((IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
      Y.left.nilradical.subschemeι) (by
        show (IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
            Y.left.nilradical.subschemeι ≫ Y.hom = 𝟙 (Spec ↧ℂ)
        rw [← Category.assoc, IsClosedImmersion.lift_fac]
        simpa using w) = Over.homMk f w
    congr 1
    exact IsClosedImmersion.lift_fac _ _ _
  have hinj : Function.Injective Y.left.nilradical.subschemeι.base := by
    intro a b hab
    apply (Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme Y.left).injective
    rw [Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme_apply,
      Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme_apply]
    exact hab
  rw [Point.continuous_iff_analyticSubbasis]
  rintro W ⟨U, s, V, hV, rfl⟩
  rw [isOpen_iff_forall_mem_open]
  intro z hz
  simp only [Set.mem_preimage, Set.mem_inter_iff] at hz
  obtain ⟨hzU, hzV⟩ := hz
  have hred : ∀ w : ComplexPoint Y,
      Y.left.nilradical.subschemeι.base (reductionLiftPoint Y w).underlying = w.underlying := by
    intro w
    have h2 := congrArg Point.underlying (hright w)
    simpa only [Point.underlying_map, Over.homMk_left] using h2
  set e := Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme Y.left with he
  set UY : Y.left.Opens := ⟨e '' U.carrier, e.isOpenMap U.carrier U.isOpen⟩ with hUY
  have hyUY : z.underlying ∈ UY := by
    refine ⟨_, hzU, ?_⟩
    show e _ = z.underlying
    rw [he, Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme_apply]
    exact hred z
  obtain ⟨A, hAaff, hyA, hAUY⟩ := exists_isAffineOpen_mem_and_subset hyUY
  set Ared := Y.left.nilradical.subschemeι ⁻¹ᵁ A with hAred
  have hAredU : Ared ≤ U := by
    intro x hx
    have hxA : Y.left.nilradical.subschemeι.base x ∈ A := hx
    have hxUY : Y.left.nilradical.subschemeι.base x ∈ UY := hAUY hxA
    rw [hUY] at hxUY
    obtain ⟨u, huU, hu⟩ := hxUY
    rw [he, Stacks.AlgebraicGeometry.Scheme.homeomorphNilradicalSubscheme_apply] at hu
    rwa [hinj hu] at huU
  have hyredA : (reductionLiftPoint Y z).underlying ∈ Ared := by
    show Y.left.nilradical.subschemeι.base _ ∈ A
    rw [hred z]
    exact hyA
  set sA := Y.left.nilradical.subscheme.presheaf.map (homOfLE hAredU).op s with hsA
  obtain ⟨t, ht⟩ : ∃ t : Γ(Y.left, A), Y.left.nilradical.subschemeι.app A t = sA := by
    set q := (Y.left.nilradical.subschemeObjIso ⟨A, hAaff⟩).hom sA with hq
    obtain ⟨t, ht⟩ := Ideal.Quotient.mk_surjective q
    refine ⟨t, ?_⟩
    have happ := CategoryTheory.ConcreteCategory.congr_hom
      (Y.left.nilradical.subschemeι_app ⟨A, hAaff⟩) t
    simpa [ht, hq] using happ
  have hev : ∀ w : ComplexPoint Y, (reductionLiftPoint Y w).underlying ∈ Ared →
      Point.evaluate U s (reductionLiftPoint Y w) = Point.evaluate A t w := by
    intro w hwAred
    calc Point.evaluate U s (reductionLiftPoint Y w)
        = Point.evaluate Ared sA (reductionLiftPoint Y w) :=
          Point.evaluate_res hAredU s _ hwAred
      _ = Point.evaluate Ared (Y.left.nilradical.subschemeι.app A t)
          (reductionLiftPoint Y w) := by rw [ht]
      _ = Point.evaluate A t w := evaluate_reductionLiftPoint Y A t w hwAred
  refine ⟨Point.overOpen A ∩ Point.evaluate A t ⁻¹' V, ?_,
    Point.isOpen_overOpen_inter_preimage A t V hV, ⟨hyA, ?_⟩⟩
  · intro w hw
    obtain ⟨hwA, hwt⟩ := hw
    have hwAred : (reductionLiftPoint Y w).underlying ∈ Ared := by
      show Y.left.nilradical.subschemeι.base _ ∈ A
      rw [hred w]
      exact hwA
    refine ⟨hAredU hwAred, ?_⟩
    show Point.evaluate U s (reductionLiftPoint Y w) ∈ V
    rw [hev w hwAred]
    exact hwt
  · show Point.evaluate A t z ∈ V
    rw [← hev z hyredA]
    exact hzV

/-- Complex points of the reduction subscheme are homeomorphic to complex points. -/
noncomputable def complexPointReductionHomeomorph (Y : Over (Spec ↧ℂ)) :
    ComplexPoint (Over.mk (Y.left.nilradical.subschemeι ≫ Y.hom)) ≃ₜ ComplexPoint Y where
  toFun := Point.map (Over.homMk Y.left.nilradical.subschemeι rfl)
  invFun := reductionLiftPoint Y
  left_inv := by
    intro z
    obtain ⟨f, r, w⟩ := z
    show Over.homMk (IsClosedImmersion.lift Y.left.nilradical.subschemeι
      (Point.map (Over.homMk Y.left.nilradical.subschemeι rfl) (Over.homMk f w)).left _) (by
        show IsClosedImmersion.lift Y.left.nilradical.subschemeι
            (Point.map (Over.homMk Y.left.nilradical.subschemeι rfl) (Over.homMk f w)).left _ ≫
            (Y.left.nilradical.subschemeι ≫ Y.hom) = 𝟙 (Spec ↧ℂ)
        rw [← Category.assoc, IsClosedImmersion.lift_fac]
        simpa using w) = Over.homMk f w
    congr 1
    exact (CategoryTheory.cancel_mono Y.left.nilradical.subschemeι).mp
      (IsClosedImmersion.lift_fac _ _ _)
  right_inv := by
    intro z
    obtain ⟨f, r, w⟩ := z
    show Over.homMk ((IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
      Y.left.nilradical.subschemeι) (by
        show (IsClosedImmersion.lift Y.left.nilradical.subschemeι f _) ≫
            Y.left.nilradical.subschemeι ≫ Y.hom = 𝟙 (Spec ↧ℂ)
        rw [← Category.assoc, IsClosedImmersion.lift_fac]
        simpa using w) = Over.homMk f w
    congr 1
    exact IsClosedImmersion.lift_fac _ _ _
  continuous_toFun := Point.continuous_map _
  continuous_invFun := continuous_reductionLiftPoint Y
