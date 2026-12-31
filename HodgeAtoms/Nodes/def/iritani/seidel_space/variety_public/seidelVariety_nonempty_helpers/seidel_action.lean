module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.seidel_space.variety_public.seidelVariety_nonempty_helpers.seidel_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.whiskerLeft_open_immersion

public noncomputable section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint CategoryTheory CategoryTheory.Limits
  MonoidalCategory CartesianMonoidalCategory
open scoped MonObj AlgebraicGeometry Polynomial

namespace HodgeAtoms.SeidelVarietyHelpers

local notation "Sℂ" => Spec (CommRingCat.of ℂ)
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "T₂" => TauCeti.SplitTorus.groupScheme ℂ (ULift Bool)
local notation "A1Over" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap ℂ ℂ[X])))

variable {k : ℤ} {Y : SmoothProjectiveComplexVariety} [ModObj (T₁).X Y.over]
  (G : SeidelGluedData k Y) [MulAction ℂˣ (ComplexPoint Y.over)]

/-- The action of the rank-two torus on a chart `𝔸¹ × Y`: the line coordinate is multiplied by
`b ^ n` and `Y` is acted on by `t * b ^ e`. -/
theorem exists_chartAct
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y) (n e : ℤ) :
    ∃ α : (T₂).X ⊗ (A1Over ⊗ Y.over) ⟶ A1Over ⊗ Y.over,
      ∀ (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (a : ℂ) (y : ComplexPoint Y.over),
        lift h (lift (a1Pt a) y) ≫ α =
          lift (a1Pt (((torusPt (ULift.{0} Bool) h ⟨false⟩ ^ n : ℂˣ) : ℂ) * a))
            ((torusPt (ULift.{0} Bool) h ⟨true⟩ * torusPt (ULift.{0} Bool) h ⟨false⟩ ^ e) • y) := by
  let line : (T₂).X ⊗ (A1Over ⊗ Y.over) ⟶ A1Over :=
    a1Of _ (a1Fun (fst _ _ ≫ (torusChar 0 n).hom.hom ≫ jT) * a1Fun (snd _ _ ≫ fst _ _))
  let fib : (T₂).X ⊗ (A1Over ⊗ Y.over) ⟶ Y.over :=
    lift (fst _ _ ≫ (torusChar 1 e).hom.hom) (snd _ _ ≫ snd _ _) ≫
      ModObj.smul (M := (T₁).X) (X := Y.over)
  refine ⟨lift line fib, fun h a y => ?_⟩
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
  · rw [Category.assoc, lift_fst, lift_fst]
    refine a1_point_ext ?_
    rw [a1Coord_comp, a1Fun_a1Of, map_mul, ← a1Coord_comp, ← a1Coord_comp, a1Coord_a1Pt,
      lift_fst_assoc, lift_snd_assoc, lift_fst, a1Coord_a1Pt, ← Category.assoc, a1Coord_jT,
      torusPt_torusChar, zpow_zero, one_mul]
  · rw [Category.assoc, lift_snd, lift_snd]
    have h1 : lift h (lift (a1Pt a) y) ≫ fib =
        lift (h ≫ (torusChar 1 e).hom.hom) y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) := by
      rw [← Category.assoc]
      congr 1
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, lift_fst, lift_fst, lift_fst_assoc]
      · rw [Category.assoc, lift_snd, lift_snd, lift_snd_assoc, lift_snd]
    rw [h1, hA, torusPt_torusChar, zpow_one]

/-- The algebraic action of the rank-two torus on the glued variety. -/
theorem exists_action
    (hA : ∀ (g : 𝟙_ (Over Sℂ) ⟶ (T₁).X) (y : ComplexPoint Y.over),
      lift g y ≫ ModObj.smul (M := (T₁).X) (X := Y.over) =
        torusPt (ULift.{0} (Fin 1)) g ⟨0⟩ • y) :
    ∃ m : ModObj (T₂).X G.gluedOver,
      (∀ (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (a : ℂ) (y : ComplexPoint Y.over),
        lift h (ptInl G a y) ≫ m.smul =
          ptInl G ((torusPt (ULift.{0} Bool) h ⟨false⟩ : ℂ) * a)
            (torusPt (ULift.{0} Bool) h ⟨true⟩ • y)) ∧
      (∀ (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (b : ℂ) (y : ComplexPoint Y.over),
        lift h (ptInr G b y) ≫ m.smul =
          ptInr G (((torusPt (ULift.{0} Bool) h ⟨false⟩)⁻¹ : ℂˣ) * b)
            ((torusPt (ULift.{0} Bool) h ⟨true⟩ * torusPt (ULift.{0} Bool) h ⟨false⟩ ^ (-k)) • y)) := by
  obtain ⟨α0, h0⟩ := exists_chartAct hA 1 0
  obtain ⟨α1, h1⟩ := exists_chartAct hA (-1) (-k)
  have : IsOpenImmersion jT.left := isOpenImmersion_jT
  have : Smooth (T₂).X.hom := smooth_torus_two
  have : Smooth G.gluedOver.hom := G.smooth_glued
  have : IsProper G.gluedOver.hom := G.isProper_glued
  have : Smooth ((T₂).X ⊗ G.gluedOver).hom := smooth_tensor_hom _ _
  have := isOpenImmersion_inlO G
  have := isOpenImmersion_inrO G
  have hi := whiskerLeft_isOpenImmersion_range (T₂).X (inlO G)
  have hj := whiskerLeft_isOpenImmersion_range (T₂).X (inrO G)
  have := hi.1
  have := hj.1
  have hdec : ∀ {W : Over Sℂ} (p : 𝟙_ (Over Sℂ) ⟶ W ⊗ (A1Over ⊗ Y.over)),
      p = lift (p ≫ fst _ _)
        (lift (a1Pt (a1Coord (p ≫ snd _ _ ≫ fst _ _))) (p ≫ snd _ _ ≫ snd _ _)) := by
    intro W p
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [lift_fst]
    · rw [lift_snd]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [lift_fst, Category.assoc]
        exact a1_point_ext (a1Coord_a1Pt _).symm
      · rw [lift_snd, Category.assoc]
  have hw : ∀ {A : Over Sℂ} (f : A ⟶ G.gluedOver) (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X)
      (x : 𝟙_ (Over Sℂ) ⟶ A), lift h x ≫ ((T₂).X ◁ f) = lift h (x ≫ f) :=
    fun f h x => lift_whiskerLeft _ _ _
  obtain ⟨act, ha, hb⟩ := exists_hom_of_immersions (X := G.gluedOver)
    ((T₂).X ◁ inlO G) ((T₂).X ◁ inrO G) (by
      apply Set.eq_univ_of_forall
      intro z
      have hz : (snd (T₂).X G.gluedOver).left z ∈
          Set.range (inlO G).left ∪ Set.range (inrO G).left := by
        rw [range_inlO_union_inrO]
        trivial
      rcases hz with hz | hz
      · exact Or.inl (hi.2 z hz)
      · exact Or.inr (hj.2 z hz))
    (α0 ≫ inlO G) (α1 ≫ inrO G) (by
      intro p q hpq
      have hh : p ≫ fst _ _ = q ≫ fst _ _ := by
        have := congrArg (· ≫ fst _ _) hpq
        simpa only [Category.assoc, whiskerLeft_fst] using this
      have he : ptInl G (a1Coord (p ≫ snd _ _ ≫ fst _ _)) (p ≫ snd _ _ ≫ snd _ _) =
          ptInr G (a1Coord (q ≫ snd _ _ ≫ fst _ _)) (q ≫ snd _ _ ≫ snd _ _) := by
        have := congrArg (· ≫ snd _ _) hpq
        simp only [Category.assoc, whiskerLeft_snd] at this
        have hp := congrArg (fun w => w ≫ snd _ _) (hdec p)
        have hq := congrArg (fun w => w ≫ snd _ _) (hdec q)
        simp only [lift_snd] at hp hq
        rw [← lift_a1Pt_inlO, ← lift_a1Pt_inrO, ← hp, ← hq, Category.assoc, Category.assoc]
        exact this
      obtain ⟨s, hs1, hs2, hs3⟩ := (ptInl_eq_ptInr_iff G hA _ _ _ _).mp he
      conv_lhs => rw [hdec p]
      conv_rhs => rw [hdec q]
      rw [← Category.assoc (lift _ _) α0, ← Category.assoc (lift _ _) α1, h0, h1, lift_a1Pt_inlO,
        lift_a1Pt_inrO, ← hh]
      refine (ptInl_eq_ptInr_iff G hA _ _ _ _).mpr
        ⟨torusPt (ULift.{0} Bool) (p ≫ fst _ _) ⟨false⟩ * s, ?_, ?_, ?_⟩
      · rw [hs1, zpow_one, Units.val_mul]
      · rw [hs2, zpow_neg_one, mul_inv, Units.val_mul]
      · rw [hs3, smul_smul, smul_smul, zpow_zero, mul_one, mul_zpow]
        congr 1
        ac_rfl)
  have fl : ∀ (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (a : ℂ) (y : ComplexPoint Y.over),
      lift h (ptInl G a y) ≫ act =
        ptInl G ((torusPt (ULift.{0} Bool) h ⟨false⟩ : ℂ) * a)
          (torusPt (ULift.{0} Bool) h ⟨true⟩ • y) := by
    intro h a y
    rw [← lift_a1Pt_inlO, ← hw, Category.assoc, ha, ← Category.assoc, h0, lift_a1Pt_inlO,
      zpow_one, zpow_zero, mul_one]
  have fr : ∀ (h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (b : ℂ) (y : ComplexPoint Y.over),
      lift h (ptInr G b y) ≫ act =
        ptInr G (((torusPt (ULift.{0} Bool) h ⟨false⟩)⁻¹ : ℂˣ) * b)
          ((torusPt (ULift.{0} Bool) h ⟨true⟩ * torusPt (ULift.{0} Bool) h ⟨false⟩ ^ (-k)) • y) := by
    intro h b y
    rw [← lift_a1Pt_inrO, ← hw, Category.assoc, hb, ← Category.assoc, h1, lift_a1Pt_inrO,
      zpow_neg_one]
  have fone : ∀ e : 𝟙_ (Over Sℂ) ⟶ G.gluedOver,
      lift (1 : 𝟙_ (Over Sℂ) ⟶ (T₂).X) e ≫ act = e := by
    intro e
    rcases exists_pt G e with ⟨a, y, rfl⟩ | ⟨b, y, rfl⟩
    · rw [fl, map_one]
      simp
    · rw [fr, map_one]
      simp
  have fmul : ∀ (g h : 𝟙_ (Over Sℂ) ⟶ (T₂).X) (e : 𝟙_ (Over Sℂ) ⟶ G.gluedOver),
      lift (g * h) e ≫ act = lift g (lift h e ≫ act) ≫ act := by
    intro g h e
    rcases exists_pt G e with ⟨a, y, rfl⟩ | ⟨b, y, rfl⟩
    · simp only [fl, map_mul, Pi.mul_apply, Units.val_mul, mul_assoc, mul_smul]
    · simp only [fr, map_mul, Pi.mul_apply, mul_inv, Units.val_mul, mul_assoc, smul_smul, mul_zpow]
      congr 2
      ac_rfl
  refine ⟨{ smul := act, one_smul := ?_, mul_smul := ?_ }, fl, fr⟩
  · have : Smooth (𝟙_ (Over Sℂ)).hom := inferInstanceAs (Smooth (𝟙 Sℂ))
    have : Smooth (𝟙_ (Over Sℂ) ⊗ G.gluedOver).hom := smooth_tensor_hom _ _
    refine hom_ext_points _ _ fun p => ?_
    change p ≫ (η[(T₂).X] ▷ G.gluedOver) ≫ act = p ≫ (λ_ G.gluedOver).hom
    have hp : p ≫ (η[(T₂).X] ▷ G.gluedOver) = lift 1 (p ≫ snd _ _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst, MonObj.one_eq_one]
        exact MonObj.comp_one _
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    rw [← Category.assoc, hp, fone, leftUnitor_hom]
  · have : Smooth ((T₂).X ⊗ (T₂).X).hom := smooth_tensor_hom _ _
    have : Smooth (((T₂).X ⊗ (T₂).X) ⊗ G.gluedOver).hom := smooth_tensor_hom _ _
    refine hom_ext_points _ _ fun p => ?_
    change p ≫ (μ[(T₂).X] ▷ G.gluedOver) ≫ act =
      p ≫ (α_ (T₂).X (T₂).X G.gluedOver).hom ≫ ((T₂).X ◁ act) ≫ act
    have hp : p ≫ (μ[(T₂).X] ▷ G.gluedOver) =
        lift ((p ≫ fst _ _ ≫ fst _ _) * (p ≫ fst _ _ ≫ snd _ _)) (p ≫ snd _ _) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [Category.assoc, whiskerRight_fst, lift_fst, Hom.mul_def, ← Category.assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · rw [lift_fst, Category.assoc]
        · rw [lift_snd, Category.assoc]
      · rw [Category.assoc, whiskerRight_snd, lift_snd]
    have hq : p ≫ (α_ (T₂).X (T₂).X G.gluedOver).hom ≫ ((T₂).X ◁ act) =
        lift (p ≫ fst _ _ ≫ fst _ _)
          (lift (p ≫ fst _ _ ≫ snd _ _) (p ≫ snd _ _) ≫ act) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, whiskerLeft_fst, lift_fst, associator_hom_fst]
      · simp only [Category.assoc, whiskerLeft_snd, lift_snd]
        rw [← Category.assoc (α_ (T₂).X (T₂).X G.gluedOver).hom (snd _ _), ← Category.assoc p]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · simp only [Category.assoc, associator_hom_snd_fst, lift_fst]
        · simp only [Category.assoc, associator_hom_snd_snd, lift_snd]
    rw [← Category.assoc, hp, fmul, ← hq]
    simp only [Category.assoc]

end HodgeAtoms.SeidelVarietyHelpers
