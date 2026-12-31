module

public import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.data
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.Concepts.mixed_associated_bundle_quotient_chart
public import HodgeAtoms.Nodes.Concepts.stable_map_mixed_evaluation_product
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.exists
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.smooth
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.transfer_exists
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.section
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.product_transfer
import HodgeAtoms.Nodes.change.geometric_borel_fundamental_solution_realization.exists_value.compatible_stages.overlap.evaluation_squares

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

/-- Two mixed evaluation spaces of the stable-map stack have a common scheme roof: the evaluation
squares over it are cartesian, its maps to the two targets are smooth of the expected dimensions,
and it has a section over the first target inducing the given map of torsors on orbits. -/
theorem exists_evaluation_roof
    (X : SmoothProjectiveComplexVariety) (T : Grp (Over S)) (hT : IsSplitTorusOver T)
    [ModObj T.X X.over] [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    {r : ℕ} (ρ : GTor(r) ⟶ T) {v d : ℤ} (a c : EdidinGrahamStablePair (K := ℂ) r v d)
    (Ya : Over a.pair.quotient.left) (Yc : Over c.pair.quotient.left)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint X.over))
    (covera : a.pair.torsorObject.E ⊗ X.over ⟶ (Over.map a.pair.quotient.hom).obj Ya)
    (coverc : c.pair.torsorObject.E ⊗ X.over ⟶ (Over.map c.pair.quotient.hom).obj Yc)
    (rep : (schemeActionEquivariantChowStack T X.over ρ).stack.val = CategoryTheory.Pseudofunctor.ofPresheaf.{1} (yoneda.obj X.over))
    (hAa : letI := a.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := a.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) a.pair.torsorObject.π Ya covera)
    (hAc : letI := c.pair.torsorObject.act
      IsAlgebraicAssociatedBundle (ModObj.smul (M := (GTor(r)).X) (X := c.pair.torsorObject.E))
        ((ρ.hom.hom ▷ X.over) ≫ ModObj.smul (M := T.X) (X := X.over)) c.pair.torsorObject.π Yc coverc)
    (yra : StackOver.Hom (a.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map a.pair.quotient.hom).obj Ya)))
    (yrc : StackOver.Hom (c.mixed (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action)) (Rep ((Over.map c.pair.quotient.hom).obj Yc)))
    (hya : ∀ V, ((yra.left.app V).toFunctor).IsEquivalence)
    (hyc : ∀ V, ((yrc.left.app V).toFunctor).IsEquivalence)
    (hba : yra.left.vcomp (schemeStackMap Ya.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) a.classifying).left)
    (hbc : yrc.left.vcomp (schemeStackMap Yc.hom) = (StackOver.twoFibreProductSnd (stackActionQuotientForget GTor(r)
      (schemeActionEquivariantChowStack T X.over ρ).stack
      (schemeActionEquivariantChowStack T X.over ρ).action) c.classifying).left)
    (hCa : MixedAssociatedBundleQuotientChart a (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep covera yra)
    (hCc : MixedAssociatedBundleQuotientChart c (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action X.over _ rep coverc yrc)
    [AlgebraicGeometry.IsIntegral Ya.left] [IsProper ((Over.map a.pair.quotient.hom).obj Ya).hom]
    (i : a.pair.torsorObject.E ⟶ c.pair.torsorObject.E) (j : a.pair.quotient ⟶ c.pair.quotient)
    (hi : letI := a.pair.torsorObject.act
      letI := c.pair.torsorObject.act
      γ[(GTor(r)).X, a.pair.torsorObject.E] ≫ i =
        ((GTor(r)).X ◁ i) ≫ γ[(GTor(r)).X, c.pair.torsorObject.E])
    (hj : a.pair.torsorObject.π ≫ j = i ≫ c.pair.torsorObject.π) :
    let Pa := (Over.map a.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Ya)
    let Pc := (Over.map c.pair.quotient.hom).obj (∏ᶜ fun _ : Fin n => Yc)
    let N := stableMapEquivariantChowStack X T hT n β ρ
    let m := stackActionQuotientForget GTor(r) N.stack N.action
    ∀ [IsSeparated Pa.hom] [QuasiCompact Pa.hom] [LocallyOfFiniteType Pa.hom]
      (eva : StackOver.Hom (a.mixed m) (Rep Pa)) (evc : StackOver.Hom (c.mixed m) (Rep Pc))
      (_ : eva.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Ya).hom) =
        (StackOver.twoFibreProductSnd m a.classifying).left)
      (_ : evc.left.vcomp (schemeStackMap (∏ᶜ fun _ : Fin n => Yc).hom) =
        (StackOver.twoFibreProductSnd m c.classifying).left)
      (_ : ∀ k : Fin n, eva.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Ya) k).left) =
        (stackActionMixedQuotientMapAlong GTor(r) N.stack N.action a.classifying
          (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action (stableMapChowEvaluation X T hT n β ρ k)).left.vcomp yra.left)
      (_ : ∀ k : Fin n, evc.left.vcomp (schemeStackMap (Pi.π (fun _ : Fin n => Yc) k).left) =
        (stackActionMixedQuotientMapAlong GTor(r) N.stack N.action c.classifying
          (schemeActionEquivariantChowStack T X.over ρ).stack (schemeActionEquivariantChowStack T X.over ρ).action (stableMapChowEvaluation X T hT n β ρ k)).left.vcomp yrc.left),
      ∃ (R : Over S) (p : R ⟶ Pa) (p' : R ⟶ Pc) (σ : Pa ⟶ R) (w : StackOver.Hom (a.common c m) (Rep R))
        (g : 𝟙_ (Over S) ⟶ (GTor(r)).X)
        (f : (Over.map a.pair.quotient.hom).obj Ya ⟶ (Over.map c.pair.quotient.hom).obj Yc),
        SmoothOfRelativeDimension c.pair.dimension p.left ∧
        SmoothOfRelativeDimension a.pair.dimension p'.left ∧
        IsSeparated R.hom ∧ QuasiCompact R.hom ∧ LocallyOfFiniteType R.hom ∧
        IsTwoCartesian (a.commonFst c m).left w.left eva.left (schemeStackMap p.left) ∧
        IsTwoCartesian (a.commonSnd c m).left w.left evc.left (schemeStackMap p'.left) ∧
        σ ≫ p = 𝟙 _ ∧
        covera ≫ f = lift (fst a.pair.torsorObject.E X.over ≫ i)
          (lift (toUnit _ ≫ g ≫ ρ.hom.hom) (snd a.pair.torsorObject.E X.over) ≫
            ModObj.smul (M := T.X) (X := X.over)) ≫ coverc ∧
        (σ ≫ p') ≫ (Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl : Pc ⟶ c.pair.quotient) =
          (Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl : Pa ⟶ a.pair.quotient) ≫ j ∧
        IsPullback (σ ≫ p')
          (Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl : Pa ⟶ a.pair.quotient)
          (Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl : Pc ⟶ c.pair.quotient) j ∧
        ∀ k : Fin n, (σ ≫ p') ≫ (Over.map c.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Yc) k) =
          (Over.map a.pair.quotient.hom).map (Pi.π (fun _ : Fin n => Ya) k) ≫ f := by
  intro Pa Pc N m _ _ _ eva evc hea hec hka hkc
  obtain ⟨O⟩ := exists_stablePairOverlap a c
  obtain ⟨hO₁, hO₂, hO₃, hO₄, hO₅⟩ := O.smooth
  obtain ⟨ψ, hψ⟩ := exists_isOverlapBundleTransfer X T ρ a c O Ya Yc yra yrc hya hyc hba hbc
  obtain ⟨τ, g, hτ, hτj, hcov⟩ := exists_overlap_section X T ρ a c O Ya Yc covera coverc rep hAa hAc
    yra yrc hya hyc hba hbc hCa hCc ψ hψ i j hi hj
  obtain ⟨R, p, p', πW, sq, sq', hk⟩ := exists_fibrePower_roof a c O n Ya Yc ψ (isOverlapBundleTransfer_iff.mp hψ).1
  obtain ⟨w, hw, hw'⟩ := exists_common_evaluation X T hT ρ a c O Ya Yc n β yra yrc hya hyc hba hbc ψ hψ
    R p p' πW sq sq' hk eva evc hea hec hka hkc
  let qa : Pa ⟶ a.pair.quotient := Over.homMk (∏ᶜ fun _ : Fin n => Ya).hom rfl
  let qc : Pc ⟶ c.pair.quotient := Over.homMk (∏ᶜ fun _ : Fin n => Yc).hom rfl
  let σ : Pa ⟶ R := sq.lift (𝟙 Pa) (qa ≫ τ) (by rw [Category.assoc, hτ, Category.comp_id, Category.id_comp])
  have hσ : σ ≫ p = 𝟙 Pa := sq.lift_fst _ _ _
  have hσW : σ ≫ πW = qa ≫ τ := sq.lift_snd _ _ _
  have hτl : τ.left ≫ O.fst.left = 𝟙 _ := by rw [← Over.comp_left, hτ]; rfl
  have hτjl : τ.left ≫ O.snd.left = j.left := by rw [← Over.comp_left, hτj]
  let l : Ya.left ⟶ pullback Ya.hom O.fst.left := pullback.lift (𝟙 Ya.left) (Ya.hom ≫ τ.left)
    (by rw [Category.assoc, hτl, Category.comp_id, Category.id_comp])
  have hl : (l ≫ ψ.hom ≫ pullback.fst _ _) ≫ Yc.hom = Ya.hom ≫ j.left := by
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc ψ.hom, (isOverlapBundleTransfer_iff.mp hψ).1,
      ← Category.assoc l, pullback.lift_snd, Category.assoc, hτjl]
  let f : (Over.map a.pair.quotient.hom).obj Ya ⟶ (Over.map c.pair.quotient.hom).obj Yc :=
    Over.homMk (l ≫ ψ.hom ≫ pullback.fst _ _) (by
      change (l ≫ ψ.hom ≫ pullback.fst _ _) ≫ Yc.hom ≫ c.pair.quotient.hom = Ya.hom ≫ a.pair.quotient.hom
      rw [← Category.assoc, hl, Category.assoc, Over.w j])
  have sql := sq.map (Over.forget S)
  have sql' := sq'.map (Over.forget S)
  have hp : SmoothOfRelativeDimension c.pair.dimension p.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension c.pair.dimension) sql.flip hO₁
  have hp' : SmoothOfRelativeDimension a.pair.dimension p'.left :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension a.pair.dimension) sql'.flip hO₂
  have hRW : R.hom = πW.left ≫ O.W.hom := (Over.w πW).symm
  have hR₁ : R.hom = p.left ≫ Pa.hom := (Over.w p).symm
  have hs₁ : IsSeparated O.fst.left := by
    have : IsSeparated (O.fst.left ≫ a.pair.quotient.hom) := by rw [Over.w O.fst]; exact hO₃
    exact IsSeparated.of_comp O.fst.left a.pair.quotient.hom
  have hs₂ : IsSeparated p.left := MorphismProperty.of_isPullback (P := @IsSeparated) sql.flip hs₁
  have := a.pair.separated
  have hc₁ : QuasiCompact O.fst.left := by
    have : QuasiCompact (O.fst.left ≫ a.pair.quotient.hom) := by rw [Over.w O.fst]; exact hO₄
    exact QuasiCompact.of_comp O.fst.left a.pair.quotient.hom
  have hc₂ : QuasiCompact p.left := MorphismProperty.of_isPullback (P := @QuasiCompact) sql.flip hc₁
  have hfp : LocallyOfFiniteType p.left := by
    have : Smooth p.left := SmoothOfRelativeDimension.smooth c.pair.dimension p.left
    infer_instance
  refine ⟨R, p, p', σ, w, g, f, hp, hp', by rw [hR₁]; infer_instance, by rw [hR₁]; infer_instance,
    by rw [hR₁]; infer_instance, hw, hw', hσ, ?_, ?_, ?_, fun k => ?_⟩
  · ext1
    exact hcov
  · rw [Category.assoc, sq'.w, ← Category.assoc, hσW, Category.assoc, hτj]
  · have big : IsPullback (σ ≫ p) qa qa (τ ≫ O.fst) := by
      rw [hσ, hτ]
      exact IsPullback.of_horiz_isIso ⟨by simp⟩
    have small : IsPullback σ qa πW τ := IsPullback.of_right big hσW sq
    simpa only [hτj] using small.paste_horiz sq'
  · ext1
    let h : R.left ⟶ pullback Ya.hom O.fst.left := pullback.lift
      (p.left ≫ (Pi.π (fun _ : Fin n => Ya) k).left) πW.left (by
        rw [Category.assoc, Over.w]
        exact sql.w)
    have h₁ := hk k h (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
    have h₂ : σ.left ≫ h = (Pi.π (fun _ : Fin n => Ya) k).left ≫ l := by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.comp_id,
          ← Category.assoc, ← Over.comp_left, hσ]
        exact Category.id_comp _
      · rw [Category.assoc, Category.assoc, pullback.lift_snd, pullback.lift_snd, ← Category.assoc,
          Over.w, ← Over.comp_left, hσW]
        rfl
    change (σ.left ≫ p'.left) ≫ (Pi.π (fun _ : Fin n => Yc) k).left =
      (Pi.π (fun _ : Fin n => Ya) k).left ≫ l ≫ ψ.hom ≫ pullback.fst _ _
    rw [Category.assoc, ← h₁, ← Category.assoc, h₂, Category.assoc]

end HodgeAtoms.Stack
