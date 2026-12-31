module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_diff
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
public import TauCeti.AlgebraicGeometry.Descent.Gluing
public import TauCeti.AlgebraicGeometry.Descent.QuasiAffine
public import StacksFrontier.AlgebraicGeometry.Descent.QuasiAffineFpqcDescent
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_map.api

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open scoped MonObj TauCeti

namespace HodgeAtoms

universe u

/-- For an fppf torsor `U ⟶ B` under a group scheme `G` and a `G`-scheme `X`, there is an
algebraic associated bundle `U ⊗_G X` over `B` whenever `U ×_S X` is quasi-affine. -/
theorem exists_associatedBundle_of_isQuasiAffine
    {S : Scheme.{u}} {G U B X : Over S} [GrpObj G] [ModObj G U] [ModObj G X]
    (π : U ⟶ B) [HodgeAtoms.Stack.IsFppfGTorsor (G := G) π]
    [IsAffineHom G.hom] (hXq : Stacks.AlgebraicGeometry.IsQuasiAffineHom X.hom) :
    ∃ (R : Over B.left) (cover : U ⊗ X ⟶ (Over.map B.hom).obj R),
      IsAlgebraicAssociatedBundle
        (ModObj.smul (M := G) (X := U))
        (ModObj.smul (M := G) (X := X)) π R cover := by
  let S0 := B.left
  let p : U.left ⟶ S0 := π.left
  let V : Over U.left := Over.mk (fst U X).left
  let AD : Scheme.{u} := pullback p (V.hom ≫ p)
  let sMap : AD ⟶ U.left := pullback.fst p (V.hom ≫ p)
  let xMap : AD ⟶ V.left := pullback.snd p (V.hom ≫ p)
  let AD_over : Over S := Over.mk (sMap ≫ U.hom)
  have hAD : xMap ≫ (U ⊗ X).hom = sMap ≫ U.hom := by
    have hp : p ≫ B.hom = U.hom := π.w
    have hcond : sMap ≫ p = xMap ≫ (V.hom ≫ p) := pullback.condition
    have h1 : (U ⊗ X).hom = V.hom ≫ U.hom := by
      change (U ⊗ X).hom = (fst U X).left ≫ U.hom
      exact (fst U X).w.symm
    rw [h1]
    calc xMap ≫ (V.hom ≫ U.hom)
        = xMap ≫ (V.hom ≫ (p ≫ B.hom)) := by rw [hp]
      _ = (xMap ≫ (V.hom ≫ p)) ≫ B.hom := by simp only [Category.assoc]
      _ = (sMap ≫ p) ≫ B.hom := by rw [← hcond]
      _ = sMap ≫ U.hom := by rw [Category.assoc, hp]
  let sPoint : AD_over ⟶ U := Over.homMk sMap rfl
  let uPoint : AD_over ⟶ U :=
    Over.homMk (xMap ≫ (fst U X).left) (by
      change (xMap ≫ (fst U X).left) ≫ U.hom = sMap ≫ U.hom
      rw [Category.assoc, (fst U X).w]
      exact hAD)
  let xPoint : AD_over ⟶ X :=
    Over.homMk (xMap ≫ (snd U X).left) (by
      change (xMap ≫ (snd U X).left) ≫ X.hom = sMap ≫ U.hom
      rw [Category.assoc, (snd U X).w]
      exact hAD)
  let xMapOver : AD_over ⟶ U ⊗ X :=
    Over.homMk xMap (by
      change xMap ≫ (U ⊗ X).hom = sMap ≫ U.hom
      exact hAD)
  have hxu : xMapOver ≫ fst U X = uPoint := by
    apply Over.OverMorphism.ext
    rfl
  have hxx : xMapOver ≫ snd U X = xPoint := by
    apply Over.OverMorphism.ext
    rfl
  have hEq : sPoint ≫ π = uPoint ≫ π := by
    apply Over.OverMorphism.ext
    change sMap ≫ π.left = (xMap ≫ (fst U X).left) ≫ π.left
    rw [Category.assoc]
    exact pullback.condition
  let g : AD_over ⟶ G := HodgeAtoms.Stack.torsorDiff π uPoint sPoint hEq
  let twistedX : AD_over ⟶ X :=
    lift g xPoint ≫ ModObj.smul (M := G) (X := X)
  let actOver : AD_over ⟶ U ⊗ X := lift sPoint twistedX
  let k : V.left ⟶ AD := pullback.lift V.hom (𝟙 V.left) (by simp only [Category.id_comp])
  let kV : U ⊗ X ⟶ AD_over :=
    Over.homMk k
      (by
        change k ≫ sMap ≫ U.hom = (U ⊗ X).hom
        rw [← Category.assoc, show k ≫ sMap = V.hom from pullback.lift_fst _ _ _]
        exact (fst U X).w)
  have hksu : kV ≫ sPoint = kV ≫ uPoint := by
    apply Over.OverMorphism.ext
    change k ≫ sMap = k ≫ (xMap ≫ (fst U X).left)
    calc k ≫ sMap = V.hom := pullback.lift_fst _ _ _
      _ = (fst U X).left := rfl
      _ = 𝟙 V.left ≫ (fst U X).left := (Category.id_comp _).symm
      _ = (k ≫ xMap) ≫ (fst U X).left := by
            rw [show k ≫ xMap = 𝟙 V.left from pullback.lift_snd _ _ _]
      _ = k ≫ (xMap ≫ (fst U X).left) := Category.assoc _ _ _
  have hkg : kV ≫ g = 1 := by
    have hstep : kV ≫ g = HodgeAtoms.Stack.torsorDiff π (kV ≫ uPoint) (kV ≫ sPoint)
        (by simp only [Category.assoc]; rw [hEq]) :=
      HodgeAtoms.Stack.comp_torsorDiff π kV uPoint sPoint hEq
    rw [hstep]
    have hg : (1 : U ⊗ X ⟶ G) • (kV ≫ uPoint) = kV ≫ sPoint := by
      rw [show (1 : U ⊗ X ⟶ G) • (kV ≫ uPoint) = kV ≫ uPoint from one_smul _ _]
      exact hksu.symm
    exact (HodgeAtoms.Stack.eq_torsorDiff π (kV ≫ uPoint) (kV ≫ sPoint) _ 1 hg).symm
  have hktwist : kV ≫ twistedX = kV ≫ xPoint := by
    change kV ≫ (lift g xPoint ≫ ModObj.smul (M := G) (X := X)) = kV ≫ xPoint
    rw [← Category.assoc]
    have hlift : kV ≫ lift g xPoint = lift (kV ≫ g) (kV ≫ xPoint) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
      · simp only [Category.assoc, lift_snd]
    rw [hlift, hkg]
    change (1 : U ⊗ X ⟶ G) • (kV ≫ xPoint) = kV ≫ xPoint
    exact one_smul _ _
  have hactHom : actOver.left ≫ (fst U X).left = sMap := by
    rw [← Over.comp_left, lift_fst]
    rfl
  have hactX : actOver.left ≫ (fst U X).left = sMap := hactHom
  have hactY : actOver.left ≫ (snd U X).left = twistedX.left := by
    rw [← Over.comp_left, lift_snd]
  let D : TauCeti.DescentDatum p V :=
    { act := actOver.left
      act_hom := by
        change actOver.left ≫ (fst U X).left = sMap
        rw [← Over.comp_left, lift_fst]
        rfl
      lift_act := by
        apply pullback.hom_ext
        · change (k ≫ actOver.left) ≫ (fst U X).left =
              (𝟙 V.left) ≫ (fst U X).left
          rw [Category.assoc]
          have hs : actOver.left ≫ (fst U X).left = sMap := by
            rw [← Over.comp_left, lift_fst]; rfl
          rw [hs]
          change k ≫ sMap = 𝟙 V.left ≫ (fst U X).left
          rw [pullback.lift_fst, Category.id_comp]
          rfl
        · change (k ≫ actOver.left) ≫ (snd U X).left =
              (𝟙 V.left) ≫ (snd U X).left
          rw [Category.assoc]
          have hs : actOver.left ≫ (snd U X).left = twistedX.left := by
            rw [← Over.comp_left, lift_snd]
          rw [hs]
          have hkl : k ≫ twistedX.left = k ≫ xPoint.left :=
            congrArg Over.Hom.left hktwist
          rw [hkl]
          change k ≫ xMap ≫ (snd U X).left = 𝟙 V.left ≫ (snd U X).left
          rw [← Category.assoc, show k ≫ xMap = 𝟙 V.left from pullback.lift_snd _ _ _]
      act_assoc := by
        let q : AD ⟶ S0 := sMap ≫ p
        let TT : Scheme.{u} := pullback p q
        let TT_over : Over S := Over.mk (pullback.fst p q ≫ U.hom)
        let adT : TT_over ⟶ AD_over :=
          Over.homMk (pullback.snd p q) (by
            change (pullback.snd p q ≫ sMap) ≫ U.hom = pullback.fst p q ≫ U.hom
            have hcond : pullback.fst p q ≫ p = pullback.snd p q ≫ q := pullback.condition
            calc (pullback.snd p q ≫ sMap) ≫ U.hom
                = (pullback.snd p q ≫ sMap) ≫ (p ≫ B.hom) := by rw [π.w]
              _ = (pullback.snd p q ≫ (sMap ≫ p)) ≫ B.hom := by
                    simp only [Category.assoc]
              _ = (pullback.snd p q ≫ q) ≫ B.hom := rfl
              _ = (pullback.fst p q ≫ p) ≫ B.hom := by rw [← hcond]
              _ = pullback.fst p q ≫ (p ≫ B.hom) := by simp only [Category.assoc]
              _ = pullback.fst p q ≫ U.hom := by rw [π.w])
        let aMap : TT ⟶ AD :=
          pullback.lift (pullback.fst p q) (pullback.snd p q ≫ xMap) (by
            calc pullback.fst p q ≫ p
                = pullback.snd p q ≫ q := pullback.condition
              _ = pullback.snd p q ≫ (sMap ≫ p) := rfl
              _ = pullback.snd p q ≫ (xMap ≫ (V.hom ≫ p)) := by
                    rw [← pullback.condition (f := p) (g := V.hom ≫ p)]
              _ = (pullback.snd p q ≫ xMap) ≫ (V.hom ≫ p) :=
                    (Category.assoc _ _ _).symm)
        let bMap : TT ⟶ AD :=
          pullback.lift (pullback.fst p q) (pullback.snd p q ≫ actOver.left) (by
            calc pullback.fst p q ≫ p
                = pullback.snd p q ≫ q := pullback.condition
              _ = pullback.snd p q ≫ (sMap ≫ p) := rfl
              _ = pullback.snd p q ≫ ((actOver.left ≫ (fst U X).left) ≫ p) := by
                    rw [hactX]
              _ = (pullback.snd p q ≫ actOver.left) ≫ ((fst U X).left ≫ p) := by
                    simp only [Category.assoc])
        let aOver : TT_over ⟶ AD_over :=
          Over.homMk aMap (by
            change (aMap ≫ sMap) ≫ U.hom = pullback.fst p q ≫ U.hom
            rw [show aMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _])
        let bOver : TT_over ⟶ AD_over :=
          Over.homMk bMap (by
            change (bMap ≫ sMap) ≫ U.hom = pullback.fst p q ≫ U.hom
            rw [show bMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _])
        have htwist_nat {Z : Over S} (z : Z ⟶ AD_over) :
            z ≫ twistedX =
              lift (HodgeAtoms.Stack.torsorDiff (G := G) π (z ≫ uPoint) (z ≫ sPoint)
                (by simp only [Category.assoc]; rw [hEq])) (z ≫ xPoint) ≫
                ModObj.smul (M := G) (X := X) := by
          change z ≫ (lift g xPoint ≫ ModObj.smul (M := G) (X := X)) = _
          rw [← Category.assoc]
          have hlift : z ≫ lift g xPoint = lift (z ≫ g) (z ≫ xPoint) := by
            refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
            · simp only [Category.assoc, lift_fst]
            · simp only [Category.assoc, lift_snd]
          have hzg : z ≫ g = HodgeAtoms.Stack.torsorDiff (G := G) π
              (z ≫ uPoint) (z ≫ sPoint)
              (by simp only [Category.assoc]; rw [hEq]) :=
            HodgeAtoms.Stack.comp_torsorDiff (G := G) π z uPoint sPoint hEq
          rw [hlift, hzg]
        have hxs1 : bOver ≫ sPoint = aOver ≫ sPoint := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, bOver, aOver, Over.homMk_left, sPoint]
          rw [show bMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _,
            show aMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _]
        have hbu : bOver ≫ uPoint = adT ≫ sPoint := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, bOver, adT, Over.homMk_left, uPoint, sPoint]
          rw [← Category.assoc]
          rw [show bMap ≫ xMap = pullback.snd p q ≫ actOver.left from pullback.lift_snd _ _ _]
          rw [Category.assoc, hactX]
        have hau : aOver ≫ uPoint = adT ≫ uPoint := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, aOver, adT, Over.homMk_left, uPoint]
          rw [← Category.assoc]
          rw [show aMap ≫ xMap = pullback.snd p q ≫ xMap from pullback.lift_snd _ _ _]
          rw [Category.assoc]
        have hax : aOver ≫ xPoint = adT ≫ xPoint := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, aOver, adT, Over.homMk_left, xPoint]
          rw [← Category.assoc]
          rw [show aMap ≫ xMap = pullback.snd p q ≫ xMap from pullback.lift_snd _ _ _]
          rw [Category.assoc]
        have hb_ad : bOver ≫ xPoint = adT ≫ twistedX := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, bOver, adT, Over.homMk_left, xPoint]
          rw [← Category.assoc]
          rw [show bMap ≫ xMap = pullback.snd p q ≫ actOver.left from pullback.lift_snd _ _ _]
          rw [Category.assoc, hactY]
        have hTT_s : (aOver ≫ sPoint) ≫ π = (adT ≫ sPoint) ≫ π := by
          apply Over.OverMorphism.ext
          simp only [Over.comp_left, aOver, adT, Over.homMk_left, sPoint]
          rw [show aMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _]
          calc pullback.fst p q ≫ p = pullback.snd p q ≫ q := pullback.condition
            _ = pullback.snd p q ≫ (sMap ≫ p) := rfl
            _ = (pullback.snd p q ≫ sMap) ≫ p := (Category.assoc _ _ _).symm
        have hEq_adT : (adT ≫ sPoint) ≫ π = (adT ≫ uPoint) ≫ π := by
          simpa only [Category.assoc] using congrArg (fun f => adT ≫ f) hEq
        have hTT_us : (aOver ≫ sPoint) ≫ π = (adT ≫ uPoint) ≫ π :=
          hTT_s.trans hEq_adT
        have hb_d : (bOver ≫ sPoint) ≫ π = (bOver ≫ uPoint) ≫ π := by
          simpa only [Category.assoc] using congrArg (fun f => bOver ≫ f) hEq
        have hgb : bOver ≫ g =
            HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ sPoint) (aOver ≫ sPoint) hTT_s := by
          refine (HodgeAtoms.Stack.comp_torsorDiff (G := G) π bOver uPoint sPoint hEq).trans ?_
          have hgval : HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ sPoint)
                (aOver ≫ sPoint) hTT_s • (bOver ≫ uPoint) = bOver ≫ sPoint := by
            rw [hbu, hxs1]
            exact HodgeAtoms.Stack.torsorDiff_smul (G := G) π (adT ≫ sPoint) (aOver ≫ sPoint) hTT_s
          exact (HodgeAtoms.Stack.eq_torsorDiff (G := G) π (bOver ≫ uPoint) (bOver ≫ sPoint)
            hb_d _ hgval).symm
        have ha_eq : aOver ≫ g =
            HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ uPoint) (aOver ≫ sPoint) hTT_us := by
          refine (HodgeAtoms.Stack.comp_torsorDiff (G := G) π aOver uPoint sPoint hEq).trans ?_
          have hgval : HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ uPoint)
                (aOver ≫ sPoint) hTT_us • (aOver ≫ uPoint) = aOver ≫ sPoint := by
            rw [hau]
            exact HodgeAtoms.Stack.torsorDiff_smul (G := G) π (adT ≫ uPoint) (aOver ≫ sPoint) hTT_us
          exact (HodgeAtoms.Stack.eq_torsorDiff (G := G) π (aOver ≫ uPoint) (aOver ≫ sPoint)
            _ _ hgval).symm
        have htw : bOver ≫ twistedX = aOver ≫ twistedX := by
          rw [htwist_nat bOver, htwist_nat aOver]
          have hpt_b : HodgeAtoms.Stack.torsorDiff (G := G) π (bOver ≫ uPoint)
              (bOver ≫ sPoint) _ = bOver ≫ g :=
            (HodgeAtoms.Stack.comp_torsorDiff (G := G) π bOver uPoint sPoint hEq).symm
          have hpt_a : HodgeAtoms.Stack.torsorDiff (G := G) π (aOver ≫ uPoint)
              (aOver ≫ sPoint) _ = aOver ≫ g :=
            (HodgeAtoms.Stack.comp_torsorDiff (G := G) π aOver uPoint sPoint hEq).symm
          rw [hpt_b, hpt_a]
          change (bOver ≫ g) • (bOver ≫ xPoint) = (aOver ≫ g) • (aOver ≫ xPoint)
          rw [hgb, ha_eq, show bOver ≫ xPoint = adT ≫ twistedX from hb_ad, htwist_nat adT]
          rw [show aOver ≫ xPoint = adT ≫ xPoint from hax]
          change HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ sPoint) (aOver ≫ sPoint) hTT_s •
              ((HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ uPoint)
                (adT ≫ sPoint) (by simp only [Category.assoc]; rw [hEq])) • (adT ≫ xPoint)) =
            HodgeAtoms.Stack.torsorDiff (G := G) π (adT ≫ uPoint) (aOver ≫ sPoint) hTT_us •
              (adT ≫ xPoint)
          rw [← mul_smul]
          congr 1
          exact HodgeAtoms.Stack.torsorDiff_mul (G := G) π (adT ≫ uPoint) (adT ≫ sPoint)
            (aOver ≫ sPoint) hEq_adT hTT_s
        have hfinal : bMap ≫ actOver.left = aMap ≫ actOver.left := by
          apply pullback.hom_ext
          · change (bMap ≫ actOver.left) ≫ (fst U X).left =
                (aMap ≫ actOver.left) ≫ (fst U X).left
            rw [Category.assoc, Category.assoc, hactX]
            rw [show bMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _]
            rw [show aMap ≫ sMap = pullback.fst p q from pullback.lift_fst _ _ _]
          · change (bMap ≫ actOver.left) ≫ (snd U X).left =
                (aMap ≫ actOver.left) ≫ (snd U X).left
            rw [Category.assoc, Category.assoc, hactY]
            exact congrArg Over.Hom.left htw
        change bMap ≫ actOver.left = aMap ≫ actOver.left
        exact hfinal }
  have hpAff : IsAffineHom p := HodgeAtoms.Stack.fppfTorsor_isAffineHom (G := G) π
  have hpFlat : Flat p := HodgeAtoms.Stack.IsFppfGTorsor.isFlat (G := G) (π := π)
  have hpSurj : Surjective p := HodgeAtoms.Stack.IsFppfGTorsor.isSurjective (G := G) (π := π)
  have hVq : Stacks.AlgebraicGeometry.IsQuasiAffineHom V.hom := by
    change Stacks.AlgebraicGeometry.IsQuasiAffineHom (fst U X).left
    exact MorphismProperty.of_isPullback (P := @Stacks.AlgebraicGeometry.IsQuasiAffineHom)
      (IsPullback.of_hasPullback U.hom X.hom).flip hXq
  have heff : ∃ (R : Over S0)
      (f : TauCeti.DescentDatum.Hom (TauCeti.DescentDatum.baseChange p R) D),
      IsIso f.hom := by
    refine TauCeti.DescentDatum.exists_baseChange_hom_isIso_of_forall_affineOpens_pullbackAlong
      (p := p) (D := D) ?_
    intro U
    let q := U.val.ι
    let pU : pullback q p ⟶ U.val.toScheme := pullback.fst q p
    haveI hpUaff : IsAffineHom pU :=
      MorphismProperty.of_isPullback (P := @IsAffineHom)
        (IsPullback.of_hasPullback q p).flip hpAff
    haveI hUaff : IsAffine U.val.toScheme := inferInstance
    haveI hSaff : IsAffine (pullback q p) := isAffine_of_isAffineHom (f := pU)
    have hSq : Scheme.IsQuasiAffine (pullback q p) := inferInstance
    have hpUflat : Flat pU :=
      MorphismProperty.of_isPullback (P := @Flat) (IsPullback.of_hasPullback q p).flip hpFlat
    have hpUsurj : Surjective pU :=
      MorphismProperty.of_isPullback (P := @Surjective)
        (IsPullback.of_hasPullback q p).flip hpSurj
    haveI hcarrier_qaff : Stacks.AlgebraicGeometry.IsQuasiAffineHom
        (TauCeti.DescentDatum.pullbackAlongObj (p := p) q V).hom := by
      change Stacks.AlgebraicGeometry.IsQuasiAffineHom (pullback.snd V.hom (pullback.snd q p))
      exact MorphismProperty.of_isPullback
        (P := @Stacks.AlgebraicGeometry.IsQuasiAffineHom)
        (IsPullback.of_hasPullback V.hom (pullback.snd q p)) hVq
    haveI hSq' : Scheme.IsQuasiAffine (pullback q p) := hSq
    have hEqaff : Scheme.IsQuasiAffine
        (TauCeti.DescentDatum.pullbackAlongObj (p := p) q V).left :=
      Stacks.AlgebraicGeometry.Scheme.IsQuasiAffine.of_isQuasiAffineHom
        (TauCeti.DescentDatum.pullbackAlongObj (p := p) q V).hom
    obtain ⟨Y₀, _, f, hf⟩ :=
      TauCeti.DescentDatum.exists_isQuasiAffine_baseChange_hom_isIso
        (p := pU) (D.pullbackAlong q)
    exact ⟨Y₀, f, hf⟩
  obtain ⟨R, fIso, hfIso⟩ := heff
  let e : V ≅ (Over.pullback p).obj R := (asIso fIso.hom).symm
  let coverLeft : V.left ⟶ R.left :=
    e.hom.left ≫ pullback.fst R.hom p
  have hcover_w : coverLeft ≫ R.hom ≫ B.hom = (U ⊗ X).hom := by
    have hew : e.hom.left ≫ pullback.snd R.hom p = V.hom := by
      have := Over.w e.hom
      simpa only [Over.pullback_obj_hom] using this
    calc coverLeft ≫ R.hom ≫ B.hom
        = e.hom.left ≫ (pullback.fst R.hom p ≫ R.hom) ≫ B.hom := by
            simp only [coverLeft, Category.assoc]
      _ = e.hom.left ≫ (pullback.snd R.hom p ≫ p) ≫ B.hom := by
            rw [pullback.condition]
      _ = (e.hom.left ≫ pullback.snd R.hom p) ≫ (p ≫ B.hom) := by
            simp only [Category.assoc]
      _ = V.hom ≫ (p ≫ B.hom) := by rw [hew]
      _ = V.hom ≫ U.hom := by rw [π.w]
      _ = (fst U X).left ≫ U.hom := rfl
      _ = (U ⊗ X).hom := (fst U X).w
  let cover : U ⊗ X ⟶ (Over.map B.hom).obj R := Over.homMk coverLeft hcover_w
  have hcover_inv_AD : xMap ≫ coverLeft = D.act ≫ coverLeft := by
    let α := fIso.inv
    have hαhom : α.hom.left = e.hom.left := by
      have h1 : α.hom = e.hom := by
        simp only [α, e, TauCeti.DescentDatum.Hom.inv_hom]
        rfl
      rw [h1]
    have hmap_snd :
        pullback.map p (V.hom ≫ p) p
            (((Over.pullback p).obj R).hom ≫ p)
            (𝟙 U.left) α.hom.left (𝟙 S0) (by simp) (by simp) ≫
          pullback.snd p (((Over.pullback p).obj R).hom ≫ p) =
        pullback.snd p (V.hom ≫ p) ≫ α.hom.left := by
      simp only [pullback.map, pullback.lift_snd, Category.comp_id]
    have hma := α.map_act
    have hma' := congrArg (fun f => f ≫ pullback.fst R.hom p) hma
    rw [Category.assoc] at hma'
    rw [TauCeti.DescentDatum.baseChange_act_fst] at hma'
    rw [← Category.assoc] at hma'
    rw [hmap_snd] at hma'
    calc xMap ≫ coverLeft
        = pullback.snd p (V.hom ≫ p) ≫ (e.hom.left ≫ pullback.fst R.hom p) := rfl
      _ = (pullback.snd p (V.hom ≫ p) ≫ α.hom.left) ≫ pullback.fst R.hom p := by
            rw [Category.assoc, hαhom]
      _ = (D.act ≫ α.hom.left) ≫ pullback.fst R.hom p := hma'
      _ = D.act ≫ coverLeft := by rw [Category.assoc, hαhom]
  let sMapG : G ⊗ (U ⊗ X) ⟶ U :=
    lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ fst U X) ≫ ModObj.smul (M := G) (X := U)
  let xMapG : G ⊗ (U ⊗ X) ⟶ X :=
    lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ snd U X) ≫ ModObj.smul (M := G) (X := X)
  let diagAction : G ⊗ (U ⊗ X) ⟶ U ⊗ X := lift sMapG xMapG
  have hwhisk_fst : G ◁ fst U X =
      lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ fst U X) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
  have hwhisk_snd : G ◁ snd U X =
      lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ snd U X) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, whiskerLeft_fst]
    · simp only [Category.assoc, lift_snd, whiskerLeft_snd]
  have hsact : sMapG ≫ π = (snd G (U ⊗ X) ≫ fst U X) ≫ π := by
    change ((lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ fst U X)) ≫
      ModObj.smul (M := G) (X := U)) ≫ π = _
    rw [Category.assoc]
    have hact := (inferInstance : HodgeAtoms.Stack.IsFppfGTorsor
      (G := G) (T := B) (E := U) π).actOver
    rw [hact]
    rw [← Category.assoc, lift_snd]
  let ψAD : (G ⊗ (U ⊗ X)).left ⟶ AD :=
    pullback.lift sMapG.left (snd G (U ⊗ X)).left (by
      change Over.Hom.left sMapG ≫ Over.Hom.left π =
        Over.Hom.left (snd G (U ⊗ X)) ≫ Over.Hom.left (fst U X) ≫ Over.Hom.left π
      exact congrArg Over.Hom.left hsact)
  let ψOver : G ⊗ (U ⊗ X) ⟶ AD_over :=
    Over.homMk ψAD (by
      change (ψAD ≫ sMap) ≫ U.hom = (G ⊗ (U ⊗ X)).hom
      rw [show ψAD ≫ sMap = sMapG.left from pullback.lift_fst _ _ _]
      exact Over.w sMapG)
  have hψx : ψOver ≫ xMapOver = snd G (U ⊗ X) := by
    apply Over.OverMorphism.ext
    change ψAD ≫ xMap = (snd G (U ⊗ X)).left
    exact pullback.lift_snd _ _ _
  have hψs : ψOver ≫ sPoint = sMapG := by
    apply Over.OverMorphism.ext
    change ψAD ≫ sMap = sMapG.left
    exact pullback.lift_fst _ _ _
  have hψu : ψOver ≫ uPoint = snd G (U ⊗ X) ≫ fst U X := by
    calc ψOver ≫ uPoint = ψOver ≫ (xMapOver ≫ fst U X) := by rw [hxu]
      _ = (ψOver ≫ xMapOver) ≫ fst U X := (Category.assoc _ _ _).symm
      _ = (snd G (U ⊗ X)) ≫ fst U X := by rw [hψx]
  have hψp : ψOver ≫ xPoint = snd G (U ⊗ X) ≫ snd U X := by
    calc ψOver ≫ xPoint = ψOver ≫ (xMapOver ≫ snd U X) := by rw [hxx]
      _ = (ψOver ≫ xMapOver) ≫ snd U X := (Category.assoc _ _ _).symm
      _ = (snd G (U ⊗ X)) ≫ snd U X := by rw [hψx]
  have hψg : ψOver ≫ g = fst G (U ⊗ X) := by
    have hcomp := HodgeAtoms.Stack.comp_torsorDiff (G := G) π ψOver uPoint sPoint hEq
    have hmul : (fst G (U ⊗ X)) • (ψOver ≫ uPoint) = ψOver ≫ sPoint := by
      rw [hψs, hψu]
      change lift (fst G (U ⊗ X)) (snd G (U ⊗ X) ≫ fst U X) ≫
        ModObj.smul (M := G) (X := U) = sMapG
      rfl
    have huniq : fst G (U ⊗ X) =
        HodgeAtoms.Stack.torsorDiff (G := G) π (ψOver ≫ uPoint) (ψOver ≫ sPoint)
          (by simp only [Category.assoc]; rw [hEq]) :=
      HodgeAtoms.Stack.eq_torsorDiff (G := G) π (ψOver ≫ uPoint) (ψOver ≫ sPoint)
        (by simp only [Category.assoc]; rw [hEq]) (fst G (U ⊗ X)) hmul
    exact hcomp.trans huniq.symm
  have hψtwist : ψOver ≫ twistedX = xMapG := by
    change ψOver ≫ (lift g xPoint ≫ ModObj.smul (M := G) (X := X)) = xMapG
    rw [← Category.assoc]
    have hlift : ψOver ≫ lift g xPoint = lift (ψOver ≫ g) (ψOver ≫ xPoint) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, lift_fst]
      · simp only [Category.assoc, lift_snd]
    rw [hlift, hψg, hψp]
  have hψact : ψOver ≫ actOver = diagAction := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · change (ψOver ≫ actOver) ≫ fst U X = diagAction ≫ fst U X
      have h1 : actOver ≫ fst U X = sPoint := by simp only [actOver, lift_fst]
      have hR : diagAction ≫ fst U X = sMapG := by simp only [diagAction, lift_fst]
      calc (ψOver ≫ actOver) ≫ fst U X
          = ψOver ≫ (actOver ≫ fst U X) := Category.assoc _ _ _
        _ = ψOver ≫ sPoint := by rw [h1]
        _ = sMapG := hψs
        _ = diagAction ≫ fst U X := hR.symm
    · change (ψOver ≫ actOver) ≫ snd U X = diagAction ≫ snd U X
      have h1 : actOver ≫ snd U X = twistedX := by simp only [actOver, lift_snd]
      have hR : diagAction ≫ snd U X = xMapG := by simp only [diagAction, lift_snd]
      calc (ψOver ≫ actOver) ≫ snd U X
          = ψOver ≫ (actOver ≫ snd U X) := Category.assoc _ _ _
        _ = ψOver ≫ twistedX := by rw [h1]
        _ = xMapG := hψtwist
        _ = diagAction ≫ snd U X := hR.symm
  refine ⟨R, cover, ?_⟩
  rw [isAlgebraicAssociatedBundle_iff]
  refine ⟨?_, ?_⟩
  · -- pullback square
    have hew : e.hom.left ≫ pullback.snd R.hom p = V.hom := by
      have := Over.w e.hom
      simpa only [Over.pullback_obj_hom] using this
    have hcomm : coverLeft ≫ R.hom = (fst U X).left ≫ p := by
      change coverLeft ≫ R.hom = V.hom ≫ p
      calc coverLeft ≫ R.hom
          = (e.hom.left ≫ pullback.fst R.hom p) ≫ R.hom := rfl
        _ = e.hom.left ≫ (pullback.fst R.hom p ≫ R.hom) := Category.assoc _ _ _
        _ = e.hom.left ≫ (pullback.snd R.hom p ≫ p) := by rw [pullback.condition]
        _ = (e.hom.left ≫ pullback.snd R.hom p) ≫ p := (Category.assoc _ _ _).symm
        _ = V.hom ≫ p := by rw [hew]
    have hpbScheme : IsPullback coverLeft (fst U X).left R.hom p := by
      refine IsPullback.of_iso_pullback ⟨hcomm⟩ (asIso e.hom.left) rfl ?_
      exact hew
    refine (IsPullback.map_iff (Over.forget S) ?_).mp ?_
    · apply Over.OverMorphism.ext
      exact hcomm
    · simpa only [Over.forget_map, Over.homMk_left, cover, p] using hpbScheme
  · -- diagonal invariance
    have hdiag_eq : diagAction =
        lift (G ◁ fst U X ≫ ModObj.smul (M := G) (X := U))
             (G ◁ snd U X ≫ ModObj.smul (M := G) (X := X)) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [show diagAction ≫ fst U X = sMapG from by
          simp only [diagAction, lift_fst]]
        rw [show lift (G ◁ fst U X ≫ ModObj.smul (M := G) (X := U))
              (G ◁ snd U X ≫ ModObj.smul (M := G) (X := X)) ≫ fst U X =
            G ◁ fst U X ≫ ModObj.smul (M := G) (X := U) from lift_fst _ _]
        rw [hwhisk_fst]
      · rw [show diagAction ≫ snd U X = xMapG from by
          simp only [diagAction, lift_snd]]
        rw [show lift (G ◁ fst U X ≫ ModObj.smul (M := G) (X := U))
              (G ◁ snd U X ≫ ModObj.smul (M := G) (X := X)) ≫ snd U X =
            G ◁ snd U X ≫ ModObj.smul (M := G) (X := X) from lift_snd _ _]
        rw [hwhisk_snd]
    rw [← hdiag_eq]
    apply Over.OverMorphism.ext
    change diagAction.left ≫ coverLeft = (snd G (U ⊗ X)).left ≫ coverLeft
    calc diagAction.left ≫ coverLeft
        = (ψOver ≫ actOver).left ≫ coverLeft := by rw [hψact]
      _ = (ψOver.left ≫ actOver.left) ≫ coverLeft := rfl
      _ = ψOver.left ≫ (D.act ≫ coverLeft) := by rw [Category.assoc]
      _ = ψOver.left ≫ (xMap ≫ coverLeft) := by rw [hcover_inv_AD]
      _ = (ψOver.left ≫ xMap) ≫ coverLeft := (Category.assoc _ _ _).symm
      _ = (snd G (U ⊗ X)).left ≫ coverLeft := by
            rw [show ψOver.left ≫ xMap = (snd G (U ⊗ X)).left from
              congrArg Over.Hom.left hψx]

end HodgeAtoms
