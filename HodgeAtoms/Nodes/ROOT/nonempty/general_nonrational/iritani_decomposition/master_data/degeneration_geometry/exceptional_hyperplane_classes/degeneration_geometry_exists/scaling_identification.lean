module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Basic.Complex.Basic
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingAction
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineChartAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionChartRingMap.chart_data.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.projectiveLineScalingMorphism.api
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.LinearMap
import TauCeti.AlgebraicGeometry.Scheme.SpecAlgHom

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra
open scoped AlgebraicGeometry MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option quotPrecheck false

local notation "PL" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

set_option hygiene false in
local notation "Zbase" => Spec (CommRingCat.of (ULift.{0} ℤ))
set_option hygiene false in
local notation "𝒜" => homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
set_option hygiene false in
local notation "𝒰" => (Proj.affineOpenCoverOfIrrelevantLESpan 𝒜
  (X : Fin 2 → MvPolynomial (Fin 2) (ULift.{0} ℤ)) (fun i => isHomogeneous_X _ i)
  (fun _ => Nat.zero_lt_one)
  (AlgebraicGeometry.Proj.irrelevant_le_span_range_X (Fin 2) (ULift.{0} ℤ))).openCover
set_option hygiene false in
local notation "TC" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
set_option hygiene false in
local notation "TZ" => Grp.X (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (ULift (Fin 1)))
set_option hygiene false in
local notation "PZ" => Over.mk (ProjectiveSpace.toBase (Fin 2) Zbase)
set_option hygiene false in
local notation "qC" => (pullback.snd (TC).hom (PL).hom ≫
  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)))
set_option hygiene false in
local notation "qZ" => (pullback.snd (TZ).hom (PZ).hom ≫
  pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜)))
set_option hygiene false in
local notation "𝒱C" => (𝒰).pullback₁ qC
set_option hygiene false in
local notation "𝒱Z" => (𝒰).pullback₁ qZ

/-- Over Spec ℂ the chart scaling action of the rank-one split torus on the projective line is the standard scaling action, up to an isomorphism of group schemes. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.scaling_identification"]
theorem degenerationScalingIdentification :
    ∃ e : TauCeti.SplitTorus.groupScheme ℂ (Fin 1) ≅
        (standardProjectiveLineScalingAction S).1,
      (e.hom.hom.hom ▷ PL) ≫ (standardProjectiveLineScalingAction S).2.smul =
        (projectiveLineChartAction (k := ℂ) (index := Fin 1)).smul := by
  let linDown : (ULift (Fin 1) → ℤ) →ₗ[ℤ] (Fin 1 → ℤ) :=
    { toFun := fun g i => g (ULift.up i)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro n x; funext i; simp }
  let linUp : (Fin 1 → ℤ) →ₗ[ℤ] (ULift (Fin 1) → ℤ) :=
    { toFun := fun g i => g (ULift.down i)
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro n x; funext i; simp }
  let eFinULiftC : TauCeti.SplitTorus.groupScheme ℂ (Fin 1) ≅
      TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1)) :=
    { hom := TauCeti.SplitTorus.ofLinearMap ℂ linDown
      inv := TauCeti.SplitTorus.ofLinearMap ℂ linUp
      hom_inv_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp]
        have h : linDown ∘ₗ linUp = LinearMap.id := by
          ext g i; simp [linDown, linUp]
        rw [h, TauCeti.SplitTorus.ofLinearMap_id]
      inv_hom_id := by
        rw [TauCeti.SplitTorus.ofLinearMap_comp]
        have h : linUp ∘ₗ linDown = LinearMap.id := by
          ext g i; simp [linDown, linUp]
        rw [h, TauCeti.SplitTorus.ofLinearMap_id] }
  let eCand : TauCeti.SplitTorus.groupScheme ℂ (Fin 1) ≅
      (standardProjectiveLineScalingAction S).1 :=
    eFinULiftC ≪≫ (splitTorusOverSpecIso ℂ (ULift (Fin 1))).symm
  let eProjExplicit : (Over.pullback (specULiftZIsTerminal.from S)).obj PZ ≅ PL := by
    let g := terminal.from (Proj 𝒜)
    let b := terminal.from Zbase
    let f := specULiftZIsTerminal.from S
    have h : f ≫ b = terminal.from S := terminal.comp_from f
    change Over.mk (pullback.snd (pullback.fst b g) f) ≅
      Over.mk (pullback.fst (terminal.from S) g)
    rw [← h]
    refine Over.isoMk (pullbackSymmetry _ _ ≪≫ pullbackRightPullbackFstIso b g f) ?_
    simp
  refine ⟨eCand, ?_⟩
  letI : ModObj TZ PZ := standardProjectiveLineScalingActionAffine
  letI : ModObj (Grp.X ((Over.pullback (specULiftZIsTerminal.from S)).mapGrp.obj
        (TauCeti.SplitTorus.groupScheme (ULift.{0} ℤ) (ULift (Fin 1)))))
      ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ) :=
    (Functor.modObjObj (Over.pullback (specULiftZIsTerminal.from S))) _ _
  letI : IsMonHom (Iso.refl (Grp.X (standardProjectiveLineScalingAction S).1)).hom :=
    inferInstanceAs (IsMonHom (𝟙 (Grp.X (standardProjectiveLineScalingAction S).1)))
  have hstd : (standardProjectiveLineScalingAction S).2 =
      ModObj.ofIso (Iso.refl _) eProjExplicit := rfl
  have hsmul : (standardProjectiveLineScalingAction S).2.smul =
      MonoidalLeftActionStruct.actionHom (Iso.refl _).inv eProjExplicit.inv ≫
        ((Functor.modObjObj (Over.pullback (specULiftZIsTerminal.from S))) _ _).smul ≫
          eProjExplicit.hom := by
    rw [hstd]
    exact CategoryTheory.ModObj.ofIso_smul (Iso.refl _) eProjExplicit
  have haff : (standardProjectiveLineScalingActionAffine).smul =
      projectiveLineScalingMorphism (k := ULift.{0} ℤ) (index := ULift (Fin 1)) :=
    projectiveLineChartAction_smul
  have eqirrel : ∀ {X Y : Scheme.{0}} (h1 h2 : X = Y), eqToHom h1 = eqToHom h2 := by
    intro X Y h1 h2; cases h1; cases h2; rfl
  have hψ : (eFinULiftC.hom.hom.hom).left ≫
        eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) =
      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (Fin 1))) ≫
        Spec.map (CommRingCat.ofHom
          ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
            (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)) := by
    have h1 : (eFinULiftC.hom.hom.hom).left =
        (TauCeti.SplitTorus.ofLinearMap ℂ linDown).hom.hom.left := rfl
    rw [h1, TauCeti.SplitTorus.ofLinearMap_def,
      TauCeti.DiagonalizableGroup.groupSchemeMap_def]
    simp only [Grp.comp_hom_hom, Over.comp_left, Category.assoc,
      TauCeti.DiagonalizableGroup.eqToHom_hom_hom_left]
    rw [TauCeti.hopfSpec_map_hom_hom_left]
    simp only [eqToHom_trans]
    rw [eqirrel _ (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))]
    have h3id : eqToHom ((congrArg
          (fun K : Grp (Over (Spec (CommRingCat.of ℂ))) => K.X.left)
          (TauCeti.DiagonalizableGroup.groupScheme_def ℂ
            (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))).symm.trans
        (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
          (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))) = 𝟙 _ :=
      eqirrel _ (rfl :
        ((AlgebraicGeometry.hopfSpec (CommRingCat.of ℂ)).obj
          (Opposite.op (TauCeti.DiagonalizableGroup.coordinateRing ℂ
            (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))).obj)).X.left =
        Spec (CommRingCat.of (MonoidAlgebra ℂ
          (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))))
    rw [h3id]
    cat_disch
  have hchar : ∀ ε : ℤ,
      (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown).hom.hom
          (Multiplicative.ofAdd (Finsupp.single (default : ULift (Fin 1)) ε)) =
        Multiplicative.ofAdd (Finsupp.single (default : Fin 1) ε) := by
    intro ε
    have hfin : (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)).symm
        (linDown ((Finsupp.linearEquivFunOnFinite ℤ ℤ (ULift (Fin 1)))
          (Finsupp.single (default : ULift (Fin 1)) ε))) =
      Finsupp.single (default : Fin 1) ε := by
      refine Finsupp.ext fun j => ?_
      have hj : j = default := Subsingleton.elim _ _
      have hp0 : ({ down := (0 : Fin 1) } : ULift (Fin 1)) = default :=
        Subsingleton.elim _ _
      simp [linDown, Finsupp.single_apply, Pi.single_apply, hj, hp0]
      try exact fun hneg => absurd hp0 hneg
    have hof := TauCeti.SplitTorus.characterMapOfLinearMap_ofAdd linDown
      (Finsupp.single (default : ULift (Fin 1)) ε)
    rw [TauCeti.SplitTorus.hom_hom_characterGroupMapOfLinearMap]
    exact hof.trans (congrArg Multiplicative.ofAdd hfin)
  have hcoord : ∀ ε : ℤ,
      ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
          (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (default : ULift (Fin 1)) ε)) 1) =
      MonoidAlgebra.single
        (Multiplicative.ofAdd (Finsupp.single (default : Fin 1) ε)) 1 := by
    intro ε
    have h := TauCeti.DiagonalizableGroup.coordinateMap_single ℂ
      (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)
      (Multiplicative.ofAdd (Finsupp.single (default : ULift (Fin 1)) ε)) (1 : ℂ)
    rw [hchar ε] at h
    simpa using h
  have hProj : eProjExplicit.hom.left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
      pullback.fst (PZ).hom (specULiftZIsTerminal.from S) ≫
        pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜)) := by
    have hsnd : ∀ {TT : Scheme} {u v : S ⟶ TT} (h : u = v) (w : Proj 𝒜 ⟶ TT),
        eqToHom (congrArg (fun X : Over S => X.left)
          (congrArg (fun t => Over.mk (pullback.fst t w)) h)) ≫ pullback.snd v w =
          pullback.snd u w := by
      intro TT u v h w; cases h; simp
    have hcast : ∀ {β : Type} {A B : β → Over S} {b b' : β} (h : b = b')
        (i : A b ≅ B b),
        cast (congrArg (fun q => A q ≅ B q) h) i =
          (eqToIso (congrArg A h)).symm ≪≫ i ≪≫ eqToIso (congrArg B h) := by
      intro β A B b b' h i; cases h; simp
    show (cast (congrArg
        (fun t => (Over.pullback (specULiftZIsTerminal.from S)).obj PZ ≅
          Over.mk (pullback.fst t (terminal.from (Proj 𝒜))))
        (terminal.comp_from (specULiftZIsTerminal.from S)))
      (Over.isoMk _ _)).hom.left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) = _
    have hcasti := hcast (A := fun _ => (Over.pullback (specULiftZIsTerminal.from S)).obj PZ)
      (B := fun t => Over.mk (pullback.fst t (terminal.from (Proj 𝒜))))
      (terminal.comp_from (specULiftZIsTerminal.from S))
      ((Over.isoMk (pullbackSymmetry
          (pullback.fst (terminal.from Zbase) (terminal.from (Proj 𝒜)))
          (specULiftZIsTerminal.from S) ≪≫
        pullbackRightPullbackFstIso (terminal.from Zbase) (terminal.from (Proj 𝒜))
          (specULiftZIsTerminal.from S))
          (by
            calc (pullbackSymmetry
                    (pullback.fst (terminal.from Zbase) (terminal.from (Proj 𝒜)))
                    (specULiftZIsTerminal.from S) ≪≫
                  pullbackRightPullbackFstIso (terminal.from Zbase)
                    (terminal.from (Proj 𝒜)) (specULiftZIsTerminal.from S)).hom ≫
                  (Over.mk (pullback.fst
                    ((specULiftZIsTerminal.from S) ≫ terminal.from Zbase)
                    (terminal.from (Proj 𝒜)))).hom
                = pullback.snd
                    (pullback.fst (terminal.from Zbase) (terminal.from (Proj 𝒜)))
                    (specULiftZIsTerminal.from S) := by
                  simp only [Iso.trans_hom, Category.assoc]
                  change (pullbackSymmetry _ _).hom ≫
                      (pullbackRightPullbackFstIso _ _ _).hom ≫ pullback.fst _ _ = _
                  rw [pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst])) :
        (Over.pullback (specULiftZIsTerminal.from S)).obj PZ ≅
          Over.mk (pullback.fst ((specULiftZIsTerminal.from S) ≫ terminal.from Zbase)
            (terminal.from (Proj 𝒜))))
    refine Eq.trans (congrArg (fun i => i.hom.left ≫
      pullback.snd (terminal.from S) (terminal.from (Proj 𝒜))) hcasti) ?_
    have hA : ∀ {X : Over S} (p : X = X), ((eqToIso p).inv).left = 𝟙 X.left := by
      intro X p; simp [eqToIso_refl]
    simp [hsnd, ProjectiveSpace.toBase]
    refine Eq.trans (congrArg (fun u => u ≫
      (pullbackSymmetry (pullback.fst (terminal.from Zbase) (terminal.from (Proj 𝒜)))
          (specULiftZIsTerminal.from S) ≪≫
        pullbackRightPullbackFstIso (terminal.from Zbase) (terminal.from (Proj 𝒜))
          (specULiftZIsTerminal.from S)).hom ≫
        pullback.snd ((specULiftZIsTerminal.from S) ≫ terminal.from Zbase)
          (terminal.from (Proj 𝒜))) (hA _)) ?_
    simp [pullbackRightPullbackFstIso_hom_snd, pullbackSymmetry_hom_comp_snd,
      ProjectiveSpace.toBase]
    exact Category.id_comp _
  have hpb : ((Functor.modObjObj (Over.pullback (specULiftZIsTerminal.from S))) TZ PZ).smul =
      Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ ≫
        (Over.pullback (specULiftZIsTerminal.from S)).map
          (standardProjectiveLineScalingActionAffine).smul :=
    CategoryTheory.Functor.modObjObj_smul _ _ _
  let Φ : (TC ⊗ PL).left ⟶ (TZ ⊗ PZ).left :=
    pullback.lift (pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
        pullback.fst (TZ).hom (specULiftZIsTerminal.from S))
      (pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
        pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) (by
      have h1 : (eCand.hom.hom.hom).left ≫
          pullback.snd (TZ).hom (specULiftZIsTerminal.from S) = (TC).hom :=
        (eCand.hom.hom.hom).w
      have h2 : eProjExplicit.inv.left ≫
          pullback.snd (PZ).hom (specULiftZIsTerminal.from S) = (PL).hom :=
        (eProjExplicit.inv).w
      calc (pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
            pullback.fst (TZ).hom (specULiftZIsTerminal.from S)) ≫ (TZ).hom
          = pullback.fst (TC).hom (PL).hom ≫
              ((eCand.hom.hom.hom).left ≫
                pullback.fst (TZ).hom (specULiftZIsTerminal.from S)) ≫ (TZ).hom :=
            Category.assoc _ _ _
        _ = pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
              pullback.fst (TZ).hom (specULiftZIsTerminal.from S) ≫ (TZ).hom :=
            congrArg (pullback.fst (TC).hom (PL).hom ≫ ·) (Category.assoc _ _ _)
        _ = pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
              pullback.snd (TZ).hom (specULiftZIsTerminal.from S) ≫
              (specULiftZIsTerminal.from S) :=
            congrArg (fun u => pullback.fst (TC).hom (PL).hom ≫
              (eCand.hom.hom.hom).left ≫ u)
              (pullback.condition (f := (TZ).hom) (g := specULiftZIsTerminal.from S))
        _ = pullback.fst (TC).hom (PL).hom ≫
              ((eCand.hom.hom.hom).left ≫
                pullback.snd (TZ).hom (specULiftZIsTerminal.from S)) ≫
              (specULiftZIsTerminal.from S) :=
            congrArg (pullback.fst (TC).hom (PL).hom ≫ ·) (Category.assoc _ _ _).symm
        _ = pullback.fst (TC).hom (PL).hom ≫ (TC).hom ≫
              (specULiftZIsTerminal.from S) :=
            congrArg (fun u => pullback.fst (TC).hom (PL).hom ≫ u ≫
              (specULiftZIsTerminal.from S)) h1
        _ = pullback.snd (TC).hom (PL).hom ≫ (PL).hom ≫
              (specULiftZIsTerminal.from S) :=
            congrArg (· ≫ (specULiftZIsTerminal.from S))
              (pullback.condition (f := (TC).hom) (g := (PL).hom))
        _ = pullback.snd (TC).hom (PL).hom ≫
              (eProjExplicit.inv.left ≫
                pullback.snd (PZ).hom (specULiftZIsTerminal.from S)) ≫
              (specULiftZIsTerminal.from S) :=
            (congrArg (fun u => pullback.snd (TC).hom (PL).hom ≫ u ≫
              (specULiftZIsTerminal.from S)) h2).symm
        _ = pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
              pullback.snd (PZ).hom (specULiftZIsTerminal.from S) ≫
              (specULiftZIsTerminal.from S) :=
            congrArg (pullback.snd (TC).hom (PL).hom ≫ ·) (Category.assoc _ _ _)
        _ = pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
              pullback.fst (PZ).hom (specULiftZIsTerminal.from S) ≫ (PZ).hom :=
            congrArg (fun u => pullback.snd (TC).hom (PL).hom ≫
              eProjExplicit.inv.left ≫ u)
              (pullback.condition (f := (PZ).hom)
                (g := specULiftZIsTerminal.from S)).symm
        _ = pullback.snd (TC).hom (PL).hom ≫
              (eProjExplicit.inv.left ≫
                pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) ≫ (PZ).hom :=
            congrArg (pullback.snd (TC).hom (PL).hom ≫ ·) (Category.assoc _ _ _).symm
        _ = (pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
              pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) ≫ (PZ).hom :=
            (Category.assoc _ _ _).symm)
  rw [projectiveLineChartAction_smul]
  ext1
  apply pullback.hom_ext
  · exact ((eCand.hom.hom.hom ▷ PL) ≫ (standardProjectiveLineScalingAction S).2.smul).w.trans
      (projectiveLineScalingMorphism (k := ℂ) (index := Fin 1)).w.symm
  · rw [hsmul, hpb, haff]
    show (eCand.hom.hom.hom ▷ PL).left ≫
        (MonoidalLeftActionStruct.actionHom
          (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
          eProjExplicit.inv).left ≫
        (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ).left ≫
        ((Over.pullback (specULiftZIsTerminal.from S)).map
          (projectiveLineScalingMorphism (k := ULift.{0} ℤ)
            (index := ULift (Fin 1)))).left ≫
        eProjExplicit.hom.left ≫
        pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) = _
    rw [hProj]
    simp only [Over.pullback_map_left, Category.assoc]
    refine Eq.trans (congrArg (fun u => (eCand.hom.hom.hom ▷ PL).left ≫
      (MonoidalLeftActionStruct.actionHom
        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
        eProjExplicit.inv).left ≫
      (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ).left ≫ u)
      (pullback.lift_fst_assoc _ _ _ _)) ?_
    refine Eq.trans (congrArg (fun u => (eCand.hom.hom.hom ▷ PL).left ≫
      (MonoidalLeftActionStruct.actionHom
        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
        eProjExplicit.inv).left ≫
      (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ).left ≫ u)
      (Category.assoc _ _ _)) ?_
    rw [projectiveLineScalingMorphism_left_snd]
    refine Eq.trans ?_ (projectiveLineScalingMorphism_left_snd (k := ℂ) (index := Fin 1)).symm
    calc (eCand.hom.hom.hom ▷ PL).left ≫
          (MonoidalLeftActionStruct.actionHom
            (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
            eProjExplicit.inv).left ≫
          (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ).left ≫
          pullback.fst (TZ ⊗ PZ).hom (specULiftZIsTerminal.from S) ≫
          Scheme.Cover.glueMorphisms 𝒱Z
            (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
            (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
        = ((eCand.hom.hom.hom ▷ PL).left ≫
            (MonoidalLeftActionStruct.actionHom
              (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
              eProjExplicit.inv).left ≫
            (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S)) TZ PZ).left ≫
            pullback.fst (TZ ⊗ PZ).hom (specULiftZIsTerminal.from S)) ≫
          Scheme.Cover.glueMorphisms 𝒱Z
            (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
            (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))) := by
          cat_disch
      _ = Φ ≫ Scheme.Cover.glueMorphisms 𝒱Z
            (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
            (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))) :=
          congrArg (· ≫ Scheme.Cover.glueMorphisms 𝒱Z
            (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
            (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))))
            (by
              apply pullback.hom_ext
              · calc (eCand.hom.hom.hom ▷ PL).left ≫
                    (MonoidalLeftActionStruct.actionHom
                      (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                      eProjExplicit.inv).left ≫
                    (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S))
                      TZ PZ).left ≫
                    pullback.fst (pullback.fst (TZ).hom (PZ).hom ≫ (TZ).hom)
                      (specULiftZIsTerminal.from S) ≫
                    pullback.fst (TZ).hom (PZ).hom
                  = (eCand.hom.hom.hom ▷ PL).left ≫
                      (MonoidalLeftActionStruct.actionHom
                        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                        eProjExplicit.inv).left ≫
                      (pullback.fst ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                        ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                        pullback.fst (TZ).hom (specULiftZIsTerminal.from S)) :=
                    congrArg (fun u => (eCand.hom.hom.hom ▷ PL).left ≫
                      (MonoidalLeftActionStruct.actionHom
                        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                        eProjExplicit.inv).left ≫ u)
                      (Over.μ_pullback_left_fst_fst' (TZ).hom (PZ).hom)
                  _ = pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
                        pullback.fst (TZ).hom (specULiftZIsTerminal.from S) := by
                      calc (eCand.hom.hom.hom ▷ PL).left ≫
                            (MonoidalLeftActionStruct.actionHom
                              (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                              eProjExplicit.inv).left ≫
                            (pullback.fst
                              ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                              ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                              pullback.fst (TZ).hom (specULiftZIsTerminal.from S))
                          = (eCand.hom.hom.hom ▷ PL).left ≫
                              (((Over.pullback (specULiftZIsTerminal.from S)).obj TZ ◁
                                eProjExplicit.inv).left ≫
                                pullback.fst
                                  ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                                  ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                                  pullback.fst (TZ).hom (specULiftZIsTerminal.from S)) := by
                            simp [MonoidalLeftAction.actionHom_def']
                        _ = (eCand.hom.hom.hom ▷ PL).left ≫
                              pullback.fst
                                ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                                (PL).hom ≫
                                pullback.fst (TZ).hom (specULiftZIsTerminal.from S) :=
                            congrArg ((eCand.hom.hom.hom ▷ PL).left ≫ ·)
                              (Over.whiskerLeft_left_fst_assoc _ _)
                        _ = pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
                              pullback.fst (TZ).hom (specULiftZIsTerminal.from S) :=
                            Over.whiskerRight_left_fst_assoc _ _
                  _ = Φ ≫ pullback.fst (TZ).hom (PZ).hom := by
                      simp [Φ]
              · calc (eCand.hom.hom.hom ▷ PL).left ≫
                    (MonoidalLeftActionStruct.actionHom
                      (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                      eProjExplicit.inv).left ≫
                    (Functor.LaxMonoidal.μ (Over.pullback (specULiftZIsTerminal.from S))
                      TZ PZ).left ≫
                    pullback.fst (pullback.fst (TZ).hom (PZ).hom ≫ (TZ).hom)
                      (specULiftZIsTerminal.from S) ≫
                    pullback.snd (TZ).hom (PZ).hom
                  = (eCand.hom.hom.hom ▷ PL).left ≫
                      (MonoidalLeftActionStruct.actionHom
                        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                        eProjExplicit.inv).left ≫
                      (pullback.snd ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                        ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                        pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) :=
                    congrArg (fun u => (eCand.hom.hom.hom ▷ PL).left ≫
                      (MonoidalLeftActionStruct.actionHom
                        (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                        eProjExplicit.inv).left ≫ u)
                      (Over.μ_pullback_left_fst_snd' (TZ).hom (PZ).hom)
                  _ = pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
                        pullback.fst (PZ).hom (specULiftZIsTerminal.from S) := by
                      calc (eCand.hom.hom.hom ▷ PL).left ≫
                            (MonoidalLeftActionStruct.actionHom
                              (Iso.refl ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ)).inv
                              eProjExplicit.inv).left ≫
                            (pullback.snd
                              ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                              ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                              pullback.fst (PZ).hom (specULiftZIsTerminal.from S))
                          = (eCand.hom.hom.hom ▷ PL).left ≫
                              (((Over.pullback (specULiftZIsTerminal.from S)).obj TZ ◁
                                eProjExplicit.inv).left ≫
                                pullback.snd
                                  ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                                  ((Over.pullback (specULiftZIsTerminal.from S)).obj PZ).hom ≫
                                  pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) := by
                            simp [MonoidalLeftAction.actionHom_def']
                        _ = (eCand.hom.hom.hom ▷ PL).left ≫
                              pullback.snd
                                ((Over.pullback (specULiftZIsTerminal.from S)).obj TZ).hom
                                (PL).hom ≫ eProjExplicit.inv.left ≫
                                pullback.fst (PZ).hom (specULiftZIsTerminal.from S) :=
                            congrArg ((eCand.hom.hom.hom ▷ PL).left ≫ ·)
                              (Over.whiskerLeft_left_snd_assoc _ _)
                        _ = pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
                              pullback.fst (PZ).hom (specULiftZIsTerminal.from S) :=
                            Over.whiskerRight_left_snd_assoc _ _
                  _ = Φ ≫ pullback.snd (TZ).hom (PZ).hom := by
                      simp [Φ])
      _ = Scheme.Cover.glueMorphisms 𝒱C
            (scalingActionChartMap (k := ℂ) (index := Fin 1))
            (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) := by
        have happ : ∀ {X Y Z : Scheme} (f : X ⟶ Y) (g : Y ⟶ Z) (x : Γ(Z, ⊤)),
            (f ≫ g).appTop.hom x = f.appTop.hom (g.appTop.hom x) := by
          intro X Y Z f g x
          rw [Scheme.Hom.comp_appTop]
          rfl
        have hid : eProjExplicit.inv.left ≫ eProjExplicit.hom.left = 𝟙 (PL).left := by
          rw [← Over.comp_left, Iso.inv_hom_id]
          rfl
        have hInvProj : eProjExplicit.inv.left ≫
              pullback.fst (PZ).hom (specULiftZIsTerminal.from S) ≫
              pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜)) =
            pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) := by
          have h2 : (eProjExplicit.inv.left ≫ eProjExplicit.hom.left) ≫
                pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) =
              eProjExplicit.inv.left ≫
                pullback.fst (PZ).hom (specULiftZIsTerminal.from S) ≫
                pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜)) :=
            (Category.assoc eProjExplicit.inv.left eProjExplicit.hom.left _).symm.trans
            (congrArg (eProjExplicit.inv.left ≫ ·) hProj)
          simp only [hid, Category.id_comp] at h2
          exact h2.symm
        have hΦfst : Φ ≫ pullback.fst (TZ).hom (PZ).hom =
            pullback.fst (TC).hom (PL).hom ≫ (eCand.hom.hom.hom).left ≫
              pullback.fst (TZ).hom (specULiftZIsTerminal.from S) :=
          pullback.lift_fst _ _ _
        have hΦsnd : Φ ≫ pullback.snd (TZ).hom (PZ).hom =
            pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
              pullback.fst (PZ).hom (specULiftZIsTerminal.from S) :=
          pullback.lift_snd _ _ _
        have hΦq : Φ ≫ qZ = qC := by
          calc Φ ≫ qZ = (pullback.snd (TC).hom (PL).hom ≫ eProjExplicit.inv.left ≫
                  pullback.fst (PZ).hom (specULiftZIsTerminal.from S)) ≫
                  pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜)) :=
                (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ pullback.snd (terminal.from Zbase)
                    (terminal.from (Proj 𝒜))) hΦsnd)
            _ = pullback.snd (TC).hom (PL).hom ≫
                  (eProjExplicit.inv.left ≫
                    pullback.fst (PZ).hom (specULiftZIsTerminal.from S) ≫
                    pullback.snd (terminal.from Zbase) (terminal.from (Proj 𝒜))) :=
                Category.assoc _ _ _
            _ = pullback.snd (TC).hom (PL).hom ≫
                  pullback.snd (terminal.from S) (terminal.from (Proj 𝒜)) :=
                congrArg _ hInvProj
            _ = qC := rfl
        have heCand : (eCand.hom.hom.hom).left =
            (eFinULiftC.hom.hom.hom).left ≫
              (splitTorusOverSpecIso ℂ (ULift (Fin 1))).inv.hom.hom.left := by
          rfl
        refine Scheme.Cover.hom_ext 𝒱C _ _ (fun (i : Fin 2) => ?_)
        have hC0 : (𝒱C).f i ≫ Scheme.Cover.glueMorphisms 𝒱C
              (scalingActionChartMap (k := ℂ) (index := Fin 1))
              (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) =
            scalingActionChartMap (k := ℂ) (index := Fin 1) i :=
          Scheme.Cover.ι_glueMorphisms _ _ _ _
        have hZ0 : (𝒱Z).f i ≫ Scheme.Cover.glueMorphisms 𝒱Z
              (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
              (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))) =
            scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)) i :=
          Scheme.Cover.ι_glueMorphisms _ _ _ _
        let Φi : (𝒱C).X i ⟶ (𝒱Z).X i :=
          pullback.lift ((𝒱C).f i ≫ Φ) ((𝒰).pullbackHom qC i) (by
            calc ((𝒱C).f i ≫ Φ) ≫ qZ = (𝒱C).f i ≫ qC := by rw [Category.assoc, hΦq]
              _ = (𝒰).pullbackHom qC i ≫ (𝒰).f i := pullback.condition)
        have hΦi_fst : Φi ≫ (𝒱Z).f i = (𝒱C).f i ≫ Φ := pullback.lift_fst _ _ _
        have hΦi_snd : Φi ≫ (𝒰).pullbackHom qZ i = (𝒰).pullbackHom qC i :=
          pullback.lift_snd _ _ _
        have ha : Φi.appTop.hom (((𝒱Z).f i ≫ pullback.fst (TZ).hom (PZ).hom ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1))) =
            ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
              eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if (i : Fin 2) = 0 then 1 else -1))) 1)) := by
          have hcomp : Φi ≫ (𝒱Z).f i ≫ pullback.fst (TZ).hom (PZ).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) =
              ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≫
                Spec.map (CommRingCat.ofHom
                  ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                    (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)) ≫
                Spec.map (CommRingCat.ofHom
                  (MonoidAlgebra.mapRingHom _
                    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom))) := by
            calc Φi ≫ (𝒱Z).f i ≫ pullback.fst (TZ).hom (PZ).hom ≫
                  eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                    (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))
                = ((Φi ≫ (𝒱Z).f i) ≫ pullback.fst (TZ).hom (PZ).hom) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) := by
                  simp only [Category.assoc]
              _ = ((𝒱C).f i ≫ Φ) ≫ pullback.fst (TZ).hom (PZ).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) :=
                  congrArg (· ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left
                    (ULift.{0} ℤ) (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))))
                    (congrArg (· ≫ pullback.fst (TZ).hom (PZ).hom) hΦi_fst)
              _ = ((𝒱C).f i ≫ (Φ ≫ pullback.fst (TZ).hom (PZ).hom)) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) := by
                  simp only [Category.assoc]
              _ = ((𝒱C).f i ≫ (pullback.fst (TC).hom (PL).hom ≫
                    (eCand.hom.hom.hom).left ≫
                    pullback.fst (TZ).hom (specULiftZIsTerminal.from S))) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) :=
                  congrArg (· ≫ eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left
                    (ULift.{0} ℤ) (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))))
                    (congrArg ((𝒱C).f i ≫ ·) hΦfst)
              _ = (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    (eCand.hom.hom.hom).left ≫
                    pullback.fst (TZ).hom (specULiftZIsTerminal.from S) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) :=
                  (Category.assoc _ _ _).trans
                    (congrArg ((𝒱C).f i ≫ ·)
                      ((Category.assoc _ _ _).trans
                        (congrArg (pullback.fst (TC).hom (PL).hom ≫ ·)
                          (Category.assoc _ _ _))))
              _ = (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    (eFinULiftC.hom.hom.hom).left ≫
                    (splitTorusOverSpecIso ℂ (ULift (Fin 1))).inv.hom.hom.left ≫
                    pullback.fst (TZ).hom (specULiftZIsTerminal.from S) ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                      (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) := by
                  rw [heCand]
                  exact congrArg (fun u => (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫ u)
                    (Category.assoc _ _ _)
              _ = (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    (eFinULiftC.hom.hom.hom).left ≫
                    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                        (TauCeti.SplitTorus.characterGroup (ULift (Fin 1)))) ≫
                      Spec.map (CommRingCat.ofHom
                        (MonoidAlgebra.mapRingHom _
                          ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))) := by
                  simp only [Category.assoc]
                  rw [splitTorusOverSpecIso_inv_fst_eqToHom]
              _ = (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    ((eFinULiftC.hom.hom.hom).left ≫
                      eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                        (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))) ≫
                    Spec.map (CommRingCat.ofHom
                      (MonoidAlgebra.mapRingHom _
                        ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom))) := by
                  simp only [Category.assoc]
              _ = (𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                        (TauCeti.SplitTorus.characterGroup (Fin 1))) ≫
                      Spec.map (CommRingCat.ofHom
                        ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                          (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom))) ≫
                    Spec.map (CommRingCat.ofHom
                      (MonoidAlgebra.mapRingHom _
                        ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom))) := by
                  rw [hψ]
              _ = ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                    eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                      (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≫
                    Spec.map (CommRingCat.ofHom
                      ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                        (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)) ≫
                    Spec.map (CommRingCat.ofHom
                      (MonoidAlgebra.mapRingHom _
                        ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom))) := by
                  simp only [Category.assoc]
          have hSpecZ : (Spec.map (CommRingCat.ofHom
                (MonoidAlgebra.mapRingHom _
                  ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1)) =
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1) := by
            simp only [AlgebraicGeometry.Spec.map_appTop, CategoryTheory.ConcreteCategory.comp_apply,
              Function.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply, CategoryTheory.ConcreteCategory.hom_ofHom,
              Iso.hom_inv_id_apply, Iso.inv_hom_id_apply, MonoidAlgebra.mapRingHom_single,
              RingHom.comp_apply, map_one]
          have hSpecC : (Spec.map (CommRingCat.ofHom
                ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                  (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom))).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1)) =
              (Scheme.ΓSpecIso (CommRingCat.of
                (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                (MonoidAlgebra.single (Multiplicative.ofAdd
                  (Finsupp.single (default : Fin 1) (if (i : Fin 2) = 0 then 1 else -1))) 1) := by
            simp only [AlgebraicGeometry.Spec.map_appTop, CategoryTheory.ConcreteCategory.comp_apply,
              Function.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply, CategoryTheory.ConcreteCategory.hom_ofHom,
              Iso.hom_inv_id_apply, Iso.inv_hom_id_apply, hcoord]
            exact congrArg _ (hcoord _)
          calc Φi.appTop.hom (((𝒱Z).f i ≫ pullback.fst (TZ).hom (PZ).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))).appTop.hom _)
            = (Φi ≫ (𝒱Z).f i ≫ pullback.fst (TZ).hom (PZ).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left (ULift.{0} ℤ)
                  (TauCeti.SplitTorus.characterGroup (ULift (Fin 1))))).appTop.hom _ :=
              (happ Φi _ _).symm
          _ = (((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))) ≫
                Spec.map (CommRingCat.ofHom
                  ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                    (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)) ≫
                Spec.map (CommRingCat.ofHom
                  (MonoidAlgebra.mapRingHom _
                    ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))).appTop.hom _ :=
              congrArg (fun u => u.appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra (ULift.{0} ℤ) (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                    (MonoidAlgebra.single (Multiplicative.ofAdd
                      (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1))) hcomp
          _ = ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
                ((Spec.map (CommRingCat.ofHom
                    ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                      (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom)) ≫
                  Spec.map (CommRingCat.ofHom
                    (MonoidAlgebra.mapRingHom _
                      ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))).appTop.hom _) :=
              happ _ _ _
          _ = ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
                ((Spec.map (CommRingCat.ofHom
                    ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                      (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom))).appTop.hom
                  ((Spec.map (CommRingCat.ofHom
                      (MonoidAlgebra.mapRingHom _
                        ((Int.castRingHom ℂ).comp ULift.ringEquiv.toRingHom)))).appTop.hom _)) :=
              congrArg _ (happ _ _ _)
          _ = ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
                ((Spec.map (CommRingCat.ofHom
                    ((TauCeti.DiagonalizableGroup.coordinateMap ℂ
                      (TauCeti.SplitTorus.characterGroupMapOfLinearMap linDown)).hom.hom.toAlgHom.toRingHom))).appTop.hom
                  ((Scheme.ΓSpecIso (CommRingCat.of
                    (MonoidAlgebra ℂ (Multiplicative (ULift (Fin 1) →₀ ℤ))))).inv.hom
                    (MonoidAlgebra.single (Multiplicative.ofAdd
                      (Finsupp.single (default : ULift (Fin 1)) (if (i : Fin 2) = 0 then 1 else -1))) 1))) :=
              congrArg _ (congrArg _ hSpecZ)
          _ = ((𝒱C).f i ≫ pullback.fst (TC).hom (PL).hom ≫
                eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                  (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv.hom
                  (MonoidAlgebra.single (Multiplicative.ofAdd
                    (Finsupp.single (default : Fin 1) (if (i : Fin 2) = 0 then 1 else -1))) 1)) :=
              congrArg _ hSpecC
        have ht : Φi.appTop.hom (((𝒰).pullbackHom qZ i).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (HomogeneousLocalization.Away 𝒜 (X (i : Fin 2))))).inv.hom
                (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ (i : Fin 2)) 1 (X (1 - (i : Fin 2)))
                  (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i))))) =
            ((𝒰).pullbackHom qC i).appTop.hom
              ((Scheme.ΓSpecIso (CommRingCat.of
                (HomogeneousLocalization.Away 𝒜 (X (i : Fin 2))))).inv.hom
                (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ (i : Fin 2)) 1 (X (1 - (i : Fin 2)))
                  (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i)))) := by
          calc Φi.appTop.hom (((𝒰).pullbackHom qZ i).appTop.hom _)
            = (Φi ≫ (𝒰).pullbackHom qZ i).appTop.hom _ := (happ Φi _ _).symm
          _ = ((𝒰).pullbackHom qC i).appTop.hom _ :=
              congrArg (fun u => u.appTop.hom
                ((Scheme.ΓSpecIso (CommRingCat.of
                  (HomogeneousLocalization.Away 𝒜 (X (i : Fin 2))))).inv.hom
                  (HomogeneousLocalization.Away.mk 𝒜 (isHomogeneous_X _ (i : Fin 2)) 1
                    (X (1 - (i : Fin 2)))
                    (by simpa using isHomogeneous_X (ULift.{0} ℤ) (1 - i))))) hΦi_snd
        have hringPt : ∀ x : HomogeneousLocalization.Away 𝒜 (X (i : Fin 2)),
            Φi.appTop.hom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                (index := ULift (Fin 1)) i x) =
              scalingActionChartRingMap (k := ℂ) (index := Fin 1) i x := by
          intro x
          obtain ⟨n, p, hp, hx⟩ :=
            HomogeneousLocalization.Away.mk_surjective 𝒜 (isHomogeneous_X _ (i : Fin 2)) x
          rw [← hx,
            (scalingActionChartData (k := ULift.{0} ℤ) (index := ULift (Fin 1)) i).2 n p hp,
            (scalingActionChartData (k := ℂ) (index := Fin 1) i).2 n p hp,
            ← RingHom.comp_apply, MvPolynomial.comp_eval₂Hom]
          congr 1
          congr 1
          · ext u
            simp
          · funext j
            by_cases hj : j = i
            · simp [hj]
            · simp only [hj, if_false]
              rw [map_mul, ha, ht]
        have hringCat : CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                (index := ULift (Fin 1)) i) ≫ Φi.appTop =
            CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ) (index := Fin 1) i) := by
          ext x
          simp only [CommRingCat.comp_apply, CommRingCat.ofHom_apply]
          exact hringPt x
        have hchart : Φi ≫ scalingActionChartMap (k := ULift.{0} ℤ)
              (index := ULift (Fin 1)) i =
            scalingActionChartMap (k := ℂ) (index := Fin 1) i := by
          calc Φi ≫ scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)) i
              = Φi ≫ (((𝒱Z).X i).toSpecΓ ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                    (index := ULift (Fin 1)) i)) ≫ (𝒰).f i) :=
                congrArg _ (scalingActionChartData (k := ULift.{0} ℤ)
                  (index := ULift (Fin 1)) i).1
            _ = (Φi ≫ ((𝒱Z).X i).toSpecΓ) ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                    (index := ULift (Fin 1)) i)) ≫ (𝒰).f i := by
                simp only [Category.assoc]
            _ = (((𝒱C).X i).toSpecΓ ≫ Spec.map Φi.appTop) ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                    (index := ULift (Fin 1)) i)) ≫ (𝒰).f i := by
                rw [Scheme.toSpecΓ_naturality]
            _ = ((𝒱C).X i).toSpecΓ ≫ (Spec.map Φi.appTop ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                    (index := ULift (Fin 1)) i))) ≫ (𝒰).f i :=
                (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
            _ = ((𝒱C).X i).toSpecΓ ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ULift.{0} ℤ)
                      (index := ULift (Fin 1)) i) ≫ Φi.appTop) ≫ (𝒰).f i := by
                rw [← AlgebraicGeometry.Spec.map_comp]
            _ = ((𝒱C).X i).toSpecΓ ≫
                  Spec.map (CommRingCat.ofHom (scalingActionChartRingMap (k := ℂ)
                    (index := Fin 1) i)) ≫ (𝒰).f i := by
                rw [hringCat]
            _ = scalingActionChartMap (k := ℂ) (index := Fin 1) i :=
                ((scalingActionChartData (k := ℂ) (index := Fin 1) i).1).symm
        calc (𝒱C).f i ≫ (Φ ≫ Scheme.Cover.glueMorphisms 𝒱Z
              (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
              (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))))
            = ((𝒱C).f i ≫ Φ) ≫ Scheme.Cover.glueMorphisms 𝒱Z
                (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
                (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))) :=
              (Category.assoc _ _ _).symm
          _ = (Φi ≫ (𝒱Z).f i) ≫ Scheme.Cover.glueMorphisms 𝒱Z
                (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
                (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1))) :=
              congrArg (· ≫ Scheme.Cover.glueMorphisms 𝒱Z
                (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
                (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))) hΦi_fst.symm
          _ = Φi ≫ ((𝒱Z).f i ≫ Scheme.Cover.glueMorphisms 𝒱Z
                (scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))
                (scalingActionChartMap_overlap (k := ULift.{0} ℤ) (index := ULift (Fin 1)))) :=
              Category.assoc _ _ _
          _ = Φi ≫ scalingActionChartMap (k := ULift.{0} ℤ) (index := ULift (Fin 1)) i :=
              congrArg (Φi ≫ ·) hZ0
          _ = scalingActionChartMap (k := ℂ) (index := Fin 1) i := hchart
          _ = (𝒱C).f i ≫ Scheme.Cover.glueMorphisms 𝒱C
                (scalingActionChartMap (k := ℂ) (index := Fin 1))
                (scalingActionChartMap_overlap (k := ℂ) (index := Fin 1)) := hC0.symm

end HodgeAtoms
