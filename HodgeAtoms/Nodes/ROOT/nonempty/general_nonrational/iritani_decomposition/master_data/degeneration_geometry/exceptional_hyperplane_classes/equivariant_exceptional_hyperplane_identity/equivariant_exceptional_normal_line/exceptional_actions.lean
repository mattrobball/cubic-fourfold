module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.def.projective_variety
public import HodgeAtoms.Nodes.def.standard_projective_line_scaling_action
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import Hironaka.Scheme.BlowUp.Glue.Global
public import Hironaka.Scheme.ProjectiveBundle.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.exceptional_invariance
import HodgeAtoms.Nodes.def.scheme_theoretic_invariance_of_zero_section_center.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- The two actions for the equivariant exceptional normal line: the lifted torus
action on the blowup restricts to the exceptional divisor `D` making the inclusion
equivariant (with the action and projection squares), and transports along `eHat` to
an action on the projective bundle `prod` over `Z` making `eHat` equivariant; the
bundle projection `θ = eHat.hom ≫ p` is invariant (`aD ≫ θ = qD ≫ θ`). This is the
first existential block of `exceptional_normal_equivariant_data`. -/
@[blueprint "exceptional_actions"]
theorem exceptionalActions
    (X : Over S) (hX : «def.projective_variety» X.left X.hom)
    [ConnectedSpace X.left] [Smooth X.hom]
    (Z : X.left.IdealSheafData)
    [ConnectedSpace Z.subscheme] [Smooth (Z.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : Z.subscheme, Order.coheight z = 0 →
      Order.coheight (Z.subschemeι z) = r) :
    let P : Over S := Over.mk (ProjectiveSpace.toBase (Fin 2) S)
    let Y := X ⊗ P
    let fZ := Z.subschemeι ≫ X.hom
    let Zover : Over S := Over.mk fZ
    let zero := scalingActionEndpoint (B := S) (0 : Fin 2)
    let i : Zover ⊗ 𝟙_ (Over S) ⟶ Y := Over.homMk Z.subschemeι rfl ⊗ₘ zero
    let I := i.left.ker
    let W : Over S := Over.mk (I.blowUpπ ≫ Y.hom)
    let φ : W ⟶ Y := Over.homMk I.blowUpπ rfl
    letI : ModObj T Y :=
      projectiveLineScalingProductAction X (projectiveLineChartAction (k := ℂ) (index := Fin 1))
    let lift := liftedActionOnZeroSectionBlowup X hX Z r hr hcodim
    letI : ModObj T W := Classical.choose lift.2
    let J := I.exceptionalDivisor
    let j := J.subschemeι
    let fD := j ≫ W.hom
    let D : Over S := Over.mk fD
    ∀ (eZ : I.subscheme ≅ Z.subscheme)
      (hx : I.subschemeι ≫ (fst X P).left = eZ.hom ≫ Z.subschemeι),
      let C : Scheme.Modules _ := (Scheme.Hom.conormal Z.subschemeι).obj
      let N : Z.subscheme.Modules := SheafOfModules.dual C
      let O := 𝟙_ Z.subscheme.Modules
      let E := N ⊞ O
      let G : Z.subscheme.Modules := SheafOfModules.dual E
    ∀ (hC : Scheme.Modules.isFiniteLocallyFree _ C)
        (hE : Scheme.Modules.isFiniteLocallyFree _ E),
        letI : G.IsQuasicoherent :=
          letI : G.IsLocallyFree :=
            (FiniteLocallyFreeSheaf.dual (⟨E, hE⟩ : FiniteLocallyFreeSheaf Z.subscheme)).property.1
          inferInstance
        let bundle := G.projectiveBundle
        let p := G.projectiveBundleπ
        let prod := Over.mk (p ≫ fZ)
        let πC := (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
        let πZ := πC ≫ eZ.hom
    ∀ (sq : IsPullback j πC I.blowUpπ I.subschemeι)
          (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ),
          ∃ (actD : ModObj T D) (actP : ModObj T prod),
            letI : ModObj T D := actD
            letI : ModObj T prod := actP
            let iD : D ⟶ W := Over.homMk j rfl
            let aD := (ModObj.smul (M := T) (X := D)).left
            let qD := (snd T D).left
            let tJ := (T ◁ iD).left
            let aW := (ModObj.smul (M := T) (X := W)).left
            let qW := (snd T W).left
            let θ := eHat.hom ≫ p
            ∃ (he : eHat.hom ≫ prod.hom = fD)
              (ha : aD ≫ j = tJ ≫ aW) (hq : qD ≫ j = tJ ≫ qW)
              (hbase : aD ≫ θ = qD ≫ θ),
              IsModHom T iD ∧ IsModHom T (Over.homMk (U := D) (V := prod) eHat.hom he) := by
  intro P Y fZ Zover zero i I W φ lift J j fD D eZ hx C N O E G hC hE
    bundle p prod πC πZ sq eHat hp
  let yAct : ModObj T Y := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : ModObj T W := Classical.choose lift.2
  letI : ModObj T Y := yAct
  have hφ : (letI := Classical.choose lift.2
      letI := yAct
      IsModHom T φ) := Classical.choose_spec lift.2
  have hinv := (schemeTheoreticInvarianceOfZeroSectionCenter_iff X hX Z r hr
    (HodgeAtoms.coheight_subscheme_add_codimension X hX Z r hcodim)).mp lift.1
  have hC : (letI := yAct
      I.comap (ModObj.smul (M := T) (X := Y)).left = I.comap (snd T Y).left) := hinv
  have hdeg := HodgeAtoms.degenerationExceptionalInvariance Y I
    (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)) yAct hC (Classical.choose lift.2) hφ
  obtain ⟨actD, hactD⟩ := hdeg.2
  letI := actD
  have hactD' : IsModHom T (Over.homMk (U := D) (V := W) j rfl) := hactD
  have hφ' : IsModHom T φ := hφ
  have he : eHat.hom ≫ prod.hom = fD := by
    have h1 : πZ ≫ fZ = j ≫ W.hom := by
      have h2 : (πC ≫ eZ.hom) ≫ (Z.subschemeι ≫ X.hom) =
          ((πC ≫ I.subschemeι) ≫ (fst X P).left) ≫ X.hom := by
        rw [Category.assoc, ← Category.assoc eZ.hom Z.subschemeι X.hom, ← hx,
          ← Category.assoc πC (I.subschemeι ≫ (fst X P).left) X.hom,
          ← Category.assoc πC I.subschemeι (fst X P).left]
      show (πC ≫ eZ.hom) ≫ (Z.subschemeι ≫ X.hom) = j ≫ W.hom
      rw [h2, ← sq.w, Category.assoc (j ≫ I.blowUpπ) (fst X P).left X.hom,
        Category.assoc j I.blowUpπ ((fst X P).left ≫ X.hom)]
      rfl
    calc eHat.hom ≫ prod.hom = πZ ≫ fZ := by
          show eHat.hom ≫ (p ≫ fZ) = πZ ≫ fZ
          rw [← Category.assoc, hp]
      _ = fD := h1
  have ha : (ModObj.smul (M := T) (X := D)).left ≫ j =
      (T ◁ Over.homMk (U := D) (V := W) j rfl).left ≫
        (ModObj.smul (M := T) (X := W)).left := by
    have h2 := congrArg CommaMorphism.left hactD'.smul_hom
    simp only [Over.comp_left] at h2
    exact h2
  have hq : (snd T D).left ≫ j =
      (T ◁ Over.homMk (U := D) (V := W) j rfl).left ≫ (snd T W).left := by
    have h2 := congrArg CommaMorphism.left (whiskerLeft_snd T (Over.homMk (U := D) (V := W) j rfl))
    simp only [Over.comp_left] at h2
    exact h2.symm
  have hblow : (ModObj.smul (M := T) (X := W)).left ≫ I.blowUpπ =
      (T ◁ φ).left ≫ (ModObj.smul (M := T) (X := Y)).left := by
    have h2 := congrArg CommaMorphism.left hφ'.smul_hom
    simp only [Over.comp_left] at h2
    exact h2
  have hblowq : (snd T W).left ≫ I.blowUpπ = (T ◁ φ).left ≫ (snd T Y).left := by
    have h2 := congrArg CommaMorphism.left (whiskerLeft_snd T φ)
    simp only [Over.comp_left] at h2
    exact h2.symm
  have hfst : (ModObj.smul (M := T) (X := Y)).left ≫ (fst X P).left =
      (snd T Y).left ≫ (fst X P).left := by
    have h : (letI := yAct; ModObj.smul (M := T) (X := Y)) ≫ (fst X P) =
        (snd T Y) ≫ (fst X P) := by
      show projectiveLineScalingProductMorphism X
          (projectiveLineChartAction (k := ℂ) (index := Fin 1)) ≫ (fst X P) = _
      rw [projectiveLineScalingProductMorphism_def, CartesianMonoidalCategory.lift_fst]
    have h2 := congrArg CommaMorphism.left h
    simp only [Over.comp_left] at h2
    exact h2
  have hπZ : πZ ≫ Z.subschemeι = j ≫ I.blowUpπ ≫ (fst X P).left := by
    show (πC ≫ eZ.hom) ≫ Z.subschemeι = j ≫ I.blowUpπ ≫ (fst X P).left
    rw [Category.assoc, ← hx, ← Category.assoc πC I.subschemeι (fst X P).left, ← sq.w,
      Category.assoc j I.blowUpπ (fst X P).left]
  have hbase : (ModObj.smul (M := T) (X := D)).left ≫ (eHat.hom ≫ p) =
      (snd T D).left ≫ (eHat.hom ≫ p) := by
    rw [hp]
    apply (cancel_mono Z.subschemeι).mp
    simp only [Category.assoc]
    rw [hπZ, ← Category.assoc (ModObj.smul (M := T) (X := D)).left j, ha,
      Category.assoc (T ◁ Over.homMk (U := D) (V := W) j rfl).left,
      ← Category.assoc (ModObj.smul (M := T) (X := W)).left I.blowUpπ, hblow,
      Category.assoc (T ◁ φ).left, hfst,
      ← Category.assoc (snd T D).left j, hq,
      Category.assoc (T ◁ Over.homMk (U := D) (V := W) j rfl).left,
      ← Category.assoc (snd T W).left I.blowUpπ, hblowq,
      Category.assoc (T ◁ φ).left]
  letI : IsMonHom (Iso.refl T).hom := show IsMonHom (𝟙 T) from inferInstance
  let eOver : D ≅ prod := Over.isoMk eHat he
  let actP : ModObj T prod := ModObj.ofIso (Iso.refl T) eOver
  have hsmulP : actP.smul = (T ◁ eOver.inv) ≫ ModObj.smul (M := T) (X := D) ≫ eOver.hom := by
    show MonoidalCategory.MonoidalLeftActionStruct.actionHom (Iso.refl T).inv eOver.inv ≫
        ModObj.smul (M := T) (X := D) ≫ eOver.hom = _
    rw [Iso.refl_inv, CategoryTheory.MonoidalCategory.MonoidalLeftAction.id_actionHom]
    rfl
  have hwhisk : (T ◁ eOver.hom) ≫ (T ◁ eOver.inv) = 𝟙 (T ⊗ D) := by
    rw [← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id]
  letI := actP
  have hmodP : IsModHom T (Over.homMk (U := D) (V := prod) eHat.hom he) := by
    refine ⟨?_⟩
    show ModObj.smul (M := T) (X := D) ≫ eOver.hom = (T ◁ eOver.hom) ≫ actP.smul
    rw [hsmulP, ← Category.assoc (T ◁ eOver.hom) (T ◁ eOver.inv)
      (ModObj.smul (M := T) (X := D) ≫ eOver.hom), hwhisk, Category.id_comp]
  exact ⟨actD, actP, he, ha, hq, hbase, hactD', hmodP⟩

end HodgeAtoms
