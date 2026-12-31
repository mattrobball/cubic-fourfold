module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.lifted_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.schemeTautologicalIncl
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import TauCeti.AlgebraicGeometry.LineBundle.Pullback
public import TauCeti.AlgebraicGeometry.VectorBundle.Dual.Pullback
public import Hironaka.Scheme.BlowUp.Glue.Global
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import TauCeti.CategoryTheory.Discrete.Basic
public import TauCeti.CategoryTheory.EquivalenceRelation

import Hironaka.Scheme.BlowUp.Composite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.degeneration_geometry_exists.exceptional_invariance
import HodgeAtoms.Nodes.«def».scheme_theoretic_invariance_of_zero_section_center.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductAction.api
import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.projectiveLineScalingProductMorphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.exceptional_actions

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open TauCeti.AlgebraicGeometry (InvertibleSheaf FiniteLocallyFreeSheaf)
open scoped AlgebraicGeometry MonoidalCategory

namespace HodgeAtoms

set_option quotPrecheck false

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
/-- The two torus actions for the normalized exceptional geometry: the actions
on the exceptional divisor and the projective bundle from
`exceptionalActions`, with invariance of the exceptional ideal. -/
theorem exceptionalNormalActions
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
    letI : ModObj T Y := projectiveLineScalingProductAction X
      (projectiveLineChartAction (k := ℂ) (index := Fin 1))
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
        let prod : Over S := Over.mk (p ≫ fZ)
        let πC := (I.comapIso I.blowUpπ).hom ≫ pullback.snd I.blowUpπ I.subschemeι
        let πZ := πC ≫ eZ.hom
    ∀ (hJ : J.IsEffectiveCartier)
        (sq : IsPullback j πC I.blowUpπ I.subschemeι)
        (eHat : J.subscheme ≅ bundle) (hp : eHat.hom ≫ p = πZ)
        (ht : I.subschemeι ≫ (snd X P).left = (eZ.hom ≫ fZ) ≫ zero.left),
          ∃ (actD : ModObj T D) (actP : ModObj T prod),
            letI : ModObj T D := actD
            letI : ModObj T prod := actP
            let aD := (ModObj.smul (M := T) (X := D)).left
            let qD := (snd T D).left
            let tJ := (T ◁ Over.homMk (U := D) (V := W) j rfl).left
            let aW := (ModObj.smul (M := T) (X := W)).left
            let qW := (snd T W).left
            let θ := eHat.hom ≫ p
            ∃ (he : eHat.hom ≫ prod.hom = fD)
              (ha : aD ≫ j = tJ ≫ aW) (hq : qD ≫ j = tJ ≫ qW)
              (hbase : aD ≫ θ = qD ≫ θ),
              IsModHom T (Over.homMk (U := D) (V := W) j rfl) ∧
              IsModHom T (Over.homMk (U := D) (V := prod) eHat.hom he) ∧
              (J.comap (ModObj.smul (M := T) (X := W)).left =
                J.comap (snd T W).left) := by
  intro P Y fZ Zover zero i I W φ lift J j fD D eZ hx C N O E G hC hE bundle p prod πC πZ hJ sq
    eHat hp ht
  let yAct : ModObj T Y := projectiveLineScalingProductAction X
    (projectiveLineChartAction (k := ℂ) (index := Fin 1))
  letI : ModObj T W := Classical.choose lift.2
  letI : ModObj T Y := yAct
  have hφ : (letI := Classical.choose lift.2
      letI := yAct
      IsModHom T φ) := Classical.choose_spec lift.2
  have hinv := (schemeTheoreticInvarianceOfZeroSectionCenter_iff X hX Z r hr
    (HodgeAtoms.coheight_subscheme_add_codimension X hX Z r hcodim)).mp lift.1
  have hCinv : (letI := yAct
      I.comap (ModObj.smul (M := T) (X := Y)).left = I.comap (snd T Y).left) := hinv
  have hdeg := HodgeAtoms.degenerationExceptionalInvariance Y I
    (TauCeti.SplitTorus.groupScheme ℂ (Fin 1)) yAct hCinv (Classical.choose lift.2) hφ
  have hJinv : J.comap (ModObj.smul (M := T) (X := W)).left =
      J.comap (snd T W).left := hdeg.1
  obtain ⟨actD, actP, he, ha, hq, hbase, hmodD, hmodP⟩ :=
    exceptionalActions X hX Z r hr hcodim eZ hx hC hE sq eHat hp
  exact ⟨actD, actP, he, ha, hq, hbase, hmodD, hmodP, hJinv⟩

end HodgeAtoms
