module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.def.stack_finite_locally_free_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.quotient_stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_total_public.torsorTotalSpace
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_trans_of_trans
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_line
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_map
import HodgeAtoms.Nodes.«def».chow.torus_character_line.cocycle_sections
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.torsor_cocycle
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme_total
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.fppf_torsor_affine
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection

/-! # The line bundle of a character on the classifying stack of a split torus -/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj

namespace HodgeAtoms.Stack

universe u

variable {S : Scheme.{u}} {σ : Type u} [Finite σ] {Tgrp : Grp (Over S)}
variable [IsAffineHom Tgrp.X.hom] [Flat Tgrp.X.hom] [LocallyOfFinitePresentation Tgrp.X.hom]

local notation "T" => Grp.X Tgrp
local notation "A1" => Over.mk ((AffineSpace (ULift (Fin 1)) S) ↘ S)
local notation "BG" => quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 S))
local notation "Ω" => sliceExtensionTotalComparison (quotientSlice (Grp.X Tgrp) (Over.mk (𝟙 S)))

/-! ### Coordinates on the affine line -/

/-- The coordinate of a point of the affine line. -/
private def lineCoordA {Z : Over S} (p : Z ⟶ A1) : Γ(Z.left, ⊤) :=
  AffineSpace.homOverEquiv S ⟨p.left, ⟨p.w⟩⟩ ⟨0⟩

private theorem lineCoordA_eq {Z : Over S} (p : Z ⟶ A1) :
    lineCoordA p = p.left.appTop.hom (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin 1))) := by
  dsimp only [lineCoordA]
  rw [AffineSpace.homOverEquiv_apply]

private theorem lineCoordA_comp {Z Z' : Over S} (f : Z' ⟶ Z) (p : Z ⟶ A1) :
    lineCoordA (f ≫ p) = f.left.appTop.hom (lineCoordA p) := by
  rw [lineCoordA_eq, lineCoordA_eq, Over.comp_left, Scheme.Hom.comp_appTop]
  rfl

private theorem lineCoordA_ext {Z : Over S} {p p' : Z ⟶ A1} (h : lineCoordA p = lineCoordA p') :
    p = p' := by
  apply Over.OverMorphism.ext
  refine AffineSpace.hom_ext ?_ (fun i => ?_)
  · exact (Over.w p).trans (Over.w p').symm
  · obtain rfl : i = ⟨0⟩ := Subsingleton.elim _ _
    rw [lineCoordA_eq, lineCoordA_eq] at h
    exact h

/-- The point of the affine line with a given coordinate. -/
private def lineOfCoord {Z : Over S} (x : Γ(Z.left, ⊤)) : Z ⟶ A1 :=
  Over.homMk (AffineSpace.homOfVector Z.hom (fun _ => x)) (AffineSpace.homOfVector_over _ _)

private theorem lineCoordA_lineOfCoord {Z : Over S} (x : Γ(Z.left, ⊤)) :
    lineCoordA (lineOfCoord x) = x := by
  rw [lineCoordA_eq]
  change (AffineSpace.homOfVector Z.hom (fun _ : ULift.{u} (Fin 1) => x)).appTop.hom
    (AffineSpace.coord S (⟨0⟩ : ULift.{u} (Fin 1))) = x
  exact AffineSpace.homOfVector_appTop_coord Z.hom (fun _ : ULift.{u} (Fin 1) => x)
    (⟨0⟩ : ULift.{u} (Fin 1))

/-! ### The torsor of a test object -/

/-- The torsor carried by a test object of the classifying stack. -/
private abbrev testTorsor (y : (sliceExtension BG).CoGrothendieck) :
    QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base :=
  ((Ω).obj y).fiber

/-- The base of the torsor of a test object is the base of the test object. -/
private abbrev testBase (y : (sliceExtension BG).CoGrothendieck) :
    ((Ω).obj y).base.left ≅ y.base :=
  (sliceExtensionTotalComparisonProjection BG).app y

/-- The projection of the torsor of a test object. -/
private abbrev testProj (y : (sliceExtension BG).CoGrothendieck) :
    (testTorsor y).E.left ⟶ y.base :=
  (testTorsor y).π.left ≫ (testBase y).hom

private instance (y : (sliceExtension BG).CoGrothendieck) : IsAffineHom (testProj y) := by
  have : IsAffineHom (testTorsor y).π.left :=
    fppfTorsor_isAffineHom (G := T) (testTorsor y).π
  dsimp only [testProj]
  infer_instance

private instance (y : (sliceExtension BG).CoGrothendieck) : Flat (testProj y) := by
  have : Flat (testTorsor y).π.left :=
    IsFppfGTorsor.isFlat (G := T) (π := (testTorsor y).π)
  dsimp only [testProj]
  infer_instance

private instance (y : (sliceExtension BG).CoGrothendieck) : Surjective (testProj y) := by
  have : Surjective (testTorsor y).π.left :=
    IsFppfGTorsor.isSurjective (G := T) (π := (testTorsor y).π)
  dsimp only [testProj]
  infer_instance

/-- The map of total spaces over a morphism of test objects. -/
private abbrev testMap {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    (testTorsor y').E ⟶ (testTorsor y).E :=
  ((torsorTotalSpace Tgrp).map ((Ω).map f)).hom

private instance {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    IsModHom T (testMap f) :=
  ((torsorTotalSpace Tgrp).map ((Ω).map f)).isModHom

private theorem testMap_id (y : (sliceExtension BG).CoGrothendieck) :
    testMap (𝟙 y) = 𝟙 (testTorsor y).E := by
  dsimp only [testMap]
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  rfl

private theorem testMap_comp {y'' y' y : (sliceExtension BG).CoGrothendieck} (f : y'' ⟶ y')
    (g : y' ⟶ y) : testMap (f ≫ g) = testMap f ≫ testMap g := by
  dsimp only [testMap]
  rw [Functor.map_comp, Functor.map_comp]
  rfl

private theorem testMap_proj {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    (testMap f).left ≫ testProj y = testProj y' ≫ f.base := by
  have h1 : testMap f ≫ (testTorsor y).π = (testTorsor y').π ≫ ((Ω).map f).base := by
    have e : testMap f = ((Ω).map f).fiber.u ≫
        pullback.fst (testTorsor y).π ((Ω).map f).base := torsorTotalSpace_map_hom Tgrp _
    rw [e]
    exact (Category.assoc _ _ _).trans ((congrArg (((Ω).map f).fiber.u ≫ ·)
      pullback.condition).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ ((Ω).map f).base) ((Ω).map f).fiber.overT)))
  have h2 : ((Ω).map f).base.left ≫ (testBase y).hom = (testBase y').hom ≫ f.base :=
    (sliceExtensionTotalComparisonProjection BG).hom.naturality f
  have h3 : (testMap f).left ≫ (testTorsor y).π.left =
      (testTorsor y').π.left ≫ ((Ω).map f).base.left := congrArg CommaMorphism.left h1
  dsimp only [testProj]
  rw [reassoc_of% h3, h2, Category.assoc]

/-! ### The line bundle of a test object and its transition isomorphisms -/

variable (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ)

/-- The cocycle of the torsor of a test object. -/
private abbrev testCocycle (y : (sliceExtension BG).CoGrothendieck) {Y : Scheme.{u}}
    (f₁ f₂ : Y ⟶ (testTorsor y).E.left) (h : f₁ ≫ testProj y = f₂ ≫ testProj y) : Γ(Y, ⊤)ˣ :=
  torsorCocycle (testTorsor y).π (testBase y) split χ f₁ f₂ h

/-- The line bundle on the base of a test object, taken from a given family of cocycle lines. -/
private def testLine (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) (y : (sliceExtension BG).CoGrothendieck) :
    CocycleLine (testProj y) (testCocycle split χ y) :=
  lineFam y

private theorem exists_testIso (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    ∃ e : (Scheme.Modules.pullback f.base).obj (testLine split χ lineFam y).line.obj ≅
        (testLine split χ lineFam y').line.obj,
      ∀ (U : y.base.Opens) (s : Γ((testLine split χ lineFam y).line.obj, U))
        (W : (testTorsor y').E.left.Opens) (hW : W ≤ testProj y' ⁻¹ᵁ (f.base ⁻¹ᵁ U))
        (hW' : W ≤ (testMap f).left ⁻¹ᵁ (testProj y ⁻¹ᵁ U)),
        lineCoord (testLine split χ lineFam y').triv (f.base ⁻¹ᵁ U) W hW
          (e.hom.app (f.base ⁻¹ᵁ U) (f.base.pullbackSectionsLE (testLine split χ lineFam y).line.obj U
            (f.base ⁻¹ᵁ U) le_rfl s)) =
        (testMap f).left.appLE (testProj y ⁻¹ᵁ U) W hW'
          (lineCoord (testLine split χ lineFam y).triv U (testProj y ⁻¹ᵁ U) le_rfl s) :=
  exists_cocycleLine_iso (testLine split χ lineFam y) (testLine split χ lineFam y') f.base (testMap f).left
    (testMap_proj f) (fun f₁ f₂ h => torsorCocycle_map (testTorsor y).π (testBase y) split χ
      (testTorsor y').π (testBase y') (testMap f) f₁ f₂ h _)

/-- The transition isomorphism of the line bundles along a morphism of test objects. -/
private def testIso (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    (Scheme.Modules.pullback f.base).obj (testLine split χ lineFam y).line.obj ≅
      (testLine split χ lineFam y').line.obj :=
  (exists_testIso split χ lineFam f).choose

private theorem testIso_spec (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y)
    (U : y.base.Opens) (s : Γ((testLine split χ lineFam y).line.obj, U))
    (W : (testTorsor y').E.left.Opens) (hW : W ≤ testProj y' ⁻¹ᵁ (f.base ⁻¹ᵁ U))
    (hW' : W ≤ (testMap f).left ⁻¹ᵁ (testProj y ⁻¹ᵁ U)) :
    lineCoord (testLine split χ lineFam y').triv (f.base ⁻¹ᵁ U) W hW
        ((testIso split χ lineFam f).hom.app (f.base ⁻¹ᵁ U)
          (f.base.pullbackSectionsLE (testLine split χ lineFam y).line.obj U
            (f.base ⁻¹ᵁ U) le_rfl s)) =
      (testMap f).left.appLE (testProj y ⁻¹ᵁ U) W hW'
        (lineCoord (testLine split χ lineFam y).triv U (testProj y ⁻¹ᵁ U) le_rfl s) :=
  (exists_testIso split χ lineFam f).choose_spec U s W hW hW'

private theorem testPullback_property (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y' y : (sliceExtension BG).CoGrothendieck}
    (g : y'.base ⟶ y.base) : Scheme.Modules.isFiniteLocallyFree y'.base
      ((Scheme.Modules.pullback g).obj (testLine split χ lineFam y).line.obj) := by
  have h := ((FiniteLocallyFreeSheaf.pullback g).obj (testLine split χ lineFam y).line).property
  rwa [FiniteLocallyFreeSheaf.pullback_obj_obj] at h

private theorem le_testMap_preimage {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y)
    (U : y.base.Opens) (W : (testTorsor y').E.left.Opens)
    (hW : W ≤ testProj y' ⁻¹ᵁ (f.base ⁻¹ᵁ U)) :
    W ≤ (testMap f).left ⁻¹ᵁ (testProj y ⁻¹ᵁ U) := by
  change W ≤ ((testMap f).left ≫ testProj y) ⁻¹ᵁ U
  rw [testMap_proj]
  exact hW

private theorem appLE_eq_self {Y : Scheme.{u}} (φ : Y ⟶ Y) (hφ : φ = 𝟙 Y) (V : Y.Opens)
    (h : V ≤ φ ⁻¹ᵁ V) (x : Γ(Y, V)) : (φ.appLE V V h).hom x = x := by
  subst hφ
  change (((𝟙 Y : Y ⟶ Y).appLE V ((𝟙 Y : Y ⟶ Y) ⁻¹ᵁ V) le_rfl)).hom x = x
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.id_app]
  rfl

private theorem appLE_congr_hom {Y Z : Scheme.{u}} {φ ψ : Y ⟶ Z} (h : φ = ψ) (U : Z.Opens)
    (V : Y.Opens) (hφ : V ≤ φ ⁻¹ᵁ U) (hψ : V ≤ ψ ⁻¹ᵁ U) (x : Γ(Z, U)) :
    (φ.appLE U V hφ).hom x = (ψ.appLE U V hψ).hom x := by
  subst h
  rfl

private theorem testIso_id (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) (y : (sliceExtension BG).CoGrothendieck) :
    (testIso split χ lineFam (𝟙 y)).hom =
      (Scheme.Modules.pullbackId y.base).hom.app (testLine split χ lineFam y).line.obj := by
  refine cocycleLine_hom_ext (testLine split χ lineFam y) (𝟙 y : y ⟶ y).base
    (testPullback_property split χ lineFam _) (fun U s => ?_)
  refine (testIso_spec split χ lineFam (𝟙 y) U s _ le_rfl
    (le_testMap_preimage (𝟙 y) U _ le_rfl)).trans ?_
  have h1 : ((Scheme.Modules.pullbackId y.base).hom.app (testLine split χ lineFam y).line.obj).app U
      ((𝟙 y.base : y.base ⟶ y.base).pullbackSectionsLE (testLine split χ lineFam y).line.obj U U
        le_rfl s) = s :=
    (congrArg (((Scheme.Modules.pullbackId y.base).hom.app (testLine split χ lineFam y).line.obj).app U)
      (Scheme.Hom.pullbackSectionsLE_self (𝟙 y.base) (testLine split χ lineFam y).line.obj U s)).trans
      (Scheme.Hom.pullbackSections_id (testLine split χ lineFam y).line.obj U s)
  refine (appLE_eq_self (testMap (𝟙 y)).left (congrArg CommaMorphism.left (testMap_id y))
    (testProj y ⁻¹ᵁ U) (le_testMap_preimage (𝟙 y) U _ le_rfl) _).trans ?_
  exact (congrArg (lineCoord (testLine split χ lineFam y).triv U (testProj y ⁻¹ᵁ U) le_rfl) h1).symm

private theorem testIso_comp (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y'' y' y : (sliceExtension BG).CoGrothendieck} (f : y'' ⟶ y')
    (g : y' ⟶ y) :
    (testIso split χ lineFam (f ≫ g)).hom =
      (Scheme.Modules.pullbackComp f.base g.base).inv.app (testLine split χ lineFam y).line.obj ≫
        (Scheme.Modules.pullback f.base).map (testIso split χ lineFam g).hom ≫
        (testIso split χ lineFam f).hom := by
  refine cocycleLine_hom_ext (testLine split χ lineFam y'') (f ≫ g).base
    (testPullback_property split χ lineFam _) (fun U s => ?_)
  let L := (testLine split χ lineFam y).line.obj
  have hW : testProj y'' ⁻¹ᵁ ((f ≫ g).base ⁻¹ᵁ U) ≤
      testProj y'' ⁻¹ᵁ (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U)) := le_rfl
  let t := (testIso split χ lineFam g).hom.app (g.base ⁻¹ᵁ U)
    (g.base.pullbackSectionsLE L U (g.base ⁻¹ᵁ U) le_rfl s)
  have h1 : ((Scheme.Modules.pullbackComp f.base g.base).inv.app L ≫
        (Scheme.Modules.pullback f.base).map (testIso split χ lineFam g).hom ≫
        (testIso split χ lineFam f).hom).app ((f ≫ g).base ⁻¹ᵁ U)
        ((f ≫ g).base.pullbackSectionsLE L U ((f ≫ g).base ⁻¹ᵁ U) le_rfl s) =
      (testIso split χ lineFam f).hom.app (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U))
        (f.base.pullbackSectionsLE (testLine split χ lineFam y').line.obj (g.base ⁻¹ᵁ U)
          (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U)) le_rfl t) := by
    have h2 := Scheme.Hom.pullbackSectionsLE_comp g.base L U f.base (g.base ⁻¹ᵁ U) le_rfl
      (W := f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U)) le_rfl s
    have h3 := Scheme.Hom.pullbackSectionsLE_naturality f.base
      ((Scheme.Modules.pullback g.base).obj L) (g.base ⁻¹ᵁ U) (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U))
      le_rfl (testIso split χ lineFam g).hom
      (g.base.pullbackSectionsLE L U (g.base ⁻¹ᵁ U) le_rfl s)
    exact congrArg ((testIso split χ lineFam f).hom.app (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U)))
      ((congrArg (((Scheme.Modules.pullback f.base).map (testIso split χ lineFam g).hom).app
        (f.base ⁻¹ᵁ (g.base ⁻¹ᵁ U))) h2).trans h3)
  have hg : testProj y'' ⁻¹ᵁ ((f ≫ g).base ⁻¹ᵁ U) ≤
      (testMap f).left ⁻¹ᵁ (testProj y' ⁻¹ᵁ (g.base ⁻¹ᵁ U)) :=
    le_testMap_preimage f (g.base ⁻¹ᵁ U) _ hW
  have hfg : testProj y'' ⁻¹ᵁ ((f ≫ g).base ⁻¹ᵁ U) ≤
      (testMap (f ≫ g)).left ⁻¹ᵁ (testProj y ⁻¹ᵁ U) :=
    le_testMap_preimage (f ≫ g) U _ le_rfl
  have e : (testMap (f ≫ g)).left = (testMap f).left ≫ (testMap g).left :=
    congrArg CommaMorphism.left (testMap_comp f g)
  refine (testIso_spec split χ lineFam (f ≫ g) U s _ le_rfl hfg).trans ?_
  refine Eq.trans ?_ (congrArg (lineCoord (testLine split χ lineFam y'').triv ((f ≫ g).base ⁻¹ᵁ U) _
    le_rfl) h1).symm
  refine Eq.trans ?_ (testIso_spec split χ lineFam f (g.base ⁻¹ᵁ U) t _ hW hg).symm
  have h4 := testIso_spec split χ lineFam g U s (testProj y' ⁻¹ᵁ (g.base ⁻¹ᵁ U)) le_rfl
    (le_testMap_preimage g U _ le_rfl)
  refine Eq.trans ?_ (congrArg ((testMap f).left.appLE (testProj y' ⁻¹ᵁ (g.base ⁻¹ᵁ U)) _ hg)
    h4).symm
  rw [← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  exact appLE_congr_hom e _ _ _ _ _

/-! ### The module on the stack -/

/-- The transition isomorphism as an isomorphism of finite locally free modules. -/
private def testTrans (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) :
    (FiniteLocallyFreeSheaf.pullback f.base).obj (testLine split χ lineFam y).line ≅
      (testLine split χ lineFam y').line :=
  ObjectProperty.isoMk _
    (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (testLine split χ lineFam y).line) ≪≫
      testIso split χ lineFam f)

private theorem testTrans_id (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) (y : (sliceExtension BG).CoGrothendieck) :
    testTrans split χ lineFam (𝟙 y) =
      (FiniteLocallyFreeSheaf.pullbackId y.base).app (testLine split χ lineFam y).line := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  refine Eq.trans ?_ (FiniteLocallyFreeSheaf.pullbackId_app_hom_hom y.base
    (testLine split χ lineFam y).line).symm
  exact congrArg (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (𝟙 y : y ⟶ y).base
    (testLine split χ lineFam y).line) ≫ ·) (testIso_id split χ lineFam y)

private theorem testTrans_comp (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) {y'' y' y : (sliceExtension BG).CoGrothendieck} (f : y'' ⟶ y')
    (g : y' ⟶ y) :
    testTrans split χ lineFam (f ≫ g) =
      ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (testLine split χ lineFam y).line ≪≫
        (FiniteLocallyFreeSheaf.pullback f.base).mapIso (testTrans split χ lineFam g)) ≪≫
        testTrans split χ lineFam f := by
  apply Iso.ext
  apply ObjectProperty.hom_ext
  change eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (f ≫ g).base
        (testLine split χ lineFam y).line) ≫ (testIso split χ lineFam (f ≫ g)).hom =
    (((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).inv.app (testLine split χ lineFam y).line).hom ≫
      ((FiniteLocallyFreeSheaf.pullback f.base).map (testTrans split χ lineFam g).hom).hom) ≫
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (testLine split χ lineFam y').line) ≫
        (testIso split χ lineFam f).hom
  have hg : (testTrans split χ lineFam g).hom.hom =
      eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj g.base (testLine split χ lineFam y).line) ≫
        (testIso split χ lineFam g).hom := rfl
  rw [FiniteLocallyFreeSheaf.pullbackComp_inv_app_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    hg, testIso_comp]
  simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp]

/-- The finite locally free module assembled from coherent transition isomorphisms, with the
objects indexed by the test points of another name of the stack. -/
private def moduleOfTrans (Z : StackInGroupoids.{u})
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    (hF : Z.toSchPseudofunctor = F)
    (obj : ∀ y : F.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : F.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ y : F.CoGrothendieck,
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : F.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    StackFiniteLocallyFreeModule Z := by
  subst hF
  exact stackFiniteLocallyFree_ofTrans obj trans trans_id trans_comp

/-- The finite locally free module on the classifying stack attached to a character. -/
private def testModule (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) : StackFiniteLocallyFreeModule (quotientStackOver T (Over.mk (𝟙 S))).X :=
  moduleOfTrans (quotientStackOver T (Over.mk (𝟙 S))).X (F := sliceExtension BG) rfl
    (fun y => (testLine split χ lineFam y).line)
    (fun f => testTrans split χ lineFam f) (testTrans_id split χ lineFam)
    (testTrans_comp split χ lineFam)

/-- A family of cocycle lines on the torsors of the test objects of `BT`, taken as given data:
for every test object, a line bundle on its base with a trivialisation over its torsor whose
values at two points with the same image differ by the unit attached to them by `χ`. -/
def characterLineFamily (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
    CocycleLine (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
      (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ)) :
    ∀ y : (sliceExtension BG).CoGrothendieck,
    let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
    CocycleLine (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
      (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ) :=
  lineFam

/-- The finite locally free module on the classifying stack attached to a character: the module
glued from a chosen family of cocycle lines on the torsors of the test objects. -/
def characterLineModule : StackFiniteLocallyFreeModule (quotientStackOver T (Over.mk (𝟙 S))).X :=
  testModule split χ (characterLineFamily split χ fun y =>
    Classical.choice (nonempty_torsorCocycleLine (testTorsor y).π (testBase y) split χ))

/-- The value of the character module at a test object is the line bundle attached to `χ` and
the torsor of that object. -/
theorem characterLineModule_cocycleLine (y : (sliceExtension BG).CoGrothendieck) :
    let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
    ∃ D : CocycleLine
        (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
        (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ),
      Nonempty (((characterLineModule split χ).pullback y).obj ≅ D.line.obj) :=
  ⟨(characterLineFamily split χ fun y =>
      Classical.choice (nonempty_torsorCocycleLine (testTorsor y).π (testBase y) split χ)) y,
    ⟨Iso.refl _⟩⟩

private theorem testModule_trans (Z : StackInGroupoids.{u})
    {F : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat.{u, u + 1}}
    (hF : Z.toSchPseudofunctor = F)
    (obj : ∀ y : F.CoGrothendieck, FiniteLocallyFreeSheaf y.base)
    (trans : ∀ {y' y : F.CoGrothendieck} (f : y' ⟶ y),
      (FiniteLocallyFreeSheaf.pullback f.base).obj (obj y) ≅ obj y')
    (trans_id : ∀ y : F.CoGrothendieck,
      trans (𝟙 y) = (FiniteLocallyFreeSheaf.pullbackId y.base).app (obj y))
    (trans_comp : ∀ {y'' y' y : F.CoGrothendieck} (f : y'' ⟶ y') (g : y' ⟶ y),
      trans (f ≫ g) =
        ((FiniteLocallyFreeSheaf.pullbackComp f.base g.base).symm.app (obj y) ≪≫
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (trans g)) ≪≫ trans f) :
    HEq (@stackFiniteLocallyFree_trans Z (moduleOfTrans Z hF obj trans trans_id trans_comp))
      (@trans) := by
  subst hF
  apply heq_of_eq
  funext y' y f
  exact stackFiniteLocallyFree_trans_ofTrans (Z := Z) obj trans trans_id trans_comp f

/-- The character line admits a simultaneous presentation by cocycle lines.
The transition along each test arrow acts on coordinates by the induced torsor map. -/
theorem characterLineModule_cocycleLine_trans :
    ∃ (D : ∀ y : (sliceExtension BG).CoGrothendieck,
        let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
        CocycleLine (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
          (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ))
      (e : ∀ y, (characterLineModule split χ).pullback y ≅ (D y).line),
      ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y),
        let u := ((torsorTotalSpace Tgrp).map ((Ω).map f)).hom.left
        let p := ((Ω).obj y).fiber.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom
        let p' := ((Ω).obj y').fiber.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y').hom
        u ≫ p = p' ≫ f.base ∧
        ∃ t : (Scheme.Modules.pullback f.base).obj (D y).line.obj ≅ (D y').line.obj,
          (FiniteLocallyFreeSheaf.pullback f.base).mapIso (e y) ≪≫
              ObjectProperty.isoMk _
                (eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (D y).line) ≪≫ t) =
            stackFiniteLocallyFree_trans (characterLineModule split χ) f ≪≫ e y' ∧
          ∀ (U : y.base.Opens) (s : Γ((D y).line.obj, U))
            (h : p' ⁻¹ᵁ (f.base ⁻¹ᵁ U) ≤ u ⁻¹ᵁ (p ⁻¹ᵁ U)),
            lineCoord (D y').triv (f.base ⁻¹ᵁ U) _ le_rfl
              (t.hom.app _ (f.base.pullbackSectionsLE (D y).line.obj U (f.base ⁻¹ᵁ U) le_rfl s)) =
            u.appLE _ _ h (lineCoord (D y).triv U _ le_rfl s) := by
  let L := characterLineFamily split χ fun y =>
    Classical.choice (nonempty_torsorCocycleLine (testTorsor y).π (testBase y) split χ)
  refine ⟨testLine split χ L, fun y => Iso.refl _, ?_⟩
  intro y' y f
  refine ⟨testMap_proj f, testIso split χ L f, ?_, fun U s h =>
    testIso_spec split χ L f U s _ le_rfl h⟩
  have he := testModule_trans (quotientStackOver T (Over.mk (𝟙 S))).X (F := sliceExtension BG) rfl
    (fun z => (testLine split χ L z).line) (fun m => testTrans split χ L m)
    (testTrans_id split χ L) (testTrans_comp split χ L)
  have ht : stackFiniteLocallyFree_trans (testModule split χ L) f = testTrans split χ L f :=
    congrFun (congrFun (congrFun (eq_of_heq he) y') y) f
  apply Iso.ext
  change (FiniteLocallyFreeSheaf.pullback f.base).map (𝟙 (testLine split χ L y).line) ≫
      (testTrans split χ L f).hom =
    (stackFiniteLocallyFree_trans (testModule split χ L) f).hom ≫ 𝟙 _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  exact (congrArg Iso.hom ht).symm

/-! ### Sections and equivariant maps to the affine line -/

/-- The function on the torsor attached to a section of the line bundle. -/
private abbrev testFun (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) (y : (sliceExtension BG).CoGrothendieck)
    (s : Γ((testLine split χ lineFam y).line.obj, ⊤)) : Γ((testTorsor y).E.left, ⊤) :=
  lineCoord (testLine split χ lineFam y).triv ⊤ ⊤ (testProj y).preimage_top.ge s

/-- A function on the torsor transforms by the cocycle if it is the coordinate of an equivariant
map to the affine line. -/
private theorem testCocycle_of_isModHom (y : (sliceExtension BG).CoGrothendieck)
    (p : (testTorsor y).E ⟶ A1)
    (hp : letI := characterAct split χ; IsModHom T p)
    {Y : Scheme.{u}} (f₁ f₂ : Y ⟶ (testTorsor y).E.left)
    (h : f₁ ≫ testProj y = f₂ ≫ testProj y) :
    f₂.appTop.hom (lineCoordA p) =
      (testCocycle split χ y f₁ f₂ h).val * f₁.appTop.hom (lineCoordA p) := by
  let := characterAct split χ
  have := hp
  let E := (testTorsor y).E
  let π := (testTorsor y).π
  have h' : f₁ ≫ π.left = f₂ ≫ π.left := by
    rw [← cancel_mono (testBase y).hom, Category.assoc, Category.assoc]
    exact h
  have h₂ : f₂ ≫ E.hom = f₁ ≫ E.hom := by rw [← Over.w π, reassoc_of% h']
  let F₁ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₁ rfl
  let F₂ : Over.mk (f₁ ≫ E.hom) ⟶ E := Over.homMk f₂ h₂
  have hF : F₂ ≫ π = F₁ ≫ π := by
    apply Over.OverMorphism.ext
    exact h'.symm
  let d := torsorDiff (G := T) π F₁ F₂ hF
  have hd : d • F₁ = F₂ := torsorDiff_smul (G := T) π F₁ F₂ hF
  have hm : F₂ ≫ p = d • (F₁ ≫ p) := by
    rw [← hd]
    have e : γ[T, E] ≫ p = (T ◁ p) ≫ γ[T, A1] := IsModHom.smul_hom
    change (lift d F₁ ≫ γ[T, E]) ≫ p = lift d (F₁ ≫ p) ≫ γ[T, A1]
    rw [Category.assoc, e, lift_whiskerLeft_assoc]
  have hc : (testCocycle split χ y f₁ f₂ h).val =
      (charUnit split χ (U := Over.mk (f₁ ≫ E.hom)) d).val :=
    torsorCocycle_val π (testBase y) split χ f₁ f₂ h rfl h₂ hF
  rw [hc]
  exact (lineCoordA_comp F₂ p).symm.trans ((congrArg lineCoordA hm).trans
    ((characterAct_coord split χ d (F₁ ≫ p)).trans
      (congrArg ((charUnit split χ d).val * ·) (lineCoordA_comp F₁ p))))

/-- The map to the affine line with the coordinate attached to a section is equivariant. -/
private theorem testFun_isModHom (lineFam : ∀ y : (sliceExtension BG).CoGrothendieck,
    CocycleLine (testProj y) (testCocycle split χ y)) (y : (sliceExtension BG).CoGrothendieck)
    (s : Γ((testLine split χ lineFam y).line.obj, ⊤)) :
    letI := characterAct split χ
    IsModHom T (lineOfCoord (Z := (testTorsor y).E) (testFun split χ lineFam y s)) := by
  let := characterAct split χ
  let E := (testTorsor y).E
  let π := (testTorsor y).π
  let p := lineOfCoord (Z := E) (testFun split χ lineFam y s)
  have hπ : γ[T, E] ≫ π = snd T E ≫ π := IsFppfGTorsor.actOver (G := T) (π := π)
  refine ⟨?_⟩
  change γ[T, E] ≫ p = (T ◁ p) ≫ γ[T, A1]
  have hsmul : (T ◁ p) ≫ γ[T, A1] = fst T E • (snd T E ≫ p) := by
    change _ = lift (fst T E) (snd T E ≫ p) ≫ γ[T, A1]
    congr 1
  rw [hsmul]
  apply lineCoordA_ext
  refine (lineCoordA_comp γ[T, E] p).trans (Eq.trans ?_
    (characterAct_coord split χ (fst T E) (snd T E ≫ p)).symm)
  refine Eq.trans ?_ (congrArg ((charUnit split χ (fst T E)).val * ·)
    (lineCoordA_comp (snd T E) p)).symm
  have hcoord : lineCoordA p = testFun split χ lineFam y s := lineCoordA_lineOfCoord (Z := E) _
  rw [hcoord]
  have h : (snd T E).left ≫ testProj y = γ[T, E].left ≫ testProj y := by
    have : γ[T, E].left ≫ π.left = (snd T E).left ≫ π.left := congrArg CommaMorphism.left hπ
    dsimp only [testProj]
    rw [reassoc_of% this]
  have hw₁ : (snd T E).left ≫ E.hom = (T ⊗ E).hom := Over.w (snd T E)
  have hw₂ : γ[T, E].left ≫ E.hom = (T ⊗ E).hom := Over.w γ[T, E]
  have hF : (Over.homMk γ[T, E].left hw₂ : Over.mk (T ⊗ E).hom ⟶ E) ≫ π =
      (Over.homMk (snd T E).left hw₁ : Over.mk (T ⊗ E).hom ⟶ E) ≫ π := by
    apply Over.OverMorphism.ext
    exact congrArg CommaMorphism.left hπ
  have hd : fst T E = torsorDiff (G := T) π (Over.homMk (snd T E).left hw₁ : Over.mk (T ⊗ E).hom ⟶ E)
      (Over.homMk γ[T, E].left hw₂) hF := by
    refine eq_torsorDiff (G := T) π _ _ _ _ ?_
    change lift (fst T E) (snd T E) ≫ γ[T, E] = γ[T, E]
    rw [lift_fst_snd, Category.id_comp]
  have hc : (testCocycle split χ y (snd T E).left γ[T, E].left h).val =
      (charUnit split χ (U := Over.mk (T ⊗ E).hom) (fst T E)).val :=
    (torsorCocycle_val π (testBase y) split χ (snd T E).left γ[T, E].left h hw₁ hw₂ hF).trans
      (congrArg (fun d => (charUnit split χ (U := Over.mk (T ⊗ E).hom) d).val) hd.symm)
  refine (lineCoord_compat (testLine split χ lineFam y) s (snd T E).left γ[T, E].left h).trans ?_
  rw [hc]

/-- The sections of the character line module over a test object identify with the
equivariant maps from the torsor of that object to the affine line. -/
theorem characterLineModule_sections_equiv (split : Tgrp ≅ splitTorusOver S σ) (χ : σ →₀ ℤ) :
    letI := characterAct split χ
    let Sec := (characterLineModule split χ).carrier.val.presheaf ⋙ forget AddCommGrpCat
    ∃ ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
        ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
          ({ X := A1, mod := inferInstance } : Mod (Over S) T)),
      (∀ y, Function.Bijective (ε y)) ∧
      ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) (s : Sec.obj (op y)),
        ε y' (Sec.map f.op s) = (torsorTotalSpace Tgrp).map ((Ω).map f) ≫ ε y s := by
  let lineData : ∀ y : (sliceExtension BG).CoGrothendieck,
      CocycleLine (testProj y) (testCocycle split χ y) :=
    fun y => Classical.choice (nonempty_torsorCocycleLine (testTorsor y).π (testBase y) split χ)
  let := characterAct split χ
  change let Sec := (testModule split χ lineData).carrier.val.presheaf ⋙ forget AddCommGrpCat
    ∃ ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
        ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
          ({ X := A1, mod := inferInstance } : Mod (Over S) T)),
      (∀ y, Function.Bijective (ε y)) ∧
      ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) (s : Sec.obj (op y)),
        ε y' (Sec.map f.op s) = (torsorTotalSpace Tgrp).map ((Ω).map f) ≫ ε y s
  intro Sec
  let ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
      ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
        ({ X := A1, mod := inferInstance } : Mod (Over S) T)) := fun y s =>
    { hom := lineOfCoord (Z := (testTorsor y).E) (testFun split χ lineData y s)
      isModHom := testFun_isModHom split χ lineData y s }
  have hε : ∀ y s, lineCoordA (Z := (testTorsor y).E) (ε y s).hom = testFun split χ lineData y s :=
    fun y s => lineCoordA_lineOfCoord (Z := (testTorsor y).E) _
  refine ⟨ε, fun y => ⟨fun s s' h => ?_, fun φ => ?_⟩, fun {y' y} f s => ?_⟩
  · have h1 : testFun split χ lineData y s = testFun split χ lineData y s' :=
      (hε y s).symm.trans ((congrArg (fun (m : (torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
        ({ X := A1, mod := inferInstance } : Mod (Over S) T)) =>
          lineCoordA (Z := (testTorsor y).E) m.hom) h).trans (hε y s'))
    obtain ⟨t, -, ht⟩ := existsUnique_lineCoord (testLine split χ lineData y) (testFun split χ lineData y s)
      (fun f₁ f₂ e => lineCoord_compat (testLine split χ lineData y) s f₁ f₂ e)
    exact (ht s rfl).trans (ht s' h1.symm).symm
  · let p : (testTorsor y).E ⟶ A1 := φ.hom
    have hp : IsModHom T p := φ.isModHom
    obtain ⟨t, ht, -⟩ := existsUnique_lineCoord (testLine split χ lineData y) (lineCoordA p)
      (fun f₁ f₂ e => testCocycle_of_isModHom split χ y p hp f₁ f₂ e)
    exact ⟨t, Mod.Hom.ext (lineCoordA_ext ((hε y t).trans ht))⟩
  · have hmap : Sec.map f.op s = (testIso split χ lineData f).hom.app ⊤
        (f.base.pullbackSections (testLine split χ lineData y).line.obj ⊤ s) := by
      change (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base
          (testLine split χ lineData y).line).symm ≫
          eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (testLine split χ lineData y).line) ≫
          (testIso split χ lineData f).hom).app ⊤
        (f.base.pullbackSections (testLine split χ lineData y).line.obj ⊤ s) = _
      rw [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    have hfun : testFun split χ lineData y' (Sec.map f.op s) =
        (testMap f).left.appTop.hom (testFun split χ lineData y s) := by
      have h1 := testIso_spec split χ lineData f ⊤ s ⊤ le_top le_top
      have h2 : f.base.pullbackSectionsLE (testLine split χ lineData y).line.obj ⊤ (f.base ⁻¹ᵁ ⊤)
          le_rfl s = f.base.pullbackSections (testLine split χ lineData y).line.obj ⊤ s :=
        Scheme.Hom.pullbackSectionsLE_self _ _ _ _
      rw [hmap]
      refine Eq.trans ?_ (h1.trans ?_)
      · exact congrArg (fun a => lineCoord (testLine split χ lineData y').triv ⊤ ⊤
          (testProj y').preimage_top.ge ((testIso split χ lineData f).hom.app ⊤ a)) h2.symm
      · change ((testMap f).left.appLE ⊤ ((testMap f).left ⁻¹ᵁ ⊤) le_rfl).hom _ =
          ((testMap f).left.app ⊤).hom _
        rw [Scheme.Hom.appLE_eq_app]
        rfl
    apply Mod.Hom.ext
    change (ε y' (Sec.map f.op s)).hom = testMap f ≫ (ε y s).hom
    apply lineCoordA_ext
    exact (hε y' _).trans (hfun.trans ((congrArg ((testMap f).left.appTop.hom) (hε y s)).symm.trans
      (lineCoordA_comp (testMap f) (ε y s).hom).symm))

/-- The finite locally free line on the classifying stack of a split torus attached to a
character, together with the identification of its sections over a test object with the
equivariant maps from the torsor to the affine line. -/
theorem exists_characterModule :
    ∃ E : StackFiniteLocallyFreeModule (quotientStackOver T (Over.mk (𝟙 S))).X,
      (∀ x : (quotientStackOver T (Over.mk (𝟙 S))).X.toSchPseudofunctor.CoGrothendieck,
        ∀ t : x.base, (E.pullback x).rank t = 1) ∧
      (∀ y : (sliceExtension BG).CoGrothendieck,
        let P : QuotientStackObj T (Over.mk (𝟙 S)) ((Ω).obj y).base := ((Ω).obj y).fiber
        ∃ D : CocycleLine
            (P.π.left ≫ ((sliceExtensionTotalComparisonProjection BG).app y).hom)
            (torsorCocycle P.π ((sliceExtensionTotalComparisonProjection BG).app y) split χ),
          Nonempty ((E.pullback y).obj ≅ D.line.obj)) ∧
      letI := characterAct split χ
      let Sec := E.carrier.val.presheaf ⋙ forget AddCommGrpCat
      ∃ ε : ∀ y : (sliceExtension BG).CoGrothendieck, Sec.obj (op y) →
          ((torsorTotalSpace Tgrp).obj ((Ω).obj y) ⟶
            ({ X := A1, mod := inferInstance } : Mod (Over S) T)),
        (∀ y, Function.Bijective (ε y)) ∧
        ∀ {y' y : (sliceExtension BG).CoGrothendieck} (f : y' ⟶ y) (s : Sec.obj (op y)),
          ε y' (Sec.map f.op s) = (torsorTotalSpace Tgrp).map ((Ω).map f) ≫ ε y s := by
  let lineData : ∀ y : (sliceExtension BG).CoGrothendieck,
      CocycleLine (testProj y) (testCocycle split χ y) :=
    fun y => Classical.choice (nonempty_torsorCocycleLine (testTorsor y).π (testBase y) split χ)
  refine ⟨testModule split χ lineData, fun x t => (testLine split χ lineData x).rank t,
    fun y => ⟨testLine split χ lineData y, ⟨Iso.refl _⟩⟩, ?_⟩
  exact characterLineModule_sections_equiv split χ

end HodgeAtoms.Stack
