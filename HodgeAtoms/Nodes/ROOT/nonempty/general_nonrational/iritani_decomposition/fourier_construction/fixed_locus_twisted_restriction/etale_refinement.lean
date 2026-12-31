module
public import Hironaka.Scheme.Defs
public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.Analysis.Complex.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.EtaleLocalSection
import StacksFrontier.AlgebraicGeometry.Topologies.BigSites.VCoveringRefinement
import StacksFrontier.AlgebraicGeometry.Chow.RelativeCycles.SmoothSupportSpecialization

public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

theorem bigJFixed_etale_refinement {V U : Over S} (v : V ⟶ U) [Smooth v.left]
    [LocallyOfFiniteType U.hom] (x : Over.mk (𝟙 S) ⟶ V) :
    ∃ W : Over S, ConnectedSpace W.left ∧ IsAffine W.left ∧ FiniteType W.hom ∧
      ∃ w : W ⟶ V, Etale (w ≫ v).left ∧ ∃ t : Over.mk (𝟙 S) ⟶ W, t ≫ w = x := by
  let p := x.left (IsLocalRing.closedPoint ℂ)
  let f := v.left
  obtain ⟨B,hB,hb,-⟩ := exists_isAffineOpen_mem_and_subset (X := U.left) (x := f p)
    (U := ⊤) trivial
  have hpb : p ∈ f ⁻¹ᵁ B := hb
  obtain ⟨D,hD,hp,hd⟩ := exists_isAffineOpen_mem_and_subset hpb
  have hs : Stacks.InfinitesimalLifting.SmoothAt f p :=
    (Stacks.InfinitesimalLifting.smoothAt_iff_exists_affine f p).2
      ⟨D,B,hD,hB,hp,hd,f.smooth_appLE hB hD hd⟩
  obtain ⟨d,A,hA,ha,hAB,π,hπ,hcomp⟩ :=
    Stacks.AlgebraicGeometry.exists_affine_open_etale_affineSpace f p B hB hpb hs
  have lift : ∀ {Y : Scheme.{0}} (a : S ⟶ Y) (O : Y.Opens),
      a (IsLocalRing.closedPoint ℂ) ∈ O → ∃ b : S ⟶ O.toScheme, b ≫ O.ι = a := by
    intro Y a O ho
    have hr : Set.range a ⊆ Set.range O.ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z,rfl⟩
      rw [Subsingleton.elim z (IsLocalRing.closedPoint ℂ)]
      exact ho
    exact ⟨IsOpenImmersion.lift O.ι a hr, IsOpenImmersion.lift_fac _ _ _⟩
  obtain ⟨a,ha'⟩ := lift x.left A ha
  let b := a ≫ f.resLE B A hAB
  let k := B.ι ≫ U.hom
  have bk : b ≫ k = 𝟙 S := by
    dsimp only [b,k]
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι_assoc, ← Category.assoc, ha', Over.w, Over.w]
    rfl
  let σ := AffineSpace.homOfVector (𝟙 B.toScheme)
    (fun j : ULift.{0} (Fin d) => k.appTop ((a ≫ π).appTop (AffineSpace.coord B.toScheme j)))
  have he : a ≫ π = b ≫ σ := by
    apply AffineSpace.hom_ext
    · simp [σ,hcomp,b]
    · intro j
      rw [Scheme.Hom.comp_appTop b σ]
      simp only [σ, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop b k, bk]
      simp
  let P := pullback π σ
  let r := pullback.fst π σ ≫ A.ι
  let y : S ⟶ P := pullback.lift a b he
  have yr : y ≫ r = x.left := by simp [y,r,ha']
  have er : Etale (r ≫ f) := by
    have eq : r ≫ f = pullback.snd π σ ≫ B.ι := by
      dsimp only [r]
      rw [Category.assoc, ← Scheme.Hom.resLE_comp_ι f hAB, ← hcomp,
        Category.assoc π, pullback.condition_assoc]
      simp [σ]
    rw [eq]
    infer_instance
  have : IsAffine A.toScheme := hA
  have : IsAffine B.toScheme := hB
  have : IsAffine P := by unfold P; infer_instance
  have : LocallyOfFiniteType ((r ≫ f) ≫ U.hom) := by infer_instance
  have : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian ((r ≫ f) ≫ U.hom)
  let z := y (IsLocalRing.closedPoint ℂ)
  let C : P.Opens := ⟨connectedComponent z,
    Stacks.Chow.isOpen_connectedComponent_of_isLocallyNoetherian z⟩
  have hc : IsAffine C.toScheme := Stacks.AlgebraicGeometry.isAffine_of_isClopen C
    ⟨isClosed_connectedComponent,C.isOpen⟩
  obtain ⟨t,ht⟩ := lift y C mem_connectedComponent
  let W := Over.mk ((C.ι ≫ r) ≫ V.hom)
  let w : W ⟶ V := Over.homMk (C.ι ≫ r) rfl
  have tw : t ≫ w.left = x.left := by
    change t ≫ C.ι ≫ r = _
    rw [← Category.assoc, ht, yr]
  have et : Etale (w ≫ v).left := by
    change Etale ((C.ι ≫ r) ≫ f)
    rw [Category.assoc]
    infer_instance
  have ft : FiniteType W.hom := by
    rw [← Over.w (w ≫ v)]
    have : IsAffine W.left := hc
    exact FiniteType.mk
  refine ⟨W, ?_, hc, ft, w, et, Over.homMk t ?_, Over.OverMorphism.ext tw⟩
  · exact isConnected_iff_connectedSpace.mp (isConnected_connectedComponent (x := z))
  · rw [← Over.w w, ← Category.assoc, tw, Over.w]
end HodgeAtoms
