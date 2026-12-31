module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts.slice.api
public import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.AffineSpace
import HodgeAtoms.Nodes.«def».chow.edidin_graham_standard_pair_geometry

import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.standard_pair_charts.slice.projective_point

set_option linter.unusedSectionVars false

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.ComplexPoint
open MonoidalCategory CartesianMonoidalCategory HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "G" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1)))

/-- If `f` followed by `g` and an isomorphism `q` is an open immersion after an isomorphism of the
source, then so is `f` followed by `g`. -/
private theorem isOpenImmersion_comp_of_iso {A A' E Q P : Scheme.{0}} (t : A' ⟶ A) [IsIso t]
    (f : A ⟶ E) (w : A' ⟶ E) (hw : w = t ≫ f) (g : E ⟶ Q) (q : Q ⟶ P) [IsIso q]
    (h : IsOpenImmersion (w ≫ g ≫ q)) : IsOpenImmersion (f ≫ g) := by
  have e : f ≫ g = inv t ≫ (w ≫ g ≫ q) ≫ inv q := by simp [hw]
  rw [e]
  infer_instance

/-- The coordinates of the composite with the affine space of a map with prescribed coordinates. -/
private theorem slice_coordinates {s : ℕ} (r : Fin (s + 1) → Γ(complexAffineSpace (Fin s), ⊤))
    {I σ : Type} (labels : I ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
    (coords : I ≃ ULift.{0} (Fin 1) × σ) {A' : Scheme.{0}} (t : A' ⟶ complexAffineSpace (Fin s))
    (f : complexAffineSpace (Fin s) ⟶ AffineSpace I S) (w : A' ⟶ AffineSpace I S)
    (hw : w = t ≫ f)
    (hf : ∀ j, f.appTop (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) = r j) (k : σ) :
    w.appTop (AffineSpace.coord S (coords.symm (⟨0⟩, k))) =
      t.appTop (r (labels (coords.symm (⟨0⟩, k))).2.down) := by
  subst hw
  rw [Scheme.Hom.comp_appTop, ← hf]
  have h : labels.symm (⟨0⟩, ⟨(labels (coords.symm (⟨0⟩, k))).2.down⟩) =
      coords.symm (⟨0⟩, k) := by
    rw [Equiv.symm_apply_eq]
    exact Prod.ext (Subsingleton.elim _ _) rfl
  rw [h]
  rfl

/-- The projection from a product with one factor is an isomorphism. -/
private theorem isIso_pi_π_unique {C : Type*} [Category C] [HasFiniteProducts C] (P : C) :
    IsIso (Pi.π (fun _ : ULift.{0} (Fin 1) => P) ⟨0⟩) := by
  refine ⟨Pi.lift fun _ => 𝟙 P, ?_, by simp⟩
  apply Pi.hom_ext
  intro b
  obtain rfl := Subsingleton.elim b ⟨0⟩
  simp

/-- An isomorphism onto a product with one factor, followed by the projection, is an isomorphism of
the underlying schemes. -/
private theorem isIso_hom_comp_pi_π_left {B : Scheme.{0}} {Y : Over B} (P : Over B)
    (e : Y ≅ ∏ᶜ fun _ : ULift.{0} (Fin 1) => P) :
    IsIso (e.hom ≫ Pi.π (fun _ : ULift.{0} (Fin 1) => P) ⟨0⟩).left := by
  haveI := isIso_pi_π_unique P
  exact inferInstanceAs (IsIso ((Over.forget B).map (e.hom ≫ Pi.π _ ⟨0⟩)))

/-- A bijection between the labels in one block. -/
private theorem exists_block_equiv {I σ : Type} {s : ℕ}
    (labels : I ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
    (coords : I ≃ ULift.{0} (Fin 1) × σ) :
    ∃ τ : σ ≃ Fin (s + 1), ∀ k, τ k = (labels (coords.symm (⟨0⟩, k))).2.down :=
  ⟨(Equiv.uniqueProd σ (ULift.{0} (Fin 1))).symm.trans (coords.symm.trans (labels.trans
    ((Equiv.uniqueProd _ (ULift.{0} (Fin 1))).trans Equiv.ulift))), fun _ => rfl⟩

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency false in
/-- For the standard rank-one stable pair, every slice morphism from the affine
`s`-space into the torsor object whose coordinates are the `insertNth` deformation of the
affine coordinates is an open immersion when followed by the torsor projection. -/
theorem mkStandardStablePair_rankOne_slice_openImmersion (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ)) (i : Fin (s + 1)) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    let A : Over S := Over.mk (complexAffineSpace (Fin s) ↘ S)
    letI := a.pair.action
    ∀ (labels : ULift.{0} (Fin a.pair.dimension) ≃ ULift.{0} (Fin 1) × ULift.{0} (Fin (s + 1)))
      (σ : A ⟶ a.pair.torsorObject.E),
      (∀ j : Fin (s + 1),
        (σ ≫ a.pair.openTorsor.eps).left.appTop
          (AffineSpace.coord S (labels.symm (⟨0⟩, ⟨j⟩))) =
          i.insertNth (α := fun _ => Γ(A.left, ⊤)) (1 : Γ(A.left, ⊤)) (AffineSpace.coord S) j) →
      IsOpenImmersion (σ ≫ a.pair.torsorObject.π).left := by
  intro a A
  letI := a.pair.action
  intro labels σ hσ
  let h := edidinGrahamStandardPair_geometry (K := ℂ) 1 (max (s + 1) 1) (by omega)
  let a₀ := Classical.choose h
  letI := a₀.action
  obtain ⟨e, coords, -, -, -, hproj, -⟩ := (Classical.choose_spec (Classical.choose_spec h)).2
  obtain ⟨τ, hτ⟩ := exists_block_equiv labels coords
  let R₀ := CommRingCat.of (MvPolynomial (Fin s) ℂ)
  let hA : complexAffineSpace (Fin s) ≅ Spec R₀ :=
    AffineSpace.SpecIso.{0} (n := Fin s) (CommRingCat.of ℂ)
  let W₀ : (Spec R₀).asOver S ⟶ a₀.openTorsor.E := Over.homMk (hA.inv ≫ σ.left) (by
    rw [Category.assoc]
    exact (congrArg (hA.inv ≫ ·) (Over.w σ)).trans (AffineSpace.SpecIso_inv_over _))
  obtain ⟨hf, hEq⟩ := hproj R₀ W₀ ⟨0⟩
  have : IsIso (e.hom ≫ Pi.π _ (⟨0⟩ : ULift.{0} (Fin 1))).left := by
    exact isIso_hom_comp_pi_π_left _ e
  refine isOpenImmersion_comp_of_iso hA.inv σ.left W₀.left rfl a₀.openTorsor.π.left
    (e.hom ≫ Pi.π _ (⟨0⟩ : ULift.{0} (Fin 1))).left ?_
  have hEq' : W₀.left ≫ a₀.openTorsor.π.left ≫ (e.hom ≫ Pi.π _ (⟨0⟩ : ULift.{0} (Fin 1))).left =
    _ := hEq
  rw [hEq']
  refine isOpenImmersion_fromOfGlobalSections_insertNth i τ (τ.symm i) (τ.apply_symm_apply i)
    _ rfl _ (fun k => ?_) hf
  refine (slice_coordinates _ labels coords hA.inv (σ ≫ a.pair.openTorsor.eps).left _
    (by rfl) hσ k).trans ?_
  rw [← hτ]
  generalize τ k = m
  refine Fin.succAboveCases i ?_ (fun n => ?_) m
  · simp
  · simp only [Fin.insertNth_apply_succAbove]
    exact AffineSpace.SpecIso_inv_appTop_coord (CommRingCat.of ℂ) n

end HodgeAtoms
