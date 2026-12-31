module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.abstract_lattice_and_formal_monomials
public import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import Hironaka.Scheme.BlowUp.BlowUpMap
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Constructions.ProjectiveSpace
import StacksFrontier.AlgebraicGeometry.ProjectiveSpace.SmoothOfRelativeDimension
import StacksFrontier.AlgebraicGeometry.Picard.DiagonalFibreDivisor
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartier.PrincipalOfInvertible

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "Z[" X "," I "]" => Over.mk ((I).subschemeι ≫ (X).hom)
local notation "C[" X "," I "]" => masterBlowupCentre X I

/-- The section of the center times the projective line lifts to the blowup along the zero section. -/
@[blueprint "blowup_strict_fiber_lift_from_point"]
theorem blowupStrictFiberLiftFromPoint
    (S : Scheme) (X : Over S)
    (I : X.left.IdealSheafData)
    (z : Over.mk (𝟙 S) ⟶ Z[X,I]) :
    ∃ (f : (Pline[S]).left ⟶ C[X,I].blowUp),
      f ≫ C[X,I].blowUpπ ≫ (fst X Pline[S]).left =
        ProjectiveSpace.toBase (Fin 2) S ≫ z.left ≫ I.subschemeι ∧
      f ≫ C[X,I].blowUpπ ≫ (snd X Pline[S]).left = 𝟙 _ := by
  let p : (Pline[S]).left ⟶ S := ProjectiveSpace.toBase (Fin 2) S
  let e : S ⟶ (Pline[S]).left := (scalingActionEndpoint (B := S) (0 : Fin 2)).left
  let C := C[X,I]
  let u := masterBlowupCentreSubschemeIso X I
  have hz : z.left ≫ I.subschemeι ≫ X.hom = 𝟙 S := Over.w z
  have he : e ≫ p = 𝟙 S := Over.w (scalingActionEndpoint (B := S) (0 : Fin 2))
  have : IsSeparated p := inferInstance
  have : SmoothOfRelativeDimension 1 p :=
    Stacks.AlgebraicGeometry.projectiveSpaceOver.smoothOfRelativeDimension 1 S
  have hcomm :
      (p ≫ z.left ≫ I.subschemeι) ≫ X.hom = 𝟙 (Pline[S]).left ≫ p := by
    rw [Category.assoc, Category.assoc, hz, Category.comp_id, Category.id_comp]
  let g : (Pline[S]).left ⟶ (X ⊗ Pline[S]).left :=
    pullback.lift (p ≫ z.left ≫ I.subschemeι) (𝟙 (Pline[S]).left) hcomm
  have hgfst : g ≫ (fst X (Pline[S])).left = p ≫ z.left ≫ I.subschemeι :=
    pullback.lift_fst _ _ hcomm
  have hgsnd : g ≫ (snd X (Pline[S])).left = 𝟙 (Pline[S]).left :=
    pullback.lift_snd _ _ hcomm
  let b : S ⟶ C.subscheme := z.left ≫ u.hom
  have hze : z.left ≫ I.subschemeι ≫ X.hom ≫ e = e := by
    rw [← Category.assoc z.left I.subschemeι (X.hom ≫ e)]
    rw [← Category.assoc (z.left ≫ I.subschemeι) X.hom e]
    rw [Category.assoc z.left I.subschemeι X.hom, hz]
    exact Category.id_comp e
  have hw : e ≫ g = b ≫ C.subschemeι := by
    apply pullback.hom_ext
    · calc (e ≫ g) ≫ (fst X (Pline[S])).left
          = e ≫ (p ≫ z.left ≫ I.subschemeι) := by rw [Category.assoc, hgfst]
        _ = z.left ≫ I.subschemeι := by rw [← Category.assoc, he, Category.id_comp]
        _ = (z.left ≫ u.hom) ≫ C.subschemeι ≫ (fst X (Pline[S])).left := by
            rw [Category.assoc, masterBlowupCentreSubschemeIso_hom_comp_subschemeι_fst]
        _ = (b ≫ C.subschemeι) ≫ (fst X (Pline[S])).left := by
            rw [← Category.assoc]
    · calc (e ≫ g) ≫ (snd X (Pline[S])).left
          = e := by rw [Category.assoc, hgsnd, Category.comp_id]
        _ = z.left ≫ I.subschemeι ≫ X.hom ≫ e := hze.symm
        _ = (z.left ≫ u.hom) ≫ C.subschemeι ≫ (snd X (Pline[S])).left := by
            rw [← masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd, Category.assoc]
        _ = (b ≫ C.subschemeι) ≫ (snd X (Pline[S])).left := by
            rw [← Category.assoc]
  have hPull : IsPullback e b g C.subschemeι :=
    IsPullback.mk' hw
      (fun {T} φ φ' hfst _ => by
        have hcomp := congrArg (fun m : T ⟶ (Pline[S]).left => m ≫ p) hfst
        rw [Category.assoc, Category.assoc, he, Category.comp_id, Category.comp_id] at hcomp
        exact hcomp)
      (fun {T} a d hsq => by
        let l : T ⟶ S := d ≫ u.inv ≫ I.subschemeι ≫ X.hom
        have hle : l ≫ e = a := by
          calc l ≫ e
              = d ≫ u.inv ≫ (I.subschemeι ≫ X.hom ≫ e) := by
                  simp only [l, Category.assoc]
            _ = d ≫ u.inv ≫ (u.hom ≫ C.subschemeι ≫ (snd X (Pline[S])).left) := by
                  rw [← masterBlowupCentreSubschemeIso_hom_comp_subschemeι_snd]
            _ = d ≫ C.subschemeι ≫ (snd X (Pline[S])).left := by
                  rw [Iso.inv_hom_id_assoc]
            _ = (a ≫ g) ≫ (snd X (Pline[S])).left := by
                  rw [← Category.assoc, ← hsq]
            _ = a := by rw [Category.assoc, hgsnd, Category.comp_id]
        have hlb : l ≫ b = d := by
          apply (cancel_mono C.subschemeι).1
          calc (l ≫ b) ≫ C.subschemeι
              = l ≫ (e ≫ g) := by rw [Category.assoc, hw]
            _ = a ≫ g := by rw [← Category.assoc, hle]
            _ = d ≫ C.subschemeι := hsq
        exact ⟨l, hle, hlb⟩)
  have hker : e.ker = C.comap g := by
    rw [Scheme.IdealSheafData.ker_eq_comap_of_isPullback C.subschemeι hPull,
      Scheme.IdealSheafData.ker_subschemeι]
  have hCart : Stacks.Divisors.IsEffectiveCartierDivisor (C.comap g) := by
    rw [← hker]
    exact Stacks.Hilbert.isEffectiveCartierDivisor_ker_section e he
  have hInv : (C.comap g).IsInvertible := by
    intro x
    obtain ⟨U, t, hx, heq, hreg⟩ :=
      Stacks.Divisors.exists_affineOpens_ideal_eq_span_of_isEffectiveCartierDivisor
        (C.comap g) hCart x
    exact ⟨U, hx, t, hreg, heq⟩
  refine ⟨Scheme.IdealSheafData.blowUp.lift C g hInv, ?_, ?_⟩
  · rw [Scheme.IdealSheafData.blowUp.lift_π_assoc]
    exact hgfst
  · rw [Scheme.IdealSheafData.blowUp.lift_π_assoc]
    exact hgsnd

end HodgeAtoms.BlowupCoefficientRings
