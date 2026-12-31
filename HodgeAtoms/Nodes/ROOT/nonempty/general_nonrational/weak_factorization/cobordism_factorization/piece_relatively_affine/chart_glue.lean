module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.RelativeGitChamber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.basic
public import HodgeAtoms.Nodes.Concepts.RelativeGitChamber_public.isInvertible_lineBundleTensorPow
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartRingHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_res
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_mul_right
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartMap_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chart_gluing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.piece_relatively_affine.chartOpen_affine
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.RelativeProj.Basic

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing
  (QuasiCoherentGradedAlgebra)
open scoped MonObj

namespace HodgeAtoms

/-- Common basic neighbourhood: given two affine opens `W`, `W'` of a scheme `Y` and a
point `y ∈ W ∩ W'`, there is an affine open `W''` containing `y`, contained in both, which
is a basic open both of `W` (for a section `g` over `W`) and of `W'` (for a section `h`
over `W'`). -/
theorem exists_common_basicOpen {Y : Scheme} {W W' : Y.affineOpens} {y : Y}
    (hy : y ∈ W.1 ⊓ W'.1) :
    ∃ (W'' : Y.affineOpens) (g : Γ(Y, W.1)) (h : Γ(Y, W'.1)),
      y ∈ W''.1 ∧ W'' ≤ W ∧ W'' ≤ W' ∧ W''.1 = Y.basicOpen g ∧ W''.1 = Y.basicOpen h := by
  classical
  obtain ⟨hyW, hyW'⟩ := hy
  obtain ⟨h, hhW, hyh⟩ := W'.2.exists_basicOpen_le (V := W.1) ⟨y, hyW⟩ hyW'
  obtain ⟨g, hgDh, hyg⟩ := W.2.exists_basicOpen_le (V := Y.basicOpen h) ⟨y, hyh⟩ hyW
  have hgW' : Y.basicOpen g ≤ W'.1 := hgDh.trans (Y.basicOpen_le h)
  haveI : IsLocalization.Away g Γ(Y, Y.basicOpen g) := W.2.isLocalization_basicOpen g
  haveI : IsLocalization.Away h Γ(Y, Y.basicOpen h) := W'.2.isLocalization_basicOpen h
  have halg_g : ∀ r : Γ(Y, W.1), algebraMap Γ(Y, W.1) Γ(Y, Y.basicOpen g) r =
      Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op r := fun r => rfl
  have halg_h : ∀ r : Γ(Y, W'.1), algebraMap Γ(Y, W'.1) Γ(Y, Y.basicOpen h) r =
      Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op r := fun r => rfl
  obtain ⟨n, a, hn⟩ := IsLocalization.Away.surj g
    (Y.presheaf.map (homOfLE hgW').op h)
  obtain ⟨m, b, hm⟩ := IsLocalization.Away.surj h
    (Y.presheaf.map (homOfLE hhW).op g)
  simp only [halg_g] at hn
  simp only [halg_h] at hm
  have hclaimA : Y.basicOpen (a * g) = Y.basicOpen g ⊓ Y.basicOpen h := by
    ext z
    constructor
    · intro hz
      have hzW : z ∈ W.1 := (Y.basicOpen_le (a * g)) hz
      have hunit : IsUnit (Y.presheaf.germ W.1 z hzW (a * g)) :=
        (Y.mem_basicOpen (a * g) z hzW).mp hz
      rw [map_mul] at hunit
      have hgunit : IsUnit (Y.presheaf.germ W.1 z hzW g) :=
        isUnit_of_mul_isUnit_right hunit
      have haunit : IsUnit (Y.presheaf.germ W.1 z hzW a) :=
        isUnit_of_mul_isUnit_left hunit
      refine ⟨(Y.mem_basicOpen g z hzW).mpr hgunit, ?_⟩
      have hzW' : z ∈ W'.1 := hgW' ((Y.mem_basicOpen g z hzW).mpr hgunit)
      have hzg : z ∈ Y.basicOpen g := (Y.mem_basicOpen g z hzW).mpr hgunit
      have hgerm : Y.presheaf.germ (Y.basicOpen g) z hzg
          ((Y.presheaf.map (homOfLE hgW').op h) *
            (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) ^ n) =
        Y.presheaf.germ (Y.basicOpen g) z hzg
          (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a) :=
        congrArg (Y.presheaf.germ (Y.basicOpen g) z hzg) hn
      rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm
      have hhunit : IsUnit (Y.presheaf.germ W'.1 z hzW' h) :=
        isUnit_of_mul_isUnit_left (hgerm.symm ▸ haunit)
      exact (Y.mem_basicOpen h z hzW').mpr hhunit
    · intro hz
      obtain ⟨hzg, hzh⟩ := hz
      have hzW : z ∈ W.1 := (Y.basicOpen_le g) hzg
      have hzW' : z ∈ W'.1 := (Y.basicOpen_le h) hzh
      have hgunit : IsUnit (Y.presheaf.germ W.1 z hzW g) :=
        (Y.mem_basicOpen g z hzW).mp hzg
      have hhunit : IsUnit (Y.presheaf.germ W'.1 z hzW' h) :=
        (Y.mem_basicOpen h z hzW').mp hzh
      have hgerm : Y.presheaf.germ (Y.basicOpen g) z hzg
          ((Y.presheaf.map (homOfLE hgW').op h) *
            (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op g) ^ n) =
        Y.presheaf.germ (Y.basicOpen g) z hzg
          (Y.presheaf.map (homOfLE (Y.basicOpen_le g)).op a) :=
        congrArg (Y.presheaf.germ (Y.basicOpen g) z hzg) hn
      rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm
      have haunit : IsUnit (Y.presheaf.germ W.1 z hzW a) :=
        hgerm ▸ (hhunit.mul (hgunit.pow n))
      exact (Y.mem_basicOpen (a * g) z hzW).mpr (by rw [map_mul]; exact haunit.mul hgunit)
  have hclaimB : Y.basicOpen (b * h) = Y.basicOpen h ⊓ Y.basicOpen g := by
    ext z
    constructor
    · intro hz
      have hzW' : z ∈ W'.1 := (Y.basicOpen_le (b * h)) hz
      have hunit : IsUnit (Y.presheaf.germ W'.1 z hzW' (b * h)) :=
        (Y.mem_basicOpen (b * h) z hzW').mp hz
      rw [map_mul] at hunit
      have hhunit : IsUnit (Y.presheaf.germ W'.1 z hzW' h) :=
        isUnit_of_mul_isUnit_right hunit
      have hbunit : IsUnit (Y.presheaf.germ W'.1 z hzW' b) :=
        isUnit_of_mul_isUnit_left hunit
      refine ⟨(Y.mem_basicOpen h z hzW').mpr hhunit, ?_⟩
      have hzh : z ∈ Y.basicOpen h := (Y.mem_basicOpen h z hzW').mpr hhunit
      have hzW : z ∈ W.1 := hhW hzh
      have hgerm : Y.presheaf.germ (Y.basicOpen h) z hzh
          ((Y.presheaf.map (homOfLE hhW).op g) *
            (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) ^ m) =
        Y.presheaf.germ (Y.basicOpen h) z hzh
          (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op b) :=
        congrArg (Y.presheaf.germ (Y.basicOpen h) z hzh) hm
      rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm
      have hgunit : IsUnit (Y.presheaf.germ W.1 z hzW g) :=
        isUnit_of_mul_isUnit_left (hgerm.symm ▸ hbunit)
      exact (Y.mem_basicOpen g z hzW).mpr hgunit
    · intro hz
      obtain ⟨hzh, hzg⟩ := hz
      have hzW' : z ∈ W'.1 := (Y.basicOpen_le h) hzh
      have hzW : z ∈ W.1 := (Y.basicOpen_le g) hzg
      have hhunit : IsUnit (Y.presheaf.germ W'.1 z hzW' h) :=
        (Y.mem_basicOpen h z hzW').mp hzh
      have hgunit : IsUnit (Y.presheaf.germ W.1 z hzW g) :=
        (Y.mem_basicOpen g z hzW).mp hzg
      have hgerm : Y.presheaf.germ (Y.basicOpen h) z hzh
          ((Y.presheaf.map (homOfLE hhW).op g) *
            (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op h) ^ m) =
        Y.presheaf.germ (Y.basicOpen h) z hzh
          (Y.presheaf.map (homOfLE (Y.basicOpen_le h)).op b) :=
        congrArg (Y.presheaf.germ (Y.basicOpen h) z hzh) hm
      rw [map_mul, map_pow, TopCat.Presheaf.germ_res_apply,
        TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply] at hgerm
      have hbunit : IsUnit (Y.presheaf.germ W'.1 z hzW' b) :=
        hgerm ▸ (hgunit.mul (hhunit.pow m))
      exact (Y.mem_basicOpen (b * h) z hzW').mpr (by rw [map_mul]; exact hbunit.mul hhunit)
  refine ⟨⟨Y.basicOpen (a * g), W.2.basicOpen (a * g)⟩, a * g, b * h, ?_, ?_, ?_, rfl,
    hclaimA.trans (inf_comm _ _ |>.trans hclaimB.symm)⟩
  · show y ∈ Y.basicOpen (a * g)
    rw [hclaimA]
    exact ⟨hyg, hyh⟩
  · exact Y.basicOpen_le (a * g)
  · show Y.basicOpen (a * g) ≤ W'.1
    rw [hclaimA]
    exact inf_le_right.trans (Y.basicOpen_le h)

end HodgeAtoms
