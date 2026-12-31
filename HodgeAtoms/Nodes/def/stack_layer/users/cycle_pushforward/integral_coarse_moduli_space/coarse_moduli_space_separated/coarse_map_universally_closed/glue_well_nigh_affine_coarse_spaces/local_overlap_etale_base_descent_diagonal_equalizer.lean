module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Diagonal

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The equalizer of two maps from a scheme to an algebraic space is represented by a
scheme, via the representable diagonal. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_local_overlap_etale_base_descent_diagonal_equalizer"]
theorem glueWellNighAffine_localOverlap_etaleBaseDescent_diagonalEqualizer (A : AlgSpace.{u})
    (S : Scheme.{u}) (a b : yoneda.obj S ⟶ A.obj) :
    ∃ (E : Scheme.{u}) (ι : E ⟶ S) (e : yoneda.obj E ⟶ A.obj),
      Mono ι ∧ LocallyOfFiniteType ι ∧ LocallyQuasiFinite ι ∧ IsSeparated ι ∧
      yoneda.map ι ≫ a = e ∧ yoneda.map ι ≫ b = e ∧
      ∀ (T : Scheme.{u}) (t : T ⟶ S), yoneda.map t ≫ a = yoneda.map t ≫ b →
        ∃ l : T ⟶ E, l ≫ ι = t := by
  classical
  have hdiag := A.property.diagonal_locallyQuasiFinite
  set g : yoneda.obj S ⟶ A.obj ⨯ A.obj := prod.lift a b with hg
  have hprop := hdiag.property g (hdiag.rep.fst g) (hdiag.rep.snd g)
    (hdiag.rep.isPullback g)
  obtain ⟨⟨⟨hLFT, hLQF⟩, hSep⟩, hMono⟩ := hprop
  have haeq : yoneda.map (hdiag.rep.snd g) ≫ a = hdiag.rep.fst g := by
    have h := congrArg (· ≫ prod.fst) (hdiag.rep.w g).symm
    simpa [g] using h
  have hbeq : yoneda.map (hdiag.rep.snd g) ≫ b = hdiag.rep.fst g := by
    have h := congrArg (· ≫ prod.snd) (hdiag.rep.w g).symm
    simpa [g] using h
  refine ⟨hdiag.rep.pullback g, hdiag.rep.snd g, hdiag.rep.fst g, hMono, hLFT, hLQF,
    hSep, haeq, hbeq, ?_⟩
  intro T t ht
  set i : yoneda.obj T ⟶ A.obj := yoneda.map t ≫ a with hi_def
  have hi : i ≫ diag A.obj = yoneda.map t ≫ g := by
    apply prod.hom_ext
    · simp [i, g]
    · simp [i, g, ht]
  exact ⟨hdiag.rep.lift i t hi, hdiag.rep.lift_snd i t hi⟩

end HodgeAtoms.Stack
