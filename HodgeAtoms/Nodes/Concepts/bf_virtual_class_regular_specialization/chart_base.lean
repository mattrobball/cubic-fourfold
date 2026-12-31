module

public import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public section

open CategoryTheory Opposite AlgebraicGeometry Limits TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A closed base change of the ambient scheme pulls back on each
ordinary chart from the corresponding closed base change of its affine base. -/
theorem regularSpecialization_chartBase
    {S' S : StackInGroupoids.{0}} {P P' : Scheme.{0}}
    (j : StackInGroupoids.Hom S' S) (hj : IsClosedImmersion j)
    (p : StackInGroupoids.Hom (schemeStack P) S)
    (p' : StackInGroupoids.Hom (schemeStack P') S')
    (k : P' ⟶ P) [AlgebraicGeometry.IsClosedImmersion k]
    (sq : IsTwoCartesian p' (schemeStackMap k) j p)
    (A : CommRingCat.{0}) (W : Scheme.{0}) (eW : W ≅ Spec A)
    (Q : Scheme.{0}) (r : Q ⟶ P) (u : Q ⟶ W)
    (v : StackInGroupoids.Hom (schemeStack W) S)
    (cell : Nonempty (@Iso _ Pseudofunctor.StrongTrans.homCategory
      ((schemeStackMap r).vcomp p) ((schemeStackMap u).vcomp v))) :
    ∃ (V C : Scheme.{0}) (_ : IsAffine V) (b : C ⟶ Q) (g : C ⟶ P') (s : C ⟶ V)
      (a : V ⟶ Spec A), IsPullback b g r k ∧ IsPullback b s (u ≫ eW.hom) a := by
  obtain ⟨δ⟩ := cell
  obtain ⟨V, i, w, hi, hw⟩ := exists_scheme_closed_chart j hj v
  have fac {T : Scheme.{0}} (f : T ⟶ Q) :
      (∃ g : T ⟶ P', g ≫ k = f ≫ r) ↔ ∃ s : T ⟶ V, s ≫ i = f ≫ u := by
    rw [chartFactors sq, chartFactors hw]
    let e := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ ⟨op T⟩)).app ⟨⟨f⟩⟩
    constructor
    · rintro ⟨x, ⟨h⟩⟩
      exact ⟨x, ⟨h ≪≫ e⟩⟩
    · rintro ⟨x, ⟨h⟩⟩
      exact ⟨x, ⟨h ≪≫ e.symm⟩⟩
  have : IsAffine W := isAffine_of_isAffineHom eW.hom
  have : IsAffine V := isAffine_of_isAffineHom i
  let b := pullback.fst r k
  let g := pullback.snd r k
  obtain ⟨s, hs⟩ := (fac b).mp ⟨g, pullback.condition.symm⟩
  refine ⟨V, _, inferInstance, b, g, s, i ≫ eW.hom, IsPullback.of_hasPullback r k,
    IsPullback.mk' (by rw [← Category.assoc, ← hs, Category.assoc]) ?_ ?_⟩
  · exact fun _ _ _ h _ => (cancel_mono b).mp h
  intro T f l h
  have hl : l ≫ i = f ≫ u := (cancel_mono eW.hom).mp (by simpa only [Category.assoc] using h.symm)
  obtain ⟨m, hm⟩ := (fac f).mpr ⟨l, hl⟩
  refine ⟨pullback.lift f m hm.symm, pullback.lift_fst _ _ _, (cancel_mono i).mp ?_⟩
  rw [Category.assoc, hs, hl, ← Category.assoc, show b = pullback.fst r k from rfl,
    pullback.lift_fst]

end HodgeAtoms.Stack
