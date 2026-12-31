module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.Syntomic.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.etale_charts_mark
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_line_eval

public section

open CategoryTheory Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The étale chart at a smooth point where the section `δ` meets a marking `μ` in the same
fibre of the family: an affine étale neighbourhood `Spec A` of the base point `s` and an
étale `A[x]`-chart `U` of the curve in which `δ` is the section `x = a` and the marking `μ` is
the section `x = 0`. -/
theorem exists_etale_markedPolynomialChart_section {C S : Scheme.{u}} {f : C ⟶ S}
    [TauCeti.AlgebraicGeometry.PrestableFamily f]
    {δ μ : S ⟶ C} (hδ : δ ≫ f = 𝟙 S) (hμ : μ ≫ f = 𝟙 S)
    (hδ_closed : IsClosedImmersion δ) (hμ_closed : IsClosedImmersion μ)
    (s : S) (hmeet : δ s = μ s) (hsm : δ s ∈ f.smoothLocus) :
    ∃ (A : Type u) (_ : CommRing A) (base : Spec (.of A) ⟶ S)
      (_ : Etale base) (a : A),
      s ∈ Set.range base.base ∧
      ∃ (U : Scheme.{u}) (toSource : U ⟶ C)
        (toChart : U ⟶ Spec (.of (Polynomial A)))
        (lift liftMark : Spec (.of A) ⟶ U),
        Etale toSource ∧ Etale toChart ∧
        toSource ≫ f =
          toChart ≫ (Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A)))) ≫ base ∧
        δ s ∈ Set.range toSource.base ∧
        lift ≫ toSource = base ≫ δ ∧
        liftMark ≫ toSource = base ≫ μ ∧
        IsPullback lift base toSource δ ∧
        IsPullback liftMark base toSource μ ∧
        IsPullback lift (𝟙 (Spec (.of A))) toChart
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom a))) ∧
        IsPullback liftMark (𝟙 (Spec (.of A))) toChart
          (Spec.map (CommRingCat.ofHom (Polynomial.evalRingHom (0 : A)))) := by
  obtain ⟨A, c, base, hb, a, hs, U, t, g, l, m, ht, hg, hw, hr, hl, hm, pl, pm, ql, qm⟩ :=
    exists_etale_markedChart_section hδ hμ hδ_closed hμ_closed s hmeet hsm
  let e := Stacks.Chow.affineLineSpecIsoSpecPolynomial (.of A)
  refine ⟨A, c, base, hb, a, hs, U, t, g ≫ e.hom, l, m, ht, inferInstance,
    ?_, hr, hl, hm, pl, pm, ?_, ?_⟩
  · have he : e.inv ≫ (𝔸(ULift.{u} (Fin 1); Spec (.of A)) ↘ Spec (.of A)) =
        Spec.map (CommRingCat.ofHom (algebraMap A (Polynomial A))) :=
      Stacks.Chow.affineLineSpecIsoSpecPolynomial_inv_over (.of A)
    rw [hw, ← he, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]
  · apply ql.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e <;>
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    exact homOfVector_affineLine_eval (.of A) a
  · apply qm.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) e <;>
      simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
    simpa only [map_zero] using homOfVector_affineLine_eval (.of A) 0

end HodgeAtoms.Stack
