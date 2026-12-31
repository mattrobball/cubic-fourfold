module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section

public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Étale-local section of an algebraic space through its smooth locus: if the smooth
locus of `X → T` admits a scheme chart `Y → T` (smooth, mapping to `X` over `T`) meeting
the fibre over `t`, then there is an étale neighbourhood `W` of `t` in `T` and a section
of the pulled-back family over `W` factoring through that smooth chart. (The chart
hypothesis is the form in which the sibling statement
`smoothLocus_smooth_surjective` will supply "the smooth locus is smooth over `T` and
meets every fibre": there is as yet no smooth-locus presheaf for algebraic spaces in the
libraries.) -/
@[blueprint "marked_curve_family_fppf_recognition.etale_locally.exists_etale_section_smooth_locus"]
theorem exists_etale_section_smoothLocus {T : Scheme.{u}} (X : SchemePresheaf.{u})
    (π : X ⟶ yoneda.obj T) (_hXalg : TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace X)
    (t : T)
    (hchart : ∃ (Y : Scheme.{u}) (q : yoneda.obj Y ⟶ X) (πY : Y ⟶ T),
      q ≫ π = yoneda.map πY ∧ Smooth πY ∧ ∃ y : Y, πY y = t) :
    ∃ (W : Scheme.{u}) (hW : W ⟶ T) (_ : Etale hW) (w : W), hW w = t ∧
      ∃ (Y : Scheme.{u}) (q : yoneda.obj Y ⟶ X) (πY : Y ⟶ T),
        q ≫ π = yoneda.map πY ∧ Smooth πY ∧
        ∃ σ : W ⟶ Y, σ ≫ πY = hW ∧
          ∃ τ : yoneda.obj W ⟶ pullback π (yoneda.map hW),
            τ ≫ pullback.fst π (yoneda.map hW) = yoneda.map σ ≫ q := by
  obtain ⟨Y, q, πY, hq, hπYsm, y, hy⟩ := hchart
  haveI : Smooth πY := hπYsm
  obtain ⟨W, hW, hWet, w, hw, σ, hσ⟩ := exists_etale_section_of_smooth πY y
  refine ⟨W, hW, hWet, w, by rw [hw, hy], Y, q, πY, hq, hπYsm, σ, hσ, ?_⟩
  refine ⟨pullback.lift (yoneda.map σ ≫ q) (𝟙 _) ?_, pullback.lift_fst _ _ _⟩
  simp [Category.assoc, hq, ← yoneda.map_comp, hσ]

end HodgeAtoms.Stack
