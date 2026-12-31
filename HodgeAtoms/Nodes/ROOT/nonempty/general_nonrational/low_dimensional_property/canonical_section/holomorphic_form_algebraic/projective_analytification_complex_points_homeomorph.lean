module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.coherent_dolbeault_comparison.scheme_lft_of_over_complex
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Oka.Analytification.GAGA.SheafAnalytification
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.canonical_section.gaga_global_sections.projective_analytification_hironaka_bridge

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace HodgeAtoms

/-- The underlying topological space of the analytification of a projective complex scheme
is its complex-point space, compatibly with the map to the scheme. -/
@[blueprint "projective_analytification_complex_points_homeomorph"]
theorem projectiveAnalytificationComplexPointsHomeomorph
    (Y : Over (Spec (CommRingCat.of ℂ))) [IsProjective Y.hom]
    (hLFT : LocallyOfFiniteType Y.hom) :
    let T := schemeLFTOfOverComplex Y hLFT
    ∃ e : (ComplexAnalytic.analytification.obj T).toLocallyRingedSpace.toTopCat ≃ₜ ComplexPoint Y,
      ∀ x, (ComplexAnalytic.analytificationπLRS T).base x = (e x).underlying := by
  obtain ⟨P⟩ := (inferInstance : IsProjective Y.hom).nonempty_presentation
  let _ := P.isClosedImmersion
  let hI := closed_immersion_kernel_ideal_coherent P.ambientDimension P.immersion
  let d := closed_subscheme_analytification_for_closed_immersion P.ambientDimension P.immersion
  obtain ⟨eO, hπ⟩ := projectiveAnalytification_hironaka_bridge Y.hom P hI
  let r := TopCat.homeoOfIso (LocallyRingedSpace.forgetToTop.mapIso eO)
  let Z := Over.mk (P.immersion.ker.subschemeι ≫
    ProjectiveSpace.toBase (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)))
  let k : Y ≅ Z := Over.isoMk (asIso P.immersion.toImage) (by
    change P.immersion.toImage ≫ P.immersion.imageι ≫ _ = _
    rw [← Category.assoc, P.immersion.toImage_imageι, P.immersion_toBase])
  have hD := closed_subscheme_quotient_descent P.ambientDimension P.immersion.ker hI
  have hDescended : ∃ t : _ ≃ₜ ComplexPoint Z,
      ∀ x, d.descendedHom.base x = (t x).underlying := by
    rw [d.descendedHom_eq]
    exact ⟨_, (Classical.choose_spec (Classical.choose_spec hD).1.2).1.1⟩
  obtain ⟨t, hd⟩ := hDescended
  refine ⟨r.trans (t.trans (Point.isoMapHomeomorph k.symm)), ?_⟩
  intro x
  change (ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT)).base x =
    (Point.map k.inv (t (r x))).underlying
  rw [Point.underlying_map]
  have hbase : (ComplexAnalytic.analytificationπLRS (schemeLFTOfOverComplex Y hLFT)).base x =
      d.sourceHom.base (r x) :=
    (congrArg (fun f : (ComplexAnalytic.analytification.obj
      (schemeLFTOfOverComplex Y hLFT)).toLocallyRingedSpace ⟶ Y.left.toLocallyRingedSpace =>
        f.base x) hπ).symm
  rw [hbase, d.sourceHom_eq_comp]
  change (asIso P.immersion.toImage).inv (d.descendedHom.base (r x)) =
    (asIso P.immersion.toImage).inv ((t (r x)).underlying)
  exact congrArg (fun y : P.immersion.ker.subscheme => (asIso P.immersion.toImage).inv y)
    (hd (r x))

end HodgeAtoms
