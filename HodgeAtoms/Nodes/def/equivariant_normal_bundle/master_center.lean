module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated
import StacksFrontier.AlgebraicGeometry.CartierAffineLocalConverse.Basic
import TauCeti.Algebra.Regular.SMul
import StacksFrontier.AlgebraicGeometry.Divisors.RegularImmersion.FlatNeighbourhood
import StacksFrontier.AlgebraicGeometry.Divisors.Relative.SmoothSection
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactified_cobordism.projective_bundle_map.api
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.regular_immersion_local_sequence
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.regular_immersion_conormal_locally_free
import HodgeAtoms.Nodes.«def».equivariant_normal_bundle.projective_completion_bundle_smooth

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj

namespace HodgeAtoms

set_option quotPrecheck false

local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The inclusion of the fixed center in the degeneration is a closed immersion, is equivariant
for the trivial action on the center, and has finite locally free conormal sheaf. -/
@[blueprint "degeneration_center_conormal_locally_free"]
theorem degenerationCenter_conormal_locallyFree {S : Scheme} {X : Over S}
    {I : X.left.IdealSheafData} {model : Σ T : Grp (Over S), ModObj T.X Pline[S]}
    (g : degenerationGeometry X I model) :
    ∃ hcl : IsClosedImmersion g.centerComponent.left,
      (letI := g.action
       letI := ModObj.trivialAction model.1.X (Over.mk (I.subschemeι ≫ X.hom))
       IsModHom model.1.X g.centerComponent) ∧
      (letI : IsClosedImmersion g.centerComponent.left := hcl
       Scheme.Modules.isFiniteLocallyFree I.subscheme ((Scheme.Hom.conormal g.centerComponent.left).obj)) := by
  let components := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have hclosed : IsClosedImmersion components.left := g.fixed_closed
  have : Mono components := Over.mono_of_mono_left components
  have hfixed := (g.fixed_universal _ g.centerComponent).mpr
    ⟨coprod.inr, coprod.inr_desc _ _, fun f hf =>
      (cancel_mono components).mp (hf.trans (coprod.inr_desc _ _).symm)⟩
  have over_inr {P Q : Over S} : IsClosedImmersion (coprod.inr : Q ⟶ P ⨿ Q).left :=
    Stacks.AlgebraicGeometry.left_coprod_inr P Q _ inferInstance (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr _ _)
  have hc : IsClosedImmersion g.centerComponent.left := by
    have hincl : (coprod.inr : Over.mk (I.subschemeι ≫ X.hom) ⟶
        (X ⨿ Over.mk (I.blowUpπ ≫ X.hom)) ⨿ Over.mk (I.subschemeι ≫ X.hom)) ≫ components =
        g.centerComponent := by
      rw [coprod.inr_desc]
    have himm : IsClosedImmersion ((coprod.inr : Over.mk (I.subschemeι ≫ X.hom) ⟶
        (X ⨿ Over.mk (I.blowUpπ ≫ X.hom)) ⨿ Over.mk (I.subschemeι ≫ X.hom))).left := over_inr
    rw [← hincl, Over.comp_left]
    exact IsClosedImmersion.comp _ components.left
  refine ⟨hc, ?_, ?_⟩
  · let := g.action
    let := ModObj.trivialAction model.1.X (Over.mk (I.subschemeι ≫ X.hom))
    exact ⟨hfixed.symm⟩
  · have hC : Scheme.Modules.isFiniteLocallyFree I.subscheme
        (Scheme.Hom.conormal I.subschemeι).obj :=
      isFiniteLocallyFree_conormal_of_isRegularClosedImmersion I.subschemeι g.centerRegular
    have := g.conormalQC
    have := g.sumQC
    have := g.unitQC
    have := g.unitProjectiveBundle
    have hπ := projectiveCompletionBundle_smooth (Scheme.Hom.conormal I.subschemeι).obj hC
    let p := g.deformationExceptional.hom ≫ @Scheme.Modules.projectiveBundleπ _ _ g.sumQC
    have hp : Smooth p := by
      have := hπ
      dsimp only [p]
      infer_instance
    have hsec : g.zeroSection ≫ p = 𝟙 I.subscheme := by
      have h := g.zeroSection_trivial_summand
      dsimp only at h
      dsimp only [p]
      rw [reassoc_of% h, Scheme.Modules.projectiveBundleMap_comp_projectiveBundleπ,
        IsIso.inv_hom_id_assoc]
    have : IsImmersion g.zeroSection :=
      Stacks.AlgebraicGeometry.isImmersion_of_comp_eq_id g.zeroSection p hsec
    have hs := Stacks.AlgebraicGeometry.isRegularImmersion_of_smooth_section p g.zeroSection hsec
    let E := (masterBlowupCentre X I).exceptionalDivisor
    have hE : Stacks.AlgebraicGeometry.RegularIdealSheaf.IsRegularImmersion E.subschemeι := by
      refine Stacks.AlgebraicGeometry.isRegularImmersion_subschemeι_of_isEffectiveCartierDivisor E
        ((Stacks.CartierAffineLocalConverse.isEffectiveCartierDivisor_iff_nonZeroDivisor E).mpr
          fun x => ?_)
      obtain ⟨U, hxU, a, ha, hspan⟩ := E.isEffectiveCartier_iff.mp g.deformationCartier x
      exact ⟨U, hxU, a, (TauCeti.isSMulRegular_iff_mem_nonZeroDivisors a).1 ha, hspan⟩
    have hcomp := Stacks.AlgebraicGeometry.isRegularImmersion_comp g.zeroSection E.subschemeι hs hE
    have : IsClosedImmersion g.centerComponent.left := hc
    have : IsClosedImmersion (g.zeroSection ≫ E.subschemeι) := by
      rw [← g.center_eq]
      infer_instance
    have hreg := isRegularClosedImmersion_of_isRegularImmersion _ hcomp
    have transport : ∀ {Y Y' : Scheme} (e : Y = Y') (a : I.subscheme ⟶ Y)
        (b : I.subscheme ⟶ Y'), a ≫ eqToHom e = b → IsRegularClosedImmersion b →
        IsRegularClosedImmersion a := by
      intro Y Y' e a b hab hb
      subst e
      rw [eqToHom_refl, Category.comp_id] at hab
      rw [hab]
      exact hb
    exact isFiniteLocallyFree_conormal_of_isRegularClosedImmersion g.centerComponent.left
      (transport (masterBlowup_left X I) _ _ g.center_eq hreg)

end HodgeAtoms
