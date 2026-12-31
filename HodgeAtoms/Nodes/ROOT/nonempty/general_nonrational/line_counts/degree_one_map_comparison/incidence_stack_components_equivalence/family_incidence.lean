module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.good_line_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.projective_coordinate_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.standard_projective_comparison
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.family_unique
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.affine_normalForm_neighborhood
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.degree_one_map_comparison.incidence_stack_components_equivalence.line_gives_incidence

public section

open AlgebraicGeometry CategoryTheory Limits

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

/-- A family of lines lying on a cubic gives a morphism to its incidence
subscheme, even when the base of the family is nonreduced. -/
theorem GoodLineFamily.incidence
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    {T : Scheme.{0}} {s : T ⟶ Spec (CommRingCat.of ℂ)} (G : GoodLineFamily T s)
    (hwT : G.w ≫ structureInc = s)
    (f : G.C ⟶ («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1.left)
    (hf : f ≫ cubicHypersurfaceInclusion F hF hhom ≫ (standardProjectiveComparison 5).hom = G.f) :
    let coeff : Fin 4 → MvPolynomial (Fin 6 ⊕ Fin 6) ℂ := fun k =>
      (MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
        (fun r => Polynomial.C (MvPolynomial.X (Sum.inl r)) +
          Polynomial.C (MvPolynomial.X (Sum.inr r)) * Polynomial.X)
        F).coeff k
    ∀ (I : Inc.IdealSheafData),
      (∀ (A : Type) [CommRing A] [Algebra ℂ A] (x y : Fin 6 → A)
        (hx : Ideal.span (Set.range x) = ⊤) (hy : Ideal.span (Set.range y) = ⊤)
        (g : Spec (CommRingCat.of A) ⟶ Inc),
        g ≫ openImmP5 ≫ pullback.fst incidenceToBaseP5 incidenceToBaseP5 =
          projectiveCoordinatePoint (R := ℂ) x hx →
        g ≫ openImmP5 ≫ pullback.snd incidenceToBaseP5 incidenceToBaseP5 =
          projectiveCoordinatePoint (R := ℂ) y hy →
        ((∃ h : Spec (CommRingCat.of A) ⟶ I.subscheme, h ≫ I.subschemeι = g) ↔
          ∀ k : Fin 4, MvPolynomial.aeval (Sum.elim x y) (coeff k) = 0)) →
      ∃ h : T ⟶ I.subscheme, h ≫ I.subschemeι = G.w := by
  classical
  intro coeff I hI
  have hex := fun t : T => exists_affine_normalForm_neighborhood s G.w hwT t
  choose A hA_comm hA_alg u hu ht hu_s x y hx hy i j hxi d hd hxu hyu using hex
  letI : ∀ t, CommRing (A t) := hA_comm
  letI : ∀ t, Algebra ℂ (A t) := hA_alg
  letI : ∀ t, IsOpenImmersion (u t) := hu
  have localLift (t : T) : ∃ z : Spec (CommRingCat.of (A t)) ⟶ I.subscheme,
      z ≫ I.subschemeι = u t ≫ G.w := by
    obtain ⟨l, hl⟩ := line_data (x t) (y t) (i t) (j t) (hxi t) (d t) (hd t)
    obtain ⟨e, _, he⟩ := chart_normalForm G (u t) (hu_s t) (x t) (y t)
      (hx t) (hy t) (i t) (j t) (hxi t) (d t) (hd t) (hxu t) (hyu t) l hl
    apply (hI (A t) (x t) (y t) (hx t) (hy t) (u t ≫ G.w)
      ((Category.assoc _ _ _).trans (hxu t)) ((Category.assoc _ _ _).trans (hyu t))).mpr
    apply cubic_line_incidence_equations F hF hhom (x t) (y t) (i t) (j t)
      (hxi t) (d t) (hd t) l hl
    refine ⟨e.inv ≫ pullback.fst G.π (u t) ≫ f, ?_⟩
    rw [Category.assoc, Category.assoc, hf, he, Iso.inv_hom_id_assoc]
  choose z hz using localLift
  let 𝒰 : T.OpenCover := Scheme.Cover.mkOfCovers T (fun t => Spec (CommRingCat.of (A t)))
    (fun t => u t) (fun t => ⟨t, ht t⟩) (fun t => hu t)
  have compat (i j : T) :
      pullback.fst (u i) (u j) ≫ z i = pullback.snd (u i) (u j) ≫ z j := by
    apply (cancel_mono I.subschemeι).mp
    rw [Category.assoc, Category.assoc, hz, hz, pullback.condition_assoc]
  refine ⟨𝒰.glueMorphisms z compat, Scheme.Cover.hom_ext 𝒰 _ _ ?_⟩
  intro t
  have h : u t ≫ 𝒰.glueMorphisms z compat = z t :=
    Scheme.Cover.ι_glueMorphisms 𝒰 z compat t
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ I.subschemeι) h).trans (hz t))

end HodgeAtoms
