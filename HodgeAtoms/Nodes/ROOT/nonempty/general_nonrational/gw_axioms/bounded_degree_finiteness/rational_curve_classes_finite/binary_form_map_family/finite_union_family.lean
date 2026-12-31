module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization.data_leaf1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing_public.oneCyclePairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle_public.imageCycle

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.stable_map_image_cycle

namespace HodgeAtoms

/-- Finitely many covering families combine into one covering family over their disjoint union:
the union of the families for the degrees in the finite set `S` covers every degree-`S` map. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_axioms.bounded_degree_finiteness.rational_curve_classes_finite.binary_form_map_family.finite_union_family"]
theorem binaryFormFiniteUnionFamily
    {Y : Scheme.{0}} (f : Y ⟶ Spec (.of ℂ)) [IsProper f] {n : ℕ}
    [IsProper (standardProjectiveO1 n).1.hom]
    [IsNoetherian ℙ(Fin 2; Spec (.of ℂ))]
    (j : Y ⟶ (standardProjectiveO1 n).1.left) (S : Finset ℕ)
    (h : ∀ d ∈ S, ∃ (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType q)
        (_ : QuasiCompact q) (F : ℙ(Fin 2; T) ⟶ Y),
        F ≫ f = ProjectiveSpace.toBase (Fin 2) T ≫ q ∧
        ∀ g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y,
          g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) →
          cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
              (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
            (d : ℤ) →
          ∃ t : Spec (.of ℂ) ⟶ T, t ≫ q = 𝟙 _ ∧
            g = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
                (terminal.from T) (terminal.from _) t (𝟙 _) (𝟙 _)
                (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F) :
    ∃ (T : Scheme.{0}) (q : T ⟶ Spec (.of ℂ)) (_ : LocallyOfFiniteType q) (_ : QuasiCompact q)
      (F : ℙ(Fin 2; T) ⟶ Y), F ≫ f = ProjectiveSpace.toBase (Fin 2) T ≫ q ∧
      ∀ g : ℙ(Fin 2; Spec (.of ℂ)) ⟶ Y,
        g ≫ f = ProjectiveSpace.toBase (Fin 2) (Spec (.of ℂ)) →
        (∃ d ∈ S, cycle_group_and_degree_pairing.one_cycle_pairing.oneCyclePairing
            (standardProjectiveO1 n).1.hom (standardProjectiveO1 n).2 (imageCycle (g ≫ j)) =
          (d : ℤ)) →
        ∃ t : Spec (.of ℂ) ⟶ T, t ≫ q = 𝟙 _ ∧
          g = pullback.map (terminal.from (Spec (.of ℂ))) (terminal.from _)
              (terminal.from T) (terminal.from _) t (𝟙 _) (𝟙 _)
              (terminal.hom_ext _ _) (terminal.hom_ext _ _) ≫ F := by
  classical
  choose T q hft hqc F hF hcover using fun d : S ↦ h d d.property
  let Q : (∐ T) ⟶ Spec (.of ℂ) := Sigma.desc q
  let ιP (d : S) : ℙ(Fin 2; T d) ⟶ ℙ(Fin 2; ∐ T) :=
    pullback.map (terminal.from (T d)) (terminal.from _) (terminal.from (∐ T))
      (terminal.from _) (Sigma.ι T d) (𝟙 _) (𝟙 _)
      (terminal.hom_ext _ _) (terminal.hom_ext _ _)
  have hQft : LocallyOfFiniteType Q := by
    have : IsZariskiLocalAtSource @LocallyOfFiniteType :=
      HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{0})
    refine (IsZariskiLocalAtSource.iff_of_openCover
      (P := @LocallyOfFiniteType.{0}) (f := Q) (sigmaOpenCover T)).mpr ?_
    intro d
    change LocallyOfFiniteType (Sigma.ι T d ≫ Q)
    simpa [Q] using hft d
  have hQqc : QuasiCompact Q := by
    have : Finite (sigmaOpenCover T).I₀ := inferInstanceAs (Finite S)
    have (d : (sigmaOpenCover T).I₀) : CompactSpace ((sigmaOpenCover T).X d) :=
      @QuasiCompact.compactSpace_of_compactSpace _ _ (q d) (hqc d) inferInstance
    have : CompactSpace (∐ T : Scheme) := (sigmaOpenCover T).compactSpace
    infer_instance
  have hpb (d : S) : IsPullback (ProjectiveSpace.toBase (Fin 2) (T d)) (ιP d)
      (Sigma.ι T d) (ProjectiveSpace.toBase (Fin 2) (∐ T)) := by
    unfold ProjectiveSpace.toBase
    refine (IsPullback.of_right ?_ ?_ (IsPullback.of_hasPullback (terminal.from (∐ T)) _).flip).flip
    · simpa only [ιP, ProjectiveSpace, pullback.map, pullback.lift_snd, Category.comp_id, terminal.comp_from] using
        (IsPullback.of_hasPullback (terminal.from (T d)) _).flip
    · simp only [ιP, ProjectiveSpace, pullback.map, pullback.lift_fst]
  have (d : S) : IsOpenImmersion (ιP d) :=
    MorphismProperty.of_isPullback (hpb d) (inferInstance : IsOpenImmersion (Sigma.ι T d))
  have hrange (d : S) : (ιP d).opensRange =
      ProjectiveSpace.toBase (Fin 2) (∐ T) ⁻¹ᵁ (Sigma.ι T d).opensRange := by
    simpa only [Scheme.Hom.preimage_top, Scheme.Hom.image_top_eq_opensRange] using
      IsOpenImmersion.image_preimage_eq_preimage_image_of_isPullback (hpb d) ⊤
  have hcol : Nonempty (IsColimit (Cofan.mk _ ιP)) := by
    apply nonempty_isColimit_cofanMk_of
    · have hcov : ⨆ d, (Sigma.ι T d).opensRange = ⊤ :=
        (sigmaOpenCover T).iSup_opensRange
      simp only [hrange, ← Scheme.Hom.preimage_iSup, hcov, Scheme.Hom.preimage_top]
    · intro a b hab
      change Disjoint ((ιP a).opensRange) ((ιP b).opensRange)
      rw [hrange, hrange, disjoint_iff, ← Scheme.Hom.preimage_inf,
        disjoint_iff.mp (disjoint_opensRange_sigmaι T a b hab), Scheme.Hom.preimage_bot]
  let c := hcol.some
  let G : ℙ(Fin 2; ∐ T) ⟶ Y := c.desc (Cofan.mk Y F)
  have hG (d : S) : ιP d ≫ G = F d := c.fac (Cofan.mk Y F) ⟨d⟩
  refine ⟨∐ T, Q, hQft, hQqc, G, ?_, ?_⟩
  · apply c.hom_ext
    rintro ⟨d⟩
    change ιP d ≫ (G ≫ f) = ιP d ≫ (ProjectiveSpace.toBase (Fin 2) (∐ T) ≫ Q)
    rw [← Category.assoc, hG, hF, ← Category.assoc, ← (hpb d).w, Category.assoc]
    simp [Q]
  · intro g hg hd
    obtain ⟨d, hd, heq⟩ := hd
    obtain ⟨t, ht, hgt⟩ := hcover ⟨d, hd⟩ g hg heq
    refine ⟨t ≫ Sigma.ι T ⟨d, hd⟩, by simpa [Q] using ht, ?_⟩
    rw [hgt, ← hG ⟨d, hd⟩]
    let A := MvPolynomial.homogeneousSubmodule (Fin 2) (ULift.{0} ℤ)
    let _ : GradedRing A := MvPolynomial.gradedAlgebra
    let P : Scheme.{0} := Proj A
    let p := terminal.from P
    simpa only [ιP, Category.id_comp] using!
      (pullback.map_comp_assoc
        (f := terminal.from (Spec (.of ℂ))) (g := p)
        (f' := terminal.from (T ⟨d, hd⟩)) (g' := p)
        (f'' := terminal.from (∐ T)) (g'' := p)
        t (Sigma.ι T ⟨d, hd⟩) (𝟙 P) (𝟙 P) (𝟙 _) (𝟙 _)
        (terminal.hom_ext _ _) (terminal.hom_ext _ _) (terminal.hom_ext _ _)
        (terminal.hom_ext _ _) G)

end HodgeAtoms
