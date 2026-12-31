module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.ProjectiveBundle.BlowUp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison.blowup_affine_chart_conormal_comparison

import Hironaka.Scheme.BlowUp.InverseImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.smooth_center_normal_cone.regular_immersion_conormal_algebra_public.ConormalComparisonIso
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Let `I` be an ideal sheaf on `X` with `I` quasi-coherent as an `𝒪_X`-module, and suppose that on
every affine open `U = Spec A` of `X`, with `I = I(U)`, the canonical graded map
`Sym_{A/I}(I/I²) → ⊕ₙ Iⁿ/Iⁿ⁺¹` is an isomorphism. Then the base change along `Z = V(I) ⟶ X` of
Hironaka's closed immersion `Bl_I X ⟶ P(I) = Proj_X (Sym I)` over `X`, namely the induced map
`Bl_I X ×_X Z ⟶ P(I) ×_X Z`, is an isomorphism. Over `U` it is `Proj` of the comparison map
`Sym_{A/I}(I/I²) = Sym_A(I) ⊗_A A/I → Rees(I) ⊗_A A/I = ⊕ₙ Iⁿ/Iⁿ⁺¹` (Fulton, Intersection Theory,
Appendix B.6; Stacks, Tag 0FVA). -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.exceptional_bundle_comparison"]
theorem HodgeAtoms.exceptional_bundle_comparison
    {X : Scheme.{u}} (I : X.IdealSheafData) [I.toModules.IsQuasicoherent]
    (hI : ∀ U : X.affineOpens, HodgeAtoms.ConormalComparisonIso (I.ideal U)) :
    IsIso (pullback.map I.blowUpπ I.subschemeι I.toModules.projectiveBundleπ I.subschemeι
      I.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
      (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
      (by rw [Category.comp_id, Category.id_comp])) := by
  let f := pullback.map I.blowUpπ I.subschemeι I.toModules.projectiveBundleπ I.subschemeι
    I.blowUpToProjectiveBundle (𝟙 _) (𝟙 _)
    (by rw [Scheme.IdealSheafData.blowUpToProjectiveBundle_π, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  let cover : (pullback I.toModules.projectiveBundleπ I.subschemeι).OpenCover :=
    I.subschemeCover.openCover.pullback₁ (pullback.snd I.toModules.projectiveBundleπ I.subschemeι)
  change IsIso f
  refine IsZariskiLocalAtTarget.of_openCover (P := MorphismProperty.isomorphisms Scheme)
    cover fun index => ?_
  let U : X.affineOpens := index
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)))
  let j := I.subschemeCover.f U
  have hc : IsPullback q j U.2.fromSpec I.subschemeι := I.isPullback_fromSpec U
  -- Restrict a Cartesian chart to the corresponding affine open of the centre.
  have baseChange {Y YU : Scheme.{u}} {p : Y ⟶ X} {pU : YU ⟶ Spec Γ(X, U.1)}
      {i : YU ⟶ Y} (h : IsPullback (pU ≫ U.2.isoSpec.inv) i U.1.ι p) :
      ∃ k : pullback pU q ⟶ pullback p I.subschemeι,
        IsPullback (pullback.snd pU q) k j (pullback.snd p I.subschemeι) ∧
        k ≫ pullback.fst p I.subschemeι = pullback.fst pU q ≫ i := by
    have hSpec : IsPullback pU i U.2.fromSpec p := by
      refine h.of_iso (Iso.refl _) U.2.isoSpec (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) ?_ (by simp)
      change U.1.ι ≫ 𝟙 X = U.2.isoSpec.hom ≫ U.2.isoSpec.inv ≫ U.1.ι
      simp
    have houter := (IsPullback.of_hasPullback pU q).flip.paste_vert hSpec
    rw [hc.w] at houter
    have hinner := houter.of_bot' (IsPullback.of_hasPullback p I.subschemeι).flip
    exact ⟨_, hinner, (IsPullback.of_hasPullback p I.subschemeι).flip.lift_snd _ _ _⟩
  let B := relativeGluingDataOf I (affineBlowUpNatTrans_equifibered I)
  let P := projectiveBundleGluingData I.toModules
  let bπ := affineBlowUp.π (I.ideal U)
  let pπ := affineProjectiveBundle.π Γ(X, U.1) Γ(I.toModules, U.1)
  have hbChart : IsPullback (bπ ≫ U.2.isoSpec.inv) (colimit.ι B.functor U)
      U.1.ι I.blowUpπ := B.isPullback_natTrans_ι_toBase U
  have hpChart : IsPullback (pπ ≫ U.2.isoSpec.inv) (colimit.ι P.functor U)
      U.1.ι I.toModules.projectiveBundleπ := P.isPullback_natTrans_ι_toBase U
  obtain ⟨b, hb, hb_fst⟩ := baseChange hbChart
  obtain ⟨p, hp, hp_fst⟩ := baseChange hpChart
  let fU := pullback.map bπ q pπ q (I.blowUpChart U) (𝟙 _) (𝟙 _)
    (by rw [I.blowUpChart_π, Category.comp_id])
    (by rw [Category.comp_id, Category.id_comp])
  have hfU : IsIso fU := HodgeAtoms.blowup_affine_chart_conormal_comparison I U (hI U)
  have chart_comm :
      colimit.ι B.functor U ≫ I.blowUpToProjectiveBundle =
        I.blowUpChart U ≫ colimit.ι P.functor U := ι_colimMap I.blowUpNatTrans U
  have f_snd : f ≫ pullback.snd I.toModules.projectiveBundleπ I.subschemeι =
      pullback.snd I.blowUpπ I.subschemeι := by simp [f]
  have fU_snd : fU ≫ pullback.snd pπ q = pullback.snd bπ q := by simp [fU]
  have f_fst : f ≫ pullback.fst I.toModules.projectiveBundleπ I.subschemeι =
      pullback.fst I.blowUpπ I.subschemeι ≫ I.blowUpToProjectiveBundle := by simp [f]
  have fU_fst : fU ≫ pullback.fst pπ q =
      pullback.fst bπ q ≫ I.blowUpChart U := by simp [fU]
  -- The global map restricts to the base change of the affine blow-up chart.
  have hcomm : fU ≫ p = b ≫ f := by
    apply pullback.hom_ext
    · erw [Category.assoc fU p, hp_fst, ← Category.assoc fU, fU_fst,
        Category.assoc, ← chart_comm, ← Category.assoc, ← hb_fst,
        Category.assoc, ← f_fst, ← Category.assoc]
    · erw [Category.assoc fU p, ← hp.w, ← Category.assoc fU, fU_snd,
        hb.w, Category.assoc b f, f_snd]
      rfl
  have hlocal : IsPullback fU b p f := by
    refine IsPullback.of_right ?_ hcomm hp
    erw [fU_snd, f_snd]
    exact hb
  let e := hp.flip.isoPullback
  have e_fst : e.hom ≫ cover.f index = p := hp.flip.isoPullback_hom_fst
  have hcover : IsPullback (fU ≫ e.hom) b (cover.f index) f := by
    refine hlocal.of_iso (Iso.refl _) e (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm
      ((Category.comp_id b).trans (Category.id_comp b).symm)
      ((Category.comp_id p).trans e_fst.symm)
      ((Category.comp_id f).trans (Category.id_comp f).symm)
  change IsIso (cover.pullbackHom f index)
  let eSource := hcover.flip.isoPullback
  have hSourceIso : IsIso eSource.hom := eSource.isIso_hom
  have hhom : eSource.hom ≫ cover.pullbackHom f index = fU ≫ e.hom :=
    hcover.flip.isoPullback_hom_snd
  have hIso : IsIso (fU ≫ e.hom) := IsIso.comp_isIso' hfU e.isIso_hom
  exact IsIso.of_isIso_fac_left (f := eSource.hom) (h := fU ≫ e.hom) (hh := hIso) hhom

end
