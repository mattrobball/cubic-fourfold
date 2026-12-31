module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action_public.standardProjectiveLineScalingAction
public import HodgeAtoms.Nodes.«def».standard_projective_line_scaling_action.morphism_public.scalingActionEndpoint
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
public import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Invertible
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.graded_completions.blowup_coefficient_rings.degeneration_blowup_picard_product_field_fibre
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.resolution_independence.child1.projective_base_change_private.helpers_0
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.o1_euler_degree
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension
import StacksFrontier.AlgebraicGeometry.Variety.Curve.PullbackDegree
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.TensorProduct
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import TauCeti.AlgebraicGeometry.IdealSheaf.Section

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.BlowupCoefficientRings

set_option quotPrecheck false

local notation "S[" K "]" => Spec (CommRingCat.of K)
local notation "Pline[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The generic fibre of `X ×_K ℙ¹_K → X` is the projective line over the function field
of `X`, compatibly with the structure morphisms to the spectrum of the function field. -/
theorem genericFibreIsoOver
    {K : Type} [Field K] (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left]
 :
    ∃ e : pullback (fst X Pline[S[K]]).left
        (X.left.fromSpecStalk (genericPoint ↥X.left)) ≅
        projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)),
      e.hom ≫ (projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)) ↘
          Spec (CommRingCat.of (X.left.presheaf.stalk (genericPoint ↥X.left)))) =
        pullback.snd (fst X Pline[S[K]]).left
          (X.left.fromSpecStalk (genericPoint ↥X.left)) := by
  set η : X.left := genericPoint ↥X.left with hη
  set Fcat := X.left.presheaf.stalk η with hFcat
  set ηmap : Spec Fcat ⟶ X.left := X.left.fromSpecStalk η with hηmap
  set πF : pullback (fst X Pline[S[K]]).left ηmap ⟶ Spec Fcat :=
    pullback.snd _ _ with hπF
  have h1' := IsPullback.of_isLimit
    (pullbackIsPullback (fst X Pline[S[K]]).left ηmap)
  have h1 : IsPullback (pullback.fst (fst X Pline[S[K]]).left ηmap) πF
      (fst X Pline[S[K]]).left ηmap := h1'
  have h2' := IsPullback.of_isLimit
    (pullbackIsPullback X.hom (ProjectiveSpace.toBase (Fin 2) S[K]))
  have h2 : IsPullback (fst X Pline[S[K]]).left (snd X Pline[S[K]]).left X.hom
      (ProjectiveSpace.toBase (Fin 2) S[K]) := h2'
  have hpaste : IsPullback
      (pullback.fst (fst X Pline[S[K]]).left ηmap ≫ (snd X Pline[S[K]]).left) πF
      (ProjectiveSpace.toBase (Fin 2) S[K]) (ηmap ≫ X.hom) :=
    h1.paste_horiz h2.flip
  set e1 : pullback (fst X Pline[S[K]]).left ηmap ≅
      pullback (ProjectiveSpace.toBase (Fin 2) S[K]) (ηmap ≫ X.hom) :=
    hpaste.isoPullback with he1
  have he1_snd : e1.hom ≫ pullback.snd (ProjectiveSpace.toBase (Fin 2) S[K])
      (ηmap ≫ X.hom) = πF :=
    hpaste.isoPullback_hom_snd
  have hterm := @HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.isPullback_projectiveLine_terminal
    Fcat _ (ULift.algebra' ℤ Fcat)
  set e2 : pullback (ProjectiveSpace.toBase (Fin 2) S[K]) (ηmap ≫ X.hom) ≅
      ProjectiveSpace (Fin 2) (Spec Fcat) :=
    HodgeAtoms.projectiveSpaceBaseChangeIso 1 (ηmap ≫ X.hom) with he2
  set e3 : ProjectiveSpace (Fin 2) (Spec Fcat) ≅
      projectiveLine Fcat :=
    hterm.isoPullback.symm with he3
  refine ⟨(e1.trans e2).trans e3, ?_⟩
  have h3 : e3.hom ≫ (projectiveLine Fcat ↘
        Spec (CommRingCat.of Fcat)) =
      ProjectiveSpace.toBase (Fin (1 + 1)) (Spec Fcat) :=
    hterm.isoPullback_inv_fst
  have h2o : e2.hom ≫ ProjectiveSpace.toBase (Fin (1 + 1)) (Spec Fcat) =
      pullback.snd (ProjectiveSpace.toBase (Fin 2) S[K]) (ηmap ≫ X.hom) :=
    HodgeAtoms.projectiveSpaceBaseChangeIso_hom_over 1 (ηmap ≫ X.hom)
  show ((e1.hom ≫ e2.hom) ≫ e3.hom) ≫
      (projectiveLine Fcat ↘
        Spec (CommRingCat.of Fcat)) = πF
  simp only [Category.assoc, h3, h2o]
  exact he1_snd

/-- Over the function field of an integral scheme, every line bundle on the projective line
is a power of the dual of the kernel ideal of a closed-immersion section: this is the
field-fibre step applied over that function field. -/
theorem genericFibreFieldStep
    {K : Type} [Field K] (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left]
    (σ' : Spec (X.left.presheaf.stalk (genericPoint ↥X.left)) ⟶
      projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)))
    [IsClosedImmersion σ']
    (hσ'sec : σ' ≫ (projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)) ↘
        Spec (CommRingCat.of (X.left.presheaf.stalk (genericPoint ↥X.left)))) =
      𝟙 (Spec (X.left.presheaf.stalk (genericPoint ↥X.left))))
    (hσ'eff : σ'.ker.IsEffectiveCartier)
    (N' : InvertibleSheaf (projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)))) :
    ∃ a : ℤ, LineBundleClass.mk N' =
      (LineBundleClass.mk hσ'eff.toInvertibleSheaf.dual) ^ a := by
  haveI : IsIso (σ'.ker.subschemeι ≫
      (projectiveLine (X.left.presheaf.stalk (genericPoint ↥X.left)) ↘
        Spec (CommRingCat.of (X.left.presheaf.stalk (genericPoint ↥X.left))))) :=
    Scheme.Hom.isIso_ker_subschemeι_comp σ' hσ'sec
  exact @HodgeAtoms.BlowupCoefficientRings.degenerationBlowupPicardProductFieldFibre
    _ { (Stacks.AlgebraicGeometry.isField_stalk_genericPoint X.left).toField with
      toCommRing := inferInstanceAs
        (CommRing (X.left.presheaf.stalk (genericPoint ↥X.left))) }
    σ'.ker _ hσ'eff N'

/-- On `Y = X ×_K ℙ¹_K`, the kernel ideal of the infinity section is an effective Cartier
divisor, and after pulling back to the generic fibre of `Y → X` the class of `N` is an integer
power of the class of the dual ideal of this divisor. This is the generic-fibre step of
`degeneration_blowup_picard_product_step`. -/
@[blueprint "degeneration_blowup_picard_product_generic_fibre"]
theorem degenerationBlowupPicardProductGenericFibre
    {K : Type} [Field K]
    (X : Over S[K]) [AlgebraicGeometry.IsIntegral X.left]
    (I : X.left.IdealSheafData)
    (model : Σ T : Grp (Over S[K]), ModObj T.X Pline[S[K]] :=
      standardProjectiveLineScalingAction S[K])
    (g : degenerationGeometry X I model)
    (N : InvertibleSheaf (X ⊗ Pline[S[K]]).left) :
    ∃ (hD : (CartesianMonoidalCategory.lift (𝟙 X)
        (toUnit X ≫ scalingActionEndpoint (B := S[K]) (1 : Fin 2))).left.ker.IsEffectiveCartier)
      (a : ℤ),
      LineBundleClass.pullback
          (pullback.fst (fst X Pline[S[K]]).left
            (X.left.fromSpecStalk (genericPoint ↥X.left)))
          (LineBundleClass.mk N) =
        (LineBundleClass.pullback
          (pullback.fst (fst X Pline[S[K]]).left
            (X.left.fromSpecStalk (genericPoint ↥X.left)))
          (LineBundleClass.mk hD.toInvertibleSheaf.dual)) ^ a := by
  -- The generic point of `X`, its function field, and the map from its spectrum.
  set η : X.left := genericPoint ↥X.left with hη
  set Fcat := X.left.presheaf.stalk η with hFcat
  set ηmap : Spec Fcat ⟶ X.left := X.left.fromSpecStalk η with hηmap
  haveI : Flat ηmap := AlgebraicGeometry.Scheme.flat_fromSpecStalk X.left η
  -- The infinity section `sY : X.left → Y` and its Cartier kernel.
  set sY : X.left ⟶ (X ⊗ Pline[S[K]]).left :=
    (CartesianMonoidalCategory.lift (𝟙 X)
      (toUnit X ≫ scalingActionEndpoint (B := S[K]) (1 : Fin 2))).left with hsY
  have hsFst : sY ≫ pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K]) =
      𝟙 X.left := by
    simp [hsY]
  haveI : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S[K]) :=
    HodgeAtoms.projective_space_smooth_relative_dimension 1
  haveI : IsSeparated (fst X Pline[S[K]]).left :=
    inferInstanceAs (IsSeparated
      (pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K])))
  haveI : IsClosedImmersion sY :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hsFst
  haveI : SmoothOfRelativeDimension 1
      ((⊤ : (pullback X.hom (ProjectiveSpace.toBase (Fin 2) S[K])).Opens).ι ≫
        pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K])) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1)
      ((⊤ : (pullback X.hom (ProjectiveSpace.toBase (Fin 2) S[K])).Opens).ι ≫
        pullback.fst X.hom (ProjectiveSpace.toBase (Fin 2) S[K])))
  have hD : sY.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id sY hsFst ⊤ (Set.subset_univ _)
  -- The generic fibre `Fb` of `Y → X`, its projections, and the pulled-back section.
  set q : pullback (fst X Pline[S[K]]).left ηmap ⟶ (X ⊗ Pline[S[K]]).left :=
    pullback.fst _ _ with hq
  set πF : pullback (fst X Pline[S[K]]).left ηmap ⟶ Spec Fcat :=
    pullback.snd _ _ with hπF
  haveI : Flat q := by
    rw [hq]
    infer_instance
  set σFib : Spec Fcat ⟶ pullback (fst X Pline[S[K]]).left ηmap :=
    pullback.lift (ηmap ≫ sY) (𝟙 _) (by simp [Category.assoc, hsFst]) with hσFib
  have hσFib_fst : σFib ≫ q = ηmap ≫ sY := pullback.lift_fst _ _ _
  have hσFib_snd : σFib ≫ πF = 𝟙 _ := pullback.lift_snd _ _ _
  haveI : IsClosedImmersion σFib :=
    Scheme.Hom.isClosedImmersion_of_comp_eq_id _ hσFib_snd
  have h1' := IsPullback.of_isLimit
    (pullbackIsPullback (fst X Pline[S[K]]).left ηmap)
  have h1 : IsPullback q πF (fst X Pline[S[K]]).left ηmap := h1'
  -- Identify `Fb` with the projective line over the function field, over `Spec Fcat`.
  obtain ⟨e, he_over0⟩ := genericFibreIsoOver X
  have he_over : e.hom ≫ (projectiveLine Fcat ↘ Spec (CommRingCat.of Fcat)) = πF :=
    he_over0
  -- The infinity section transported to the projective line over the function field.
  set σ' : Spec Fcat ⟶ projectiveLine Fcat := σFib ≫ e.hom with hσ'def
  have hσ'sec : σ' ≫ (projectiveLine Fcat ↘ Spec (CommRingCat.of Fcat)) = 𝟙 _ := by
    rw [hσ'def, Category.assoc, he_over, hσFib_snd]
  haveI : IsClosedImmersion σ' := by
    rw [hσ'def]
    infer_instance
  haveI : Scheme.Hom.IsOver
      (Iso.refl (projectiveLine Fcat)).hom
      (Spec (CommRingCat.of Fcat)) := ⟨by simp⟩
  haveI : SmoothOfRelativeDimension 1
      (projectiveLine Fcat ↘
        Spec (CommRingCat.of Fcat)) :=
    CategoryTheory.Iso.smoothOfRelativeDimension_one_of_projectiveLine (Iso.refl _)
  have hD' : σ'.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id σ' hσ'sec ⊤ (Set.subset_univ _)
  -- The pulled-back divisor on `Fb` is the kernel of the pulled-back section.
  have hkerFib : σFib.ker = sY.ker.comap q :=
    CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id h1 hsFst hσFib_snd hσFib_fst
  have hDfib : (sY.ker.comap q).IsEffectiveCartier := hD.comap q
  have hσFibEff : σFib.ker.IsEffectiveCartier := by
    rw [hkerFib]
    exact hDfib
  -- The square exhibiting `Fb` as the pullback of the structure map along `𝟙`.
  have hHiso : IsPullback e.hom πF
      (projectiveLine Fcat ↘
        Spec (CommRingCat.of Fcat)) (𝟙 (Spec Fcat)) := by
    let i : pullback (fst X Pline[S[K]]).left ηmap ≅
        pullback (projectiveLine Fcat ↘
          Spec (CommRingCat.of Fcat)) (𝟙 (Spec Fcat)) :=
      { hom := pullback.lift e.hom πF (by simp [he_over])
        inv := pullback.fst _ _ ≫ e.inv
        hom_inv_id := by
          rw [← Category.assoc, pullback.lift_fst, Iso.hom_inv_id]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, Iso.inv_hom_id,
              Category.comp_id, Category.id_comp]
          · have hstruct : e.inv ≫ πF =
                (projectiveLine Fcat ↘
                  Spec (CommRingCat.of Fcat)) := by
              rw [← he_over]
              simp
            simp only [Category.assoc, pullback.lift_snd, hstruct,
              pullback.condition, Category.comp_id, Category.id_comp] }
    exact IsPullback.of_iso_pullback (by simp [he_over]) i
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hkerE : σFib.ker = σ'.ker.comap e.hom :=
    CategoryTheory.IsPullback.ker_eq_comap_of_comp_eq_id hHiso hσ'sec hσFib_snd
      (by simp [hσ'def])
  have hD'comap : (σ'.ker.comap e.hom).IsEffectiveCartier := by
    rw [← hkerE]
    exact hσFibEff
  -- Class identifications for the dual divisor bundles.
  have hclassFib : LineBundleClass.pullback q
        (LineBundleClass.mk hD.toInvertibleSheaf.dual) =
      LineBundleClass.mk hσFibEff.toInvertibleSheaf.dual := by
    have h1c := hD.pullback_mk_toInvertibleSheaf hDfib
    have e1 : LineBundleClass.pullback q
          (LineBundleClass.mk hD.toInvertibleSheaf.dual) =
        (LineBundleClass.pullback q
          (LineBundleClass.mk hD.toInvertibleSheaf))⁻¹ := by
      rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    have e2 : LineBundleClass.mk hσFibEff.toInvertibleSheaf.dual =
        (LineBundleClass.mk hσFibEff.toInvertibleSheaf)⁻¹ :=
      (LineBundleClass.inv_mk _).symm
    rw [e1, e2, h1c]
    congr 1
    exact LineBundleClass.mk_toInvertibleSheaf_congr hDfib hσFibEff hkerFib.symm
  have hclassE : LineBundleClass.pullback e.hom
        (LineBundleClass.mk hD'.toInvertibleSheaf.dual) =
      LineBundleClass.mk hσFibEff.toInvertibleSheaf.dual := by
    have h1c := hD'.pullback_mk_toInvertibleSheaf hD'comap
    have e1 : LineBundleClass.pullback e.hom
          (LineBundleClass.mk hD'.toInvertibleSheaf.dual) =
        (LineBundleClass.pullback e.hom
          (LineBundleClass.mk hD'.toInvertibleSheaf))⁻¹ := by
      rw [← LineBundleClass.inv_mk, LineBundleClass.pullback_inv]
    have e2 : LineBundleClass.mk hσFibEff.toInvertibleSheaf.dual =
        (LineBundleClass.mk hσFibEff.toInvertibleSheaf)⁻¹ :=
      (LineBundleClass.inv_mk _).symm
    rw [e1, e2, h1c]
    congr 1
    exact LineBundleClass.mk_toInvertibleSheaf_congr hD'comap hσFibEff hkerE.symm
  -- Apply the field-fibre step on the projective line over the function field.
  set N' : InvertibleSheaf (projectiveLine Fcat) :=
    (InvertibleSheaf.pullback e.inv).obj ((InvertibleSheaf.pullback q).obj N) with hN'def
  have hfield : ∃ a : ℤ, LineBundleClass.mk N' =
      (LineBundleClass.mk hD'.toInvertibleSheaf.dual) ^ a :=
    genericFibreFieldStep X σ' hσ'sec hD' N'
  obtain ⟨a, ha⟩ := hfield
  refine ⟨hD, a, ?_⟩
  have hN' : LineBundleClass.pullback e.hom (LineBundleClass.mk N') =
      LineBundleClass.pullback q (LineBundleClass.mk N) := by
    have hmk : LineBundleClass.mk N' = LineBundleClass.pullback e.inv
        (LineBundleClass.pullback q (LineBundleClass.mk N)) := by
      simp [hN'def, LineBundleClass.pullback_mk]
    rw [hmk, LineBundleClass.pullback_comp, Iso.hom_inv_id,
      LineBundleClass.pullback_id]
  rw [← hN', hclassFib, ← hclassE, ha, LineBundleClass.pullback_zpow]

end HodgeAtoms.BlowupCoefficientRings
