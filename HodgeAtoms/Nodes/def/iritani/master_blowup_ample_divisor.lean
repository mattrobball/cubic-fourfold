module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_blowup
public import Hironaka.Scheme.BlowUp.Defs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.decomposition_hodge_equivariance.blowup_hodge_action.blowup_hs_isomorphism.pullback_hodge_morphism.analytic_blowup_map.blowup_projectivity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.homological_class_compatibility.algebraic_line_bundle_first_chern_class.functorial_line_bundle_analytification.projective_to_grothendieck_projective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.center_maps.finite_pushforward_fibers.projective_has_ample_invertible_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring.ample_curve_energy_public.AmpleRealDivisorClass
import Hironaka.AnalyticSpace.KSpace
import Mathlib.Algebra.Category.Grp.Zero
import Oka.AlgebraicGeometry.Modules.Tilde
import Oka.Geometry.RingedSpace.LocallyRingedSpace.Modules
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Pushforward.QuasiSeparated
import TauCeti.GroupTheory.Finiteness

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup_forward.direct_sum_condition.common_ring_domain.energy_completion_ring.energy_series_comm_ring

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "C[" X "," I "]" => masterBlowupCentre X I

private theorem projective_pullback_base_complex {X₁ X₂ : Scheme.{0}}
    (f : X₁ ⟶ S) (g : X₂ ⟶ S) (hf : IsProjective f) (hg : IsProjective g) :
    IsProjective (pullback.fst f g ≫ f) := by
  let Sscheme : Scheme := S
  obtain ⟨P₁⟩ := hf.nonempty_presentation
  obtain ⟨P₂⟩ := hg.nonempty_presentation
  let _ := P₁.isClosedImmersion
  let _ := P₂.isClosedImmersion
  let a := P₁.ambientDimension
  let b := P₂.ambientDimension
  let d := a * b + a + b
  have hd : (a + 1) * (b + 1) = d + 1 := by dsimp [d]; ring
  let ι₁ := Fin (a + 1)
  let ι₂ := Fin (b + 1)
  let iota := Fin (d + 1)
  let D₁ := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme ι₁).dual
  let D₂ := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme ι₂).dual
  let D := (FiniteLocallyFreeSheaf.toQuasicoherent Sscheme).obj
    (FiniteLocallyFreeSheaf.free Sscheme iota).dual
  let F₁ : Sscheme.Modules := D₁.obj
  let F₂ : Sscheme.Modules := D₂.obj
  let F : Sscheme.Modules := D.obj
  have : F₁.IsQuasicoherent := D₁.property
  have : F₂.IsQuasicoherent := D₂.property
  have : F.IsQuasicoherent := D.property
  have : SheafOfModules.IsFiniteType.{0} F₁ :=
    FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (FiniteLocallyFreeSheaf.free Sscheme ι₁).dual
  have : SheafOfModules.IsFiniteType.{0} F₂ :=
    FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
      (FiniteLocallyFreeSheaf.free Sscheme ι₂).dual
  let c₁ := canonicalProjectiveSpaceBundleComparison ι₁ Sscheme
  let c₂ := canonicalProjectiveSpaceBundleComparison ι₂ Sscheme
  let c := canonicalProjectiveSpaceBundleComparison iota Sscheme
  let i₁ : X₁ ⟶ F₁.projectiveBundle := P₁.immersion ≫ c₁.hom.left
  let i₂ : X₂ ⟶ F₂.projectiveBundle := P₂.immersion ≫ c₂.hom.left
  have hc₁ : c₁.hom.left ≫ F₁.projectiveBundleπ = ProjectiveSpace.toBase ι₁ Sscheme :=
    Over.w c₁.hom
  have hc₂ : c₂.hom.left ≫ F₂.projectiveBundleπ = ProjectiveSpace.toBase ι₂ Sscheme :=
    Over.w c₂.hom
  have hc : c.inv.left ≫ ProjectiveSpace.toBase iota Sscheme = F.projectiveBundleπ := Over.w c.inv
  have hi₁ : i₁ ≫ F₁.projectiveBundleπ = f := by
    dsimp [i₁]
    rw [Category.assoc, hc₁, P₁.immersion_toBase]
  have hi₂ : i₂ ≫ F₂.projectiveBundleπ = g := by
    dsimp [i₂]
    rw [Category.assoc, hc₂, P₂.immersion_toBase]
  have : IsIso c₁.hom.left := ⟨c₁.inv.left,
    congrArg CommaMorphism.left c₁.hom_inv_id,
    congrArg CommaMorphism.left c₁.inv_hom_id⟩
  have : IsIso c₂.hom.left := ⟨c₂.inv.left,
    congrArg CommaMorphism.left c₂.hom_inv_id,
    congrArg CommaMorphism.left c₂.inv_hom_id⟩
  have : IsIso c.inv.left := ⟨c.hom.left,
    congrArg CommaMorphism.left c.inv_hom_id,
    congrArg CommaMorphism.left c.hom_inv_id⟩
  have : IsClosedImmersion i₁ := inferInstance
  have : IsClosedImmersion i₂ := inferInstance
  let m₁ : pullback f g ⟶ pullback f F₂.projectiveBundleπ :=
    pullback.lift (pullback.fst f g) (pullback.snd f g ≫ i₂)
      (by rw [Category.assoc, hi₂, pullback.condition])
  have hm₁_pb : IsPullback m₁ (pullback.snd f g)
      (pullback.snd f F₂.projectiveBundleπ) i₂ := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback f F₂.projectiveBundleπ)
    simpa [m₁, hi₂] using IsPullback.of_hasPullback f g
  have : IsClosedImmersion m₁ :=
    MorphismProperty.of_isPullback hm₁_pb.flip inferInstance
  let m₂ : pullback f F₂.projectiveBundleπ ⟶
      pullback F₁.projectiveBundleπ F₂.projectiveBundleπ :=
    pullback.lift (pullback.fst f F₂.projectiveBundleπ ≫ i₁)
      (pullback.snd f F₂.projectiveBundleπ)
      (by rw [Category.assoc, hi₁, pullback.condition])
  have hm₂_pb : IsPullback m₂ (pullback.fst f F₂.projectiveBundleπ)
      (pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) i₁ := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback F₁.projectiveBundleπ F₂.projectiveBundleπ).flip
    simpa [m₂, hi₁] using (IsPullback.of_hasPullback f F₂.projectiveBundleπ).flip
  have : IsClosedImmersion m₂ :=
    MorphismProperty.of_isPullback hm₂_pb.flip inferInstance
  let seg := relativeSegreEmbedding Sscheme F₁ F₂
  have : IsClosedImmersion seg.val := seg.property.1
  let d₁ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) ι₁
  let d₂ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) ι₂
  let d₀ := TauCeti.SheafOfModules.dualFreeIso (R := Sscheme.sheaf) iota
  let eFin : ι₁ × ι₂ ≃ iota := finProdFinEquiv.trans (finCongr hd)
  let F₁₂ : Sscheme.Modules := F₁ ⊗ F₂
  let φ : F₁₂ ≅ (Scheme.Modules.pullback (𝟙 Sscheme)).obj F :=
    (MonoidalCategory.tensorIso d₁ d₂) ≪≫
      TauCeti.SheafOfModules.freeTensorFreeIso (R := Sscheme.sheaf) ι₁ ι₂ ≪≫
      SheafOfModules.freeCongr eFin ≪≫
      d₀.symm ≪≫ ((Scheme.Modules.pullbackId Sscheme).app F).symm
  let data := existsUnique_projectiveBundleBaseChange_chartCanonical
    (𝟙 Sscheme) F F₁₂ φ
  let eBC := Classical.choose (Classical.choose_spec data)
  have heBC : eBC.hom ≫ pullback.snd F.projectiveBundleπ (𝟙 Sscheme) =
      F₁₂.projectiveBundleπ :=
    (Classical.choose_spec (Classical.choose_spec data)).1.1
  let projIso : F₁₂.projectiveBundle ⟶ F.projectiveBundle :=
    eBC.hom ≫ pullback.fst F.projectiveBundleπ (𝟙 Sscheme)
  have : IsIso (pullback.fst F.projectiveBundleπ (𝟙 Sscheme)) := inferInstance
  have : IsIso projIso := inferInstance
  have hprojIso : projIso ≫ F.projectiveBundleπ = F₁₂.projectiveBundleπ := by
    dsimp [projIso]
    rw [Category.assoc, pullback.condition, Category.comp_id, heBC]
  let emb : pullback f g ⟶ ProjectiveSpace iota Sscheme :=
    m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ c.inv.left
  have hemb : emb ≫ ProjectiveSpace.toBase iota Sscheme = pullback.fst f g ≫ f := by
    calc emb ≫ ProjectiveSpace.toBase iota Sscheme
        = m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫
            (c.inv.left ≫ ProjectiveSpace.toBase iota Sscheme) := by
              simp only [emb, Category.assoc]
      _ = m₁ ≫ m₂ ≫ seg.val ≫ (projIso ≫ F.projectiveBundleπ) := by rw [hc]
      _ = m₁ ≫ m₂ ≫ (seg.val ≫ F₁₂.projectiveBundleπ) := by rw [hprojIso]
      _ = m₁ ≫ (m₂ ≫ pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) ≫
            F₁.projectiveBundleπ := by
              rw [seg.property.2, Category.assoc]
      _ = m₁ ≫ (pullback.fst f F₂.projectiveBundleπ ≫ i₁) ≫
            F₁.projectiveBundleπ := by rw [pullback.lift_fst]
      _ = (m₁ ≫ pullback.fst f F₂.projectiveBundleπ) ≫ f := by
            rw [Category.assoc, hi₁, Category.assoc]
      _ = pullback.fst f g ≫ f := by rw [pullback.lift_fst]
  exact ⟨⟨{ ambientDimension := d, immersion := emb, immersion_toBase := hemb }⟩⟩

/-- The master blowup `W = Bl_{Z × {0}}(X × ℙ¹)` of a smooth integral projective complex variety
admits an ample real divisor class. -/
@[blueprint "master_blowup_ample_divisor"]
theorem masterBlowup_exists_ample
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)] :
    IsProjective (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) ∧
      Nonempty (AmpleRealDivisorClass C[X,I].blowUp) := by
  have hPlineproj : IsProjective (Pline).hom := by
    refine ⟨⟨{ ambientDimension := 1, immersion := 𝟙 (Pline).left, immersion_toBase := by simp }⟩⟩
  have hYproj : IsProjective (X ⊗ Pline).hom := by
    change IsProjective (pullback.fst X.hom (Pline).hom ≫ X.hom)
    exact projective_pullback_base_complex X.hom (Pline).hom inferInstance hPlineproj
  have hWproj : IsProjective (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom) := by
    have : IsProjective (X ⊗ Pline).hom := hYproj
    exact (HodgeAtoms.blowup_projectivity (X := X ⊗ Pline) (C[X,I])).2
  refine ⟨hWproj, ?_⟩
  let : C[X,I].blowUp.Over S := ⟨C[X,I].blowUpπ ≫ (X ⊗ Pline).hom⟩
  have : IsGrothendieckProjective (C[X,I].blowUp ↘ S) :=
    HodgeAtoms.projectiveToGrothendieckProjective (C[X,I].blowUpπ ≫ (X ⊗ Pline).hom)
  obtain ⟨H, hH⟩ := HodgeAtoms.projectiveHasAmpleInvertibleSheaf ℂ C[X,I].blowUp
  exact ⟨⟨1, Nat.one_pos, fun _ => H, fun _ => hH, fun _ => 1, fun _ => one_pos⟩⟩

end HodgeAtoms
