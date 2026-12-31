module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.base_resolution_invariants.projective_closed_immersion_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.numerical_quotient_and_effective_monoid.projective_line_example.projective_line_bundle_comparison.canonical_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.general_nonrational.weak_factorization.projective_composition.composition_projective.projective_bundle_comp_projective.concept_relative_segre_embedding
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Logic.Equiv.Fin.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Free
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Presentation
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Maps

@[expose] public section

attribute [local instance] MvPolynomial.gradedAlgebra

open CategoryTheory Limits AlgebraicGeometry
open MonoidalCategory TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "dominant_graph_resolution.projective_fiber_product_over_separated"]
theorem projectiveFiberProductOverSeparated
    {X S P T : Scheme} (s : S ⟶ T) [IsSeparated s]
    (f : X ⟶ S) (q : P ⟶ S)
    [IsProjective (f ≫ s)] [IsProjective (q ≫ s)] :
    IsProjective (pullback.fst f q ≫ f ≫ s) := by
  -- `X ×_S P → X ×_T P` is a closed immersion because `s` is separated.
  have hfac :
      pullback.mapDesc f q s ≫ (pullback.fst (f ≫ s) (q ≫ s) ≫ f ≫ s) =
        pullback.fst f q ≫ f ≫ s := by
    rw [← Category.assoc]
    congr 1
    simp [pullback.mapDesc]
  -- The fiber product over `T` of the two projective morphisms is projective over `T`.
  have hprod : IsProjective (pullback.fst (f ≫ s) (q ≫ s) ≫ f ≫ s) := by
    let fT : X ⟶ T := f ≫ s
    let qT : P ⟶ T := q ≫ s
    obtain ⟨PX⟩ := (inferInstance : IsProjective fT).nonempty_presentation
    obtain ⟨PP⟩ := (inferInstance : IsProjective qT).nonempty_presentation
    let _ : IsClosedImmersion PX.immersion := PX.isClosedImmersion
    let _ : IsClosedImmersion PP.immersion := PP.isClosedImmersion
    let a := PX.ambientDimension
    let b := PP.ambientDimension
    let d := a * b + a + b
    have hd : (a + 1) * (b + 1) = d + 1 := by dsimp [d]; ring
    let ι₁ := ULift (Fin (a + 1))
    let ι₂ := ULift (Fin (b + 1))
    let ι := ULift (Fin (d + 1))
    have projectiveSpace_ulift_iso (k : ℕ) :
        ∃ e : ProjectiveSpace (Fin k) T ≅ ProjectiveSpace.{0} (ULift (Fin k)) T,
          e.hom ≫ ProjectiveSpace.toBase.{0} (ULift (Fin k)) T =
            ProjectiveSpace.toBase (Fin k) T := by
      let R := ULift ℤ
      let A := MvPolynomial.homogeneousSubmodule (Fin k) R
      let κ := ULift (Fin k)
      let B := MvPolynomial.homogeneousSubmodule κ R
      change ∃ e : pullback (terminal.from T) (terminal.from (Proj A)) ≅
          pullback (terminal.from T) (terminal.from (Proj B)),
        e.hom ≫ pullback.fst (terminal.from T) (terminal.from (Proj B)) =
          pullback.fst (terminal.from T) (terminal.from (Proj A))
      let eσ : Fin k ≃ κ := Equiv.ulift.symm
      let φ : A →+*ᵍ B := {
        toRingHom := (MvPolynomial.rename eσ).toRingHom
        map_mem := fun {i x} hx =>
          (MvPolynomial.mem_homogeneousSubmodule i (MvPolynomial.rename eσ x)).mpr
            (((MvPolynomial.mem_homogeneousSubmodule i x).mp hx).rename_isHomogeneous) }
      let ψ : B →+*ᵍ A := {
        toRingHom := (MvPolynomial.rename eσ.symm).toRingHom
        map_mem := fun {i x} hx =>
          (MvPolynomial.mem_homogeneousSubmodule i (MvPolynomial.rename eσ.symm x)).mpr
            (((MvPolynomial.mem_homogeneousSubmodule i x).mp hx).rename_isHomogeneous) }
      have hφ : Function.Surjective φ := (MvPolynomial.renameEquiv R eσ).surjective
      have hψ : Function.Surjective ψ := (MvPolynomial.renameEquiv R eσ.symm).surjective
      have hφirr := HomogeneousIdeal.irrelevant_le_map_of_surjective φ hφ
      have hψirr := HomogeneousIdeal.irrelevant_le_map_of_surjective ψ hψ
      have hψφ : ψ.comp φ = GradedRingHom.id A := by
        apply GradedRingHom.ext
        intro p
        change MvPolynomial.rename eσ.symm (MvPolynomial.rename eσ p) = p
        rw [MvPolynomial.rename_rename, Equiv.symm_comp_self, MvPolynomial.rename_id]
        rfl
      have hφψ : φ.comp ψ = GradedRingHom.id B := by
        apply GradedRingHom.ext
        intro p
        change MvPolynomial.rename eσ (MvPolynomial.rename eσ.symm p) = p
        rw [MvPolynomial.rename_rename, Equiv.self_comp_symm, MvPolynomial.rename_id]
        rfl
      have hleft : Proj.map ψ hψirr ≫ Proj.map φ hφirr = 𝟙 (Proj A) := by
        rw [← Proj.map_comp φ ψ hφirr hψirr]
        have hcongr : ∀ {f g : A →+*ᵍ A} {hf hg}, f = g → Proj.map f hf = Proj.map g hg := by
          rintro f _ hf hg rfl; rfl
        exact (hcongr hψφ).trans Proj.map_id
      have hright : Proj.map φ hφirr ≫ Proj.map ψ hψirr = 𝟙 (Proj B) := by
        rw [← Proj.map_comp ψ φ hψirr hφirr]
        have hcongr : ∀ {f g : B →+*ᵍ B} {hf hg}, f = g → Proj.map f hf = Proj.map g hg := by
          rintro f _ hf hg rfl; rfl
        exact (hcongr hφψ).trans Proj.map_id
      let eProj : Proj A ≅ Proj B :=
        { hom := Proj.map ψ hψirr, inv := Proj.map φ hφirr, hom_inv_id := hleft, inv_hom_id := hright }
      let eHom :=
        pullback.map (terminal.from T) (terminal.from (Proj A))
          (terminal.from T) (terminal.from (Proj B)) (𝟙 T) eProj.hom (𝟙 _)
          (by simp) (by apply terminal.hom_ext)
      let eInv :=
        pullback.map (terminal.from T) (terminal.from (Proj B))
          (terminal.from T) (terminal.from (Proj A)) (𝟙 T) eProj.inv (𝟙 _)
          (by simp) (by apply terminal.hom_ext)
      have h1 : eHom ≫ eInv = 𝟙 _ := by
        apply pullback.hom_ext <;> simp [eHom, eInv]
      have h2 : eInv ≫ eHom = 𝟙 _ := by
        apply pullback.hom_ext <;> simp [eHom, eInv]
      have hfst : eHom ≫ pullback.fst (terminal.from T) (terminal.from (Proj B)) =
          pullback.fst (terminal.from T) (terminal.from (Proj A)) := by
        simp [eHom]
      exact ⟨{ hom := eHom, inv := eInv, hom_inv_id := h1, inv_hom_id := h2 }, hfst⟩
    obtain ⟨r₁, hr₁⟩ := projectiveSpace_ulift_iso (a + 1)
    obtain ⟨r₂, hr₂⟩ := projectiveSpace_ulift_iso (b + 1)
    obtain ⟨rOut, hrOut⟩ := projectiveSpace_ulift_iso (d + 1)
    let D₁ := (FiniteLocallyFreeSheaf.toQuasicoherent T).obj
      (FiniteLocallyFreeSheaf.free T ι₁).dual
    let D₂ := (FiniteLocallyFreeSheaf.toQuasicoherent T).obj
      (FiniteLocallyFreeSheaf.free T ι₂).dual
    let D := (FiniteLocallyFreeSheaf.toQuasicoherent T).obj
      (FiniteLocallyFreeSheaf.free T ι).dual
    let F₁ : T.Modules := D₁.obj
    let F₂ : T.Modules := D₂.obj
    let F : T.Modules := D.obj
    have : F₁.IsQuasicoherent := D₁.property
    have : F₂.IsQuasicoherent := D₂.property
    have : F.IsQuasicoherent := D.property
    have : F₁.IsFiniteType :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        (FiniteLocallyFreeSheaf.free T ι₁).dual
    have : F₂.IsFiniteType :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        (FiniteLocallyFreeSheaf.free T ι₂).dual
    have : F.IsFiniteType :=
      FiniteLocallyFreeSheaf.instIsFiniteTypeOpensCarrierCarrierCommRingCatObjModulesIsFiniteLocallyFree
        (FiniteLocallyFreeSheaf.free T ι).dual
    let c₁ := canonicalProjectiveSpaceBundleComparison ι₁ T
    let c₂ := canonicalProjectiveSpaceBundleComparison ι₂ T
    let c := canonicalProjectiveSpaceBundleComparison ι T
    let i₁ : X ⟶ F₁.projectiveBundle := PX.immersion ≫ r₁.hom ≫ c₁.hom.left
    let i₂ : P ⟶ F₂.projectiveBundle := PP.immersion ≫ r₂.hom ≫ c₂.hom.left
    have hc₁ : c₁.hom.left ≫ F₁.projectiveBundleπ = ProjectiveSpace.toBase.{0} ι₁ T := Over.w c₁.hom
    have hc₂ : c₂.hom.left ≫ F₂.projectiveBundleπ = ProjectiveSpace.toBase.{0} ι₂ T := Over.w c₂.hom
    have hc : c.inv.left ≫ ProjectiveSpace.toBase.{0} ι T = F.projectiveBundleπ := Over.w c.inv
    have hi₁ : i₁ ≫ F₁.projectiveBundleπ = fT := by
      set_option backward.isDefEq.respectTransparency false in
      show (PX.immersion ≫ r₁.hom ≫ c₁.hom.left) ≫ F₁.projectiveBundleπ = fT
      simp only [Category.assoc, hc₁, ι₁, hr₁]
      exact PX.immersion_toBase
    have hi₂ : i₂ ≫ F₂.projectiveBundleπ = qT := by
      set_option backward.isDefEq.respectTransparency false in
      show (PP.immersion ≫ r₂.hom ≫ c₂.hom.left) ≫ F₂.projectiveBundleπ = qT
      simp only [Category.assoc, hc₂, ι₂, hr₂]
      exact PP.immersion_toBase
    let _ : IsIso c₁.hom.left := ⟨c₁.inv.left, congrArg CommaMorphism.left c₁.hom_inv_id,
      congrArg CommaMorphism.left c₁.inv_hom_id⟩
    let _ : IsIso c₂.hom.left := ⟨c₂.inv.left, congrArg CommaMorphism.left c₂.hom_inv_id,
      congrArg CommaMorphism.left c₂.inv_hom_id⟩
    let _ : IsIso c.inv.left := ⟨c.hom.left, congrArg CommaMorphism.left c.inv_hom_id,
      congrArg CommaMorphism.left c.hom_inv_id⟩
    have : IsClosedImmersion i₁ := by
      set_option backward.isDefEq.respectTransparency false in
      show IsClosedImmersion (PX.immersion ≫ r₁.hom ≫ c₁.hom.left)
      infer_instance
    have : IsClosedImmersion i₂ := by
      set_option backward.isDefEq.respectTransparency false in
      show IsClosedImmersion (PP.immersion ≫ r₂.hom ≫ c₂.hom.left)
      infer_instance
    let m₁ : pullback fT qT ⟶ pullback fT F₂.projectiveBundleπ :=
      pullback.lift (pullback.fst fT qT) (pullback.snd fT qT ≫ i₂)
        (by rw [Category.assoc, hi₂, pullback.condition])
    have hm₁_pb : IsPullback m₁ (pullback.snd fT qT)
        (pullback.snd fT F₂.projectiveBundleπ) i₂ := by
      refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _)
        (IsPullback.of_hasPullback fT F₂.projectiveBundleπ)
      simpa [m₁, hi₂] using IsPullback.of_hasPullback fT qT
    have : IsClosedImmersion m₁ := MorphismProperty.of_isPullback hm₁_pb.flip inferInstance
    let m₂ : pullback fT F₂.projectiveBundleπ ⟶
        pullback F₁.projectiveBundleπ F₂.projectiveBundleπ :=
      pullback.lift (pullback.fst fT F₂.projectiveBundleπ ≫ i₁)
        (pullback.snd fT F₂.projectiveBundleπ)
        (by rw [Category.assoc, hi₁, pullback.condition])
    have hm₂_pb : IsPullback m₂ (pullback.fst fT F₂.projectiveBundleπ)
        (pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) i₁ := by
      refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
        (IsPullback.of_hasPullback F₁.projectiveBundleπ F₂.projectiveBundleπ).flip
      simpa [m₂, hi₁] using (IsPullback.of_hasPullback fT F₂.projectiveBundleπ).flip
    have : IsClosedImmersion m₂ := MorphismProperty.of_isPullback hm₂_pb.flip inferInstance
    let seg := relativeSegreEmbedding T F₁ F₂
    have : IsClosedImmersion seg.val := seg.property.1
    let d₁ := TauCeti.SheafOfModules.dualFreeIso (R := T.sheaf) ι₁
    let d₂ := TauCeti.SheafOfModules.dualFreeIso (R := T.sheaf) ι₂
    let d₀ := TauCeti.SheafOfModules.dualFreeIso (R := T.sheaf) ι
    let eFin : ι₁ × ι₂ ≃ ι :=
      ((Equiv.ulift.prodCongr Equiv.ulift).trans
        (finProdFinEquiv.trans (finCongr hd))).trans Equiv.ulift.symm
    let F₁₂ : T.Modules := F₁ ⊗ F₂
    let φ : F₁₂ ≅ (Scheme.Modules.pullback (𝟙 T)).obj F :=
      (tensorIso d₁ d₂) ≪≫
        TauCeti.SheafOfModules.freeTensorFreeIso (R := T.sheaf) ι₁ ι₂ ≪≫
        SheafOfModules.freeCongr eFin ≪≫
        d₀.symm ≪≫
        ((Scheme.Modules.pullbackId T).app F).symm
    let data := existsUnique_projectiveBundleBaseChange_chartCanonical (𝟙 T) F F₁₂ φ
    let eBC := Classical.choose (Classical.choose_spec data)
    have heBC : eBC.hom ≫ pullback.snd F.projectiveBundleπ (𝟙 T) = F₁₂.projectiveBundleπ :=
      (Classical.choose_spec (Classical.choose_spec data)).1.1
    let projIso : F₁₂.projectiveBundle ⟶ F.projectiveBundle :=
      eBC.hom ≫ pullback.fst F.projectiveBundleπ (𝟙 T)
    have : IsIso (pullback.fst F.projectiveBundleπ (𝟙 T)) := inferInstance
    have : IsIso projIso := inferInstance
    have hprojIso : projIso ≫ F.projectiveBundleπ = F₁₂.projectiveBundleπ := by
      dsimp [projIso]
      rw [Category.assoc, pullback.condition, Category.comp_id, heBC]
    let emb : pullback fT qT ⟶ ProjectiveSpace.{0} ι T :=
      m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ c.inv.left
    have : IsClosedImmersion emb := by
      set_option backward.isDefEq.respectTransparency false in
      show IsClosedImmersion (m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ c.inv.left)
      infer_instance
    have hrOut_inv : rOut.inv ≫ ProjectiveSpace.toBase (Fin (d + 1)) T =
        ProjectiveSpace.toBase.{0} ι T := by
      rw [← hrOut, Iso.inv_hom_id_assoc]
    let final : pullback fT qT ⟶ ProjectiveSpace (Fin (d + 1)) T := emb ≫ rOut.inv
    have : IsClosedImmersion final := inferInstance
    have hfinal : final ≫ ProjectiveSpace.toBase (Fin (d + 1)) T =
        pullback.fst fT qT ≫ fT := by
      dsimp [final]
      rw [Category.assoc, hrOut_inv]
      calc emb ≫ ProjectiveSpace.toBase.{0} ι T
          = m₁ ≫ m₂ ≫ seg.val ≫ projIso ≫ (c.inv.left ≫ ProjectiveSpace.toBase.{0} ι T) := by
            set_option backward.isDefEq.respectTransparency false in
            simp only [emb, Category.assoc]
        _ = m₁ ≫ m₂ ≫ seg.val ≫ (projIso ≫ F.projectiveBundleπ) := by rw [hc]
        _ = m₁ ≫ m₂ ≫ (seg.val ≫ F₁₂.projectiveBundleπ) := by rw [hprojIso]
        _ = m₁ ≫ (m₂ ≫ pullback.fst F₁.projectiveBundleπ F₂.projectiveBundleπ) ≫
              F₁.projectiveBundleπ := by
            rw [seg.property.2, Category.assoc]
        _ = m₁ ≫ (pullback.fst fT F₂.projectiveBundleπ ≫ i₁) ≫ F₁.projectiveBundleπ := by
            rw [pullback.lift_fst]
        _ = (m₁ ≫ pullback.fst fT F₂.projectiveBundleπ) ≫ fT := by
            rw [Category.assoc, hi₁, Category.assoc]
        _ = pullback.fst fT qT ≫ fT := by rw [pullback.lift_fst]
    exact ⟨⟨{ ambientDimension := d, immersion := final, immersion_toBase := hfinal }⟩⟩
  rw [← hfac]
  exact projective_closedImmersion_comp (pullback.mapDesc f q s)
    (pullback.fst (f ≫ s) (q ≫ s) ≫ f ≫ s) inferInstance hprod

end HodgeAtoms
