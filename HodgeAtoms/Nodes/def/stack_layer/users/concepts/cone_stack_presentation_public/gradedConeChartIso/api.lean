module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.VectorBundle.TotalSpace.Group
public import TauCeti.AlgebraicGeometry.RelativeSpec.Graded
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.q
import all HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso

/-! # Cone-stack presentations over a scheme chart

A presentation over a scheme chart by the action of a vector group on a relative cone,
with the action groupoid identified with the Čech groupoid of a smooth surjective atlas.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory DirectSum TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u





variable {X E : SchPseudofunctor.{u}} {p : E ⟶ X} {U : Scheme.{u}}
  {u : (schemeStack U).toSchPseudofunctor ⟶ X}



-- `toQuasicoherentAlgebra` is not exposed, so the chart comparison is type-correct only
-- once semireducible projections of that direct-sum algebra are unfolded.
set_option backward.isDefEq.respectTransparency false in
theorem ConeStackPresentation.gradedConeChartIso_over
    (B : HodgeAtoms.Cones.GradedConeAlgebra U) (W : U.affineOpens) :
    (gradedConeChartIso B W).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(U, W.1) (⨁ n, Γ(B.B.obj.X n, W.1)))) ≫
        W.2.isoSpec.inv =
      pullback.snd (gradedConeProj B) W.1.ι := by
  let e :=
    (GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2).toRingEquiv.toCommRingCatIso
  let alg := CommRingCat.ofHom (algebraMap Γ(U, W.1) (⨁ n, Γ(B.B.obj.X n, W.1)))
  have hring : alg ≫ e.hom =
      (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj.toSectionsPresheaf.app
        (op W.1) := by
    rw [CategoryTheory.CommMon.toSectionsPresheaf_app]
    dsimp [alg, e]
    ext r
    simp [RingEquiv.toCommRingCatIso_hom, AlgEquiv.commutes]
  have hspec : Spec.map e.hom ≫ Spec.map alg =
      Spec.map ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj.toSectionsPresheaf.app
        (op W.1)) :=
    (Spec.map_comp alg e.hom).symm.trans (congrArg Spec.map hring)
  have hpb := CategoryTheory.CommMon.isPullback_relativeSpecCover
    (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj W
  have hchart : (gradedConeChartIso B W).hom =
      (pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫
        hpb.isoPullback.inv ≫ Spec.map e.hom := by
    simp [gradedConeChartIso, Iso.trans_hom, Iso.symm_hom,
      Functor.mapIso_hom, Iso.op_hom, Scheme.Spec_map, e, RingEquiv.toCommRingCatIso_hom]
  calc
    (gradedConeChartIso B W).hom ≫ Spec.map alg ≫ W.2.isoSpec.inv =
        ((pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫
          hpb.isoPullback.inv ≫ Spec.map e.hom) ≫
          Spec.map alg ≫ W.2.isoSpec.inv :=
      congrArg (fun f => f ≫ Spec.map alg ≫ W.2.isoSpec.inv) hchart
    _ = (pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫
          hpb.isoPullback.inv ≫ (Spec.map e.hom ≫ Spec.map alg) ≫ W.2.isoSpec.inv := by
        simp only [Category.assoc]
    _ = (pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫
          hpb.isoPullback.inv ≫
            Spec.map ((GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj.toSectionsPresheaf.app
              (op W.1)) ≫ W.2.isoSpec.inv := by
        simp only [hspec]
    _ = (pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫
          pullback.fst W.1.ι (gradedConeProj B) := by
        exact congrArg (fun f => (pullbackSymmetry W.1.ι (gradedConeProj B)).inv ≫ f)
          hpb.isoPullback_inv_fst
    _ = pullback.snd (gradedConeProj B) W.1.ι :=
      pullbackSymmetry_inv_comp_fst W.1.ι (gradedConeProj B)

-- The affine gluing diagram has morphisms only for principal open inclusions.
-- Such inclusions inside both charts cover the smaller chart.
private theorem relativeSpecCover_restrict {U : Scheme.{u}} (A : CommMon U.Modules)
    [A.X.IsQuasicoherent] (W V : U.affineOpens) (h : V.1 ≤ W.1) :
    Spec.map (A.sectionsPresheaf.map (homOfLE h).op) ≫ A.relativeSpecCover.f W =
      A.relativeSpecCover.f V := by
  let chart (T : U.AffineZariskiSite) :
      Spec (A.sectionsPresheaf.obj (op T.1)) ⟶ A.relativeSpec :=
    A.relativeSpecCover.f T
  have transition {K L : U.AffineZariskiSite} (i : K ≤ L) :
      Spec.map (A.sectionsPresheaf.map
        ((Scheme.AffineZariskiSite.toOpensFunctor U).map (homOfLE i)).op) ≫
        chart L = chart K := by
    have hw := colimit.w A.relativeSpecGluingData.functor (homOfLE i)
    rw [A.relativeSpecGluingData_functor_map] at hw
    exact hw
  apply Scheme.hom_ext_of_forall
  intro x
  let y := A.relativeSpecToBase (chart V x)
  have hy : y ∈ V.1 := by
    change chart V x ∈ A.relativeSpecToBase ⁻¹ᵁ V.1
    rw [A.relativeSpecToBase_preimage V]
    exact ⟨x, rfl⟩
  obtain ⟨f, hf, hyf⟩ := W.2.exists_basicOpen_le ⟨y, hy⟩ (h hy)
  let K : U.AffineZariskiSite := Scheme.AffineZariskiSite.basicOpen W f
  have hKW : K ≤ W := Scheme.AffineZariskiSite.basicOpen_le W f
  have hKV : K ≤ V := by
    refine ⟨U.presheaf.map (homOfLE h).op f, ?_⟩
    exact (U.basicOpen_res f (homOfLE h).op).trans (inf_eq_right.mpr hf)
  let r := Spec.map (A.sectionsPresheaf.map (homOfLE hf).op)
  have hr : r ≫ chart V = chart K := transition hKV
  have hW : Spec.map (A.sectionsPresheaf.map (homOfLE (U.basicOpen_le f)).op) ≫
      chart W = chart K := transition hKW
  have hV : IsOpenImmersion (chart V) := A.isOpenImmersion_relativeSpecCover_f V
  have : IsOpenImmersion r := by
    have hcomp : IsOpenImmersion (r ≫ chart V) :=
      hr.symm ▸ A.isOpenImmersion_relativeSpecCover_f K
    exact @IsOpenImmersion.of_comp _ _ _ r (chart V) hV hcomp
  refine ⟨r.opensRange, ?_, ?_⟩
  · have hyK : chart V x ∈ (A.relativeSpecCover.f K).opensRange := by
      rw [← A.relativeSpecToBase_preimage K]
      exact hyf
    obtain ⟨z, hz⟩ := Scheme.Hom.mem_opensRange.mp hyK
    refine Scheme.Hom.mem_opensRange.mpr ⟨z, (@Scheme.Hom.isOpenEmbedding _ _ (chart V) hV).injective ?_⟩
    exact (congrArg (fun g : _ ⟶ A.relativeSpec => g z) hr).trans hz
  · have htrans : r ≫ Spec.map (A.sectionsPresheaf.map (homOfLE h).op) ≫ chart W =
        chart K := by
      let i : V.1 ⟶ W.1 := homOfLE h
      let j : U.basicOpen f ⟶ V.1 := homOfLE hf
      have hmap : A.sectionsPresheaf.map i.op ≫ A.sectionsPresheaf.map j.op =
          A.sectionsPresheaf.map (homOfLE (U.basicOpen_le f)).op :=
        (A.sectionsPresheaf.map_comp i.op j.op).symm
      exact (Spec.map_comp_assoc (A.sectionsPresheaf.map i.op)
        (A.sectionsPresheaf.map j.op) (chart W)).symm.trans
          ((congrArg (· ≫ chart W) (congrArg Spec.map hmap)).trans hW)
    have heq : r ≫ (Spec.map (A.sectionsPresheaf.map (homOfLE h).op) ≫ chart W) =
        r ≫ chart V := htrans.trans hr.symm
    change r.opensRange.ι ≫ Spec.map (A.sectionsPresheaf.map (homOfLE h).op) ≫ chart W =
      r.opensRange.ι ≫ chart V
    simpa only [r.isoOpensRange_inv_comp, Category.assoc,
      Scheme.Hom.isoOpensRange_inv_comp_assoc] using congrArg (r.isoOpensRange.inv ≫ ·) heq

set_option backward.isDefEq.respectTransparency false in
/-- Inverse charts agree after restriction along an inclusion of affine opens. -/
theorem ConeStackPresentation.gradedConeChartIso_restrict
    (B : HodgeAtoms.Cones.GradedConeAlgebra U)
    (W V : U.affineOpens) (h : V.1 ≤ W.1) :
    Spec.map (CommRingCat.ofHom
      (B.B.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom) ≫
      (gradedConeChartIso B W).inv ≫ pullback.fst (gradedConeProj B) W.1.ι =
    (gradedConeChartIso B V).inv ≫ pullback.fst (gradedConeProj B) V.1.ι := by
  let A := (GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj B.B).obj
  let e (T : U.affineOpens) :=
    (GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B T.1 T.2).toRingEquiv.toCommRingCatIso
  let r := CommRingCat.ofHom
    (B.B.obj.restrictGradedSectionsGradedHom (homOfLE h)).toRingHom
  let s := A.sectionsPresheaf.map (homOfLE h).op
  have hring : (e W).inv ≫ r = s ≫ (e V).inv := by
    let eW := GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B W.1 W.2
    let eV := GradedQuasicoherentAlgebra.gradedSectionsEquiv B.B V.1 V.2
    apply ConcreteCategory.hom_ext
    intro x
    change r (eW.symm x) = eV.symm (A.restrictSections (homOfLE h) x)
    apply eV.injective
    calc
      eV (r (eW.symm x)) = A.restrictSections (homOfLE h) (eW (eW.symm x)) := by
        simpa only [eV, eW, r, A, GradedQuasicoherentAlgebra.gradedSectionsEquiv_apply,
          CommRingCat.hom_ofHom, CommMon.restrictGradedSectionsGradedHom_toRingHom] using
          (GradedQuasicoherentAlgebra.restrictSections_gradedSectionsHom B.B W.1
            (homOfLE h) (eW.symm x)).symm
      _ = eV (eV.symm (A.restrictSections (homOfLE h) x)) :=
        (congrArg (A.restrictSections (homOfLE h)) (eW.apply_symm_apply x)).trans
          (eV.apply_symm_apply _).symm
  have hchart (T : U.affineOpens) :
      (gradedConeChartIso B T).inv ≫ pullback.fst (gradedConeProj B) T.1.ι =
        Spec.map (e T).inv ≫ A.relativeSpecCover.f T := by
    have hpb := A.isPullback_relativeSpecCover T
    have hinv : (gradedConeChartIso B T).inv =
        Spec.map (e T).inv ≫ hpb.isoPullback.hom ≫
          (pullbackSymmetry T.1.ι (gradedConeProj B)).hom := by
      simp [gradedConeChartIso, Iso.trans_inv, Iso.symm_inv,
        Functor.mapIso_inv, Iso.op_inv, Scheme.Spec_map, e]
    calc
      (gradedConeChartIso B T).inv ≫ pullback.fst (gradedConeProj B) T.1.ι =
          Spec.map (e T).inv ≫ hpb.isoPullback.hom ≫
            (pullbackSymmetry T.1.ι (gradedConeProj B)).hom ≫
              pullback.fst (gradedConeProj B) T.1.ι := by
        simpa only [Category.assoc] using congrArg (· ≫ pullback.fst (gradedConeProj B) T.1.ι) hinv
      _ = Spec.map (e T).inv ≫ A.relativeSpecCover.f T := by
        rw [pullbackSymmetry_hom_comp_fst]
        exact congrArg (Spec.map (e T).inv ≫ ·) hpb.isoPullback_hom_snd
  calc
    Spec.map r ≫ (gradedConeChartIso B W).inv ≫ pullback.fst (gradedConeProj B) W.1.ι =
        Spec.map r ≫ Spec.map (e W).inv ≫ A.relativeSpecCover.f W :=
      congrArg (Spec.map r ≫ ·) (hchart W)
    _ = Spec.map (e V).inv ≫ Spec.map s ≫ A.relativeSpecCover.f W := by
      rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
      exact congrArg (fun k => Spec.map k ≫ A.relativeSpecCover.f W) hring
    _ = (gradedConeChartIso B V).inv ≫ pullback.fst (gradedConeProj B) V.1.ι := by
      rw [relativeSpecCover_restrict A W V h]
      exact (hchart V).symm

end HodgeAtoms.Stack
