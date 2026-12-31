module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Affine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Points
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.forgotten_mark_fiber_contraction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Limits.Shapes.Connected
public import Mathlib.LinearAlgebra.TensorPower.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.EquivalenceRelation
public import TauCeti.RingTheory.Ideal.AssociatedGraded
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.qstab2_faithful_rigidity

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- A compatible first-mark contraction induces a faithful functor to the category of sections. -/
@[blueprint "qstab2_section_inverse_faithful"]
theorem qstab2SectionInverseFaithful
    (Y : SmoothProjectiveComplexVariety)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2
      (ComplexPoint (Over.mk Y.structureMap)))
    (n : ℕ) (h : β ≠ 0 ∨ 4 ≤ n + 1) :
    let sY := Y.structureMap
    let Stable (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      ((degreeStableMapProperty Y m β).prop
        (LocallyDiscrete.mk (op S))).FullSubcategory
    let curve (S : Over (Spec (.of ℂ))) (m : ℕ) : Stable S m ⥤ Over S.left :=
      ObjectProperty.ι _ ⋙ Core.inclusion _ ⋙ ObjectProperty.ι _ ⋙
        PrestableMap.toCurve ⋙ PointedPrestableFamily.toOver
    let Section (S : Over (Spec (.of ℂ))) (m : ℕ) :=
      StructuredArrow (Over.mk (𝟙 S.left)) (curve S m)
    let inclusion (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Stable S m ⥤ MarkedMapObject sY S.hom m := ObjectProperty.ι _
    let proj (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Stable S m := StructuredArrow.proj _ _
    let sectionCurve (S : Over (Spec (.of ℂ))) (m : ℕ) :
        Section S m ⥤ Over S.left := proj S m ⋙ curve S m
    let underlying {S : Over (Spec (.of ℂ))} {m : ℕ} (η : Stable S m) := η.obj.of.obj
    ∀ (Φ : ∀ S, Stable S (n + 1) ⥤ Section S n)
      (ρ : ∀ S, curve S (n + 1) ⟶ Φ S ⋙ sectionCurve S n),
      (∀ S (η : Stable S (n + 1)),
        let ξδ := (Φ S).obj η
        let G := underlying ξδ.right
        let F := underlying η
        let r : F.curve.total ⟶ G.curve.total := ((ρ S).app η).left
        let δ : S.left ⟶ G.curve.total := ξδ.hom.left
        IsForgottenMarkFiberContraction F G 0 r (Over.w ((ρ S).app η)) ∧
        r ≫ G.map = F.map ∧
        (∀ i : Fin n, F.curve.marking i.succ ≫ r = G.curve.marking i) ∧
        δ = F.curve.marking 0 ≫ r)
      → ∀ S, (Φ S).Faithful := by
  intro sY StableDef curveDef SectionDef inclusionDef projDef sectionCurveDef underlyingDef Φ ρ hΦ S
  have hrigid : ∀ (X Y : StableDef S (n + 1)) (f g : X ⟶ Y),
      (Φ S).map f = (Φ S).map g →
      (curveDef S (n + 1)).map f ≫ (ρ S).app Y = (curveDef S (n + 1)).map g ≫ (ρ S).app Y →
      (curveDef S (n + 1)).map f = (curveDef S (n + 1)).map g := by
    intro X Y f g hfg hcancel
    let fC : (underlyingDef X).curve.total ⟶ (underlyingDef Y).curve.total :=
      f.hom.iso.hom.hom.curve.hom
    let gC : (underlyingDef X).curve.total ⟶ (underlyingDef Y).curve.total :=
      g.hom.iso.hom.hom.curve.hom
    haveI : IsIso fC := by infer_instance
    haveI : IsIso gC := by infer_instance
    let r : (underlyingDef Y).curve.total ⟶
        (underlyingDef ((Φ S).obj Y).right).curve.total := ((ρ S).app Y).left
    let e : (underlyingDef Y).curve.total ≅ (underlyingDef Y).curve.total :=
      (asIso gC).symm ≪≫ asIso fC
    have hcancel' : fC ≫ r = gC ≫ r :=
      congrArg Over.Hom.left hcancel
    have her : e.hom ≫ r = r := by
      change (inv gC ≫ fC) ≫ r = r
      rw [Category.assoc, hcancel', ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hfmark : ∀ i, (underlyingDef X).curve.marking i ≫ fC =
        (underlyingDef Y).curve.marking i := by
      intro i
      exact f.hom.iso.hom.hom.curve.marking_comp_hom i
    have hgmark : ∀ i, (underlyingDef X).curve.marking i ≫ gC =
        (underlyingDef Y).curve.marking i := by
      intro i
      exact g.hom.iso.hom.hom.curve.marking_comp_hom i
    have hem : ∀ i, (underlyingDef Y).curve.marking i ≫ e.hom =
        (underlyingDef Y).curve.marking i := by
      intro i
      change (underlyingDef Y).curve.marking i ≫ (inv gC ≫ fC) =
        (underlyingDef Y).curve.marking i
      have hginv : (underlyingDef Y).curve.marking i ≫ inv gC =
          (underlyingDef X).curve.marking i := by
        rw [← hgmark i, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
      rw [← Category.assoc, hginv, hfmark i]
    have hfib : IsForgottenMarkFiberContraction (underlyingDef Y)
        (underlyingDef ((Φ S).obj Y).right) 0 r (Over.w ((ρ S).app Y)) :=
      (hΦ S Y).1
    have hF : Stack.GenusZero (underlyingDef Y).curve.toBase := Y.obj.of.property
    have hG : Stack.GenusZero
        (underlyingDef ((Φ S).obj Y).right).curve.toBase :=
      ((Φ S).obj Y).right.obj.of.property
    have herig := hom_eq_id_of_isForgottenMarkFiberContraction hfib hF hG e her hem
    have hfgC : fC = gC := by
      have := congrArg (fun φ => gC ≫ φ) herig
      simpa [e] using this
    have hleft : ((curveDef S (n + 1)).map f).left =
        ((curveDef S (n + 1)).map g).left := by
      change fC = gC
      exact hfgC
    exact Over.OverMorphism.ext hleft
  refine ⟨?_⟩
  intro X Y f g hfg
  have hcancel : (curveDef S (n + 1)).map f ≫ (ρ S).app Y =
      (curveDef S (n + 1)).map g ≫ (ρ S).app Y := by
    have hsec : (Φ S ⋙ sectionCurveDef S n).map f = (Φ S ⋙ sectionCurveDef S n).map g :=
      congrArg (fun k => (sectionCurveDef S n).map k) hfg
    rw [(ρ S).naturality f, (ρ S).naturality g, hsec]
  have hcg : (curveDef S (n + 1)).map f = (curveDef S (n + 1)).map g :=
    hrigid X Y f g hfg hcancel
  apply (ObjectProperty.faithful_ι _).map_injective
  apply Core.hom_ext
  apply (ObjectProperty.faithful_ι _).map_injective
  apply PrestableMap.hom_ext
  apply PointedPrestableFamily.hom_ext
  have hleft := congrArg (fun k => Over.Hom.left k) hcg
  exact hleft

end HodgeAtoms.Stack

