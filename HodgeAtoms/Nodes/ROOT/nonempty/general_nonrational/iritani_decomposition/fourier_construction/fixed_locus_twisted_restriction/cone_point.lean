module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.cone_value
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_pushout
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.graded_kernel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import Mathlib.AlgebraicGeometry.Morphisms.Affine

public section
open AlgebraicGeometry CategoryTheory Limits Opposite HodgeAtoms.Stack
open scoped AlgebraicGeometry
namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false in
/-- An affine normal cone point supplies a graded ring homomorphism over the base with the prescribed degree-one values. -/
theorem bigJFixed_cone_point {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (h : IsAffineOpen (⊤ : P.Opens)) (T : Over U) (c : T ⟶ Over.mk i.normalConeToBase) :
    let I := i.ker.ideal ⟨⊤,h⟩
    ∃ f : I.AssociatedGraded →+* Γ(T.left, ⊤),
      (∀ x, f (algebraMap Γ(P, ⊤) _ x) = (T.hom ≫ i).appTop x) ∧
      (∀ (x : ↥(I ^ 1)) (hx : (x : Γ(P, ⊤)) ∈ i.ker.sections ⊤),
      normalConeSectionValue i T c (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x hx))) =
        f (Ideal.AssociatedGraded.mk I 1 x)) := by
  intro I
  let W : P.affineOpens := ⟨⊤, h⟩
  let a : T.left ⟶ Spec Γ(P, ⊤) := (T.hom ≫ i) ≫ P.topIso.inv ≫ h.isoSpec.hom
  have ha : a ≫ W.property.fromSpec = T.hom ≫ i := by
    have h1 : h.isoSpec.hom ≫ h.fromSpec = (⊤ : P.Opens).ι := h.isoSpec_hom_fromSpec
    have h2 : P.topIso.inv ≫ (⊤ : P.Opens).ι = 𝟙 P := by
      rw [← Scheme.topIso_hom]
      exact Iso.inv_hom_id _
    show ((T.hom ≫ i) ≫ P.topIso.inv ≫ h.isoSpec.hom) ≫ h.fromSpec = T.hom ≫ i
    calc ((T.hom ≫ i) ≫ P.topIso.inv ≫ h.isoSpec.hom) ≫ h.fromSpec
        = ((T.hom ≫ i) ≫ P.topIso.inv) ≫ (h.isoSpec.hom ≫ h.fromSpec) := by
          simp only [Category.assoc]
      _ = ((T.hom ≫ i) ≫ P.topIso.inv) ≫ (⊤ : P.Opens).ι := by rw [h1]
      _ = (T.hom ≫ i) ≫ (P.topIso.inv ≫ (⊤ : P.Opens).ι) := by rw [Category.assoc]
      _ = (T.hom ≫ i) ≫ 𝟙 P := by rw [h2]
      _ = T.hom ≫ i := Category.comp_id _
  obtain ⟨χ, hχb, hχc⟩ := (bigJFixed_cone_chart i W T a ha).1 c
  have hχb' : χ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded)) = a := hχb
  have ha' : a ≫ h.fromSpec = T.hom ≫ i := ha
  -- The inverse of `ΓSpecIso` at `Γ(P, ⊤)` is the appTop of `fromSpec` for the top open.
  have hΓfrom : (Scheme.ΓSpecIso Γ(P, ⊤)).inv = h.fromSpec.appTop := by
    apply (cancel_epi (Scheme.ΓSpecIso Γ(P, ⊤)).hom).mp
    rw [Iso.hom_inv_id]
    have hlem := h.ΓSpecIso_hom_fromSpec_app
    simpa using hlem.symm
  -- Degree zero, at the level of commutative-ring morphisms.
  have step1 : CommRingCat.ofHom (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) ≫
        (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv
      = (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫
        (Spec.map (CommRingCat.ofHom
          (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded))).appTop := by
    have hn := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom
      (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) :
      Γ(P, ⊤) ⟶ CommRingCat.of (i.ker.ideal W).AssociatedGraded)
    apply (cancel_mono
      (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).hom).mp
    simp only [Category.assoc, hn, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
  have hdeg0cat : CommRingCat.ofHom (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) ≫
        ((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv ≫ χ.appTop)
      = (T.hom ≫ i).appTop := by
    calc CommRingCat.ofHom (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) ≫
          ((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv ≫ χ.appTop)
        = (CommRingCat.ofHom (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) ≫
            (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv) ≫
            χ.appTop := by rw [Category.assoc]
      _ = ((Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫
            (Spec.map (CommRingCat.ofHom
              (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded))).appTop) ≫ χ.appTop := by
          rw [step1]
      _ = (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫
            ((Spec.map (CommRingCat.ofHom
              (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded))).appTop ≫ χ.appTop) := by
          rw [Category.assoc]
      _ = (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫
            (χ ≫ Spec.map (CommRingCat.ofHom
              (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded))).appTop := by
          rw [Scheme.Hom.comp_appTop]
      _ = (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫ a.appTop := by rw [hχb']
      _ = h.fromSpec.appTop ≫ a.appTop := by rw [hΓfrom]
      _ = (a ≫ h.fromSpec).appTop := (Scheme.Hom.comp_appTop a h.fromSpec).symm
      _ = (T.hom ≫ i).appTop := by rw [ha']
  refine ⟨((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv ≫
    χ.appTop).hom, ?_, ?_⟩
  · intro x
    show ConcreteCategory.hom ((CommRingCat.ofHom
        (algebraMap Γ(P, ⊤) (i.ker.ideal W).AssociatedGraded) :
        Γ(P, ⊤) ⟶ CommRingCat.of (i.ker.ideal W).AssociatedGraded) ≫
      ((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal W).AssociatedGraded)).inv ≫
        χ.appTop)) x = (T.hom ≫ i).appTop x
    have hx := congrArg (fun ψ : Γ(P, ⊤) ⟶ Γ(T.left, ⊤) => ConcreteCategory.hom ψ x) hdeg0cat
    simp only [CommRingCat.comp_apply] at hx ⊢
    exact hx
  · intro x hx
    have hv := bigJFixed_cone_value i h T c χ hχc x hx
    rw [hv]
    rfl

end HodgeAtoms
