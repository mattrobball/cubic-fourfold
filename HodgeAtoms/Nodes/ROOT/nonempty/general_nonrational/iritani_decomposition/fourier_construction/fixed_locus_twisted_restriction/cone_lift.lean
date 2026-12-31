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

/-- Maps into a spectrum are determined by `ΓSpecIso.inv ≫ appTop`. -/
theorem bigJFixed_cone_lift_spec_ext {X : Scheme} {R : CommRingCat} {g₁ g₂ : X ⟶ Spec R}
    (hg : (Scheme.ΓSpecIso R).inv ≫ g₁.appTop = (Scheme.ΓSpecIso R).inv ≫ g₂.appTop) :
    g₁ = g₂ := by
  apply (ΓSpec.adjunction.homEquiv X (op R)).symm.injective
  have h1 : ∀ g : X ⟶ Spec R, ((ΓSpec.adjunction.homEquiv X (op R)).symm g).unop
      = (Scheme.ΓSpecIso R).inv ≫ g.appTop := by
    intro g
    conv_rhs => rw [← (ΓSpec.adjunction.homEquiv X (op R)).apply_symm_apply g]
    exact (ΓSpecIso_inv_ΓSpec_adjunction_homEquiv _).symm
  apply Quiver.Hom.unop_inj
  rw [h1, h1, hg]

/-- On global sections, `Spec.map` is the ring map itself. -/
theorem bigJFixed_cone_lift_spec_appTop {R S : CommRingCat} (φ : R ⟶ S) (a : R) :
    (Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv a) = (Scheme.ΓSpecIso S).inv (φ a) := by
  have hh := ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) a
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hh
  exact hh.symm

/-- For the top open, `toSpecΓ` and `fromSpec` are inverse isomorphisms. -/
theorem bigJFixed_cone_lift_toSpecΓ_fromSpec {P : Scheme} (h : IsAffineOpen (⊤ : P.Opens)) :
    P.toSpecΓ ≫ h.fromSpec = 𝟙 P := by
  have h6 : P.toSpecΓ = P.topIso.inv ≫ h.isoSpec.hom := by
    apply bigJFixed_cone_lift_spec_ext
    simp only [Scheme.toSpecΓ_appTop, Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop,
      ← Category.assoc, Iso.inv_hom_id]
    rw [show P.topIso.inv.appTop = (⊤ : P.Opens).topIso.hom from by
      have hinv : CategoryTheory.inv (⊤ : P.Opens).topIso.inv = (⊤ : P.Opens).topIso.hom :=
        CategoryTheory.IsIso.Iso.inv_inv _
      rw [← hinv]
      apply CategoryTheory.IsIso.eq_inv_of_inv_hom_id
      have hι : (⊤ : P.Opens).ι.appTop = (⊤ : P.Opens).topIso.inv := by
        simp only [Scheme.Opens.topIso, Scheme.Hom.appTop]
        rfl
      rw [← hι, ← Scheme.Hom.comp_appTop]
      simp]
    simp only [Category.id_comp]
    exact (Iso.inv_hom_id _).symm
  rw [IsAffineOpen.fromSpec, h6]
  simp only [← Scheme.topIso_hom]
  simp

set_option backward.isDefEq.respectTransparency false in
/-- A graded ring map over the base defines an affine normal cone point with the specified degree-one values. -/
theorem bigJFixed_cone_lift {U P : Scheme.{0}} (i : U ⟶ P) [AlgebraicGeometry.IsClosedImmersion i]
    (h : IsAffineOpen (⊤ : P.Opens)) (T : Over U) :
    let I := i.ker.ideal ⟨⊤,h⟩
    ∀ (f : I.AssociatedGraded →+* Γ(T.left, ⊤)),
      (∀ x, f (algebraMap Γ(P, ⊤) _ x) = (T.hom ≫ i).appTop x) →
      ∃ c : T ⟶ Over.mk i.normalConeToBase, (∀ (x : ↥(I ^ 1)) (hx : (x : Γ(P, ⊤)) ∈ i.ker.sections ⊤),
      normalConeSectionValue i T c (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv ⊤
        (i.pullbackSections i.ker.sheaf ⊤ (i.ker.sectionMk x hx))) =
        f (Ideal.AssociatedGraded.mk I 1 x)) := by
  intro I f hf0
  -- The point of `Spec` of the associated graded ring corresponding to `f`.
  let χ : T.left ⟶ Spec (CommRingCat.of (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded) :=
    ΓSpec.adjunction.homEquiv T.left _ (CommRingCat.ofHom f).op
  have hχ : ∀ z : (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded,
      χ.appTop ((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded)).inv z)
        = f z := by
    intro z
    have h2 : (((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded)).inv
        ≫ χ.appTop) z) = f z := by
      show (((Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded)).inv
          ≫ (ΓSpec.adjunction.homEquiv T.left _ (CommRingCat.ofHom f).op).appTop) z) = f z
      rw [ΓSpecIso_inv_ΓSpec_adjunction_homEquiv]
      rfl
    simpa [CommRingCat.comp_apply] using h2
  -- The chart compatibility: `χ` lands over `T.hom ≫ i` in the base.
  have key : χ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded))
      = (T.hom ≫ i) ≫ P.toSpecΓ := by
    apply bigJFixed_cone_lift_spec_ext
    show (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫ (χ ≫ Spec.map (CommRingCat.ofHom
          (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded))).appTop
        = (Scheme.ΓSpecIso Γ(P, ⊤)).inv ≫ ((T.hom ≫ i) ≫ P.toSpecΓ).appTop
    have hRHS : (Scheme.ΓSpecIso Γ(P, ⊤)).inv
        ≫ ((T.hom ≫ i) ≫ P.toSpecΓ).appTop = (T.hom ≫ i).appTop := by
      simp only [Scheme.Hom.comp_appTop, Scheme.toSpecΓ_appTop, ← Category.assoc,
        Iso.inv_hom_id, Category.id_comp]
    rw [hRHS]
    ext y
    simp only [CommRingCat.comp_apply, Scheme.Hom.comp_appTop]
    have e2 : χ.appTop ((Spec.map (CommRingCat.ofHom
          (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded))).appTop
        ((Scheme.ΓSpecIso Γ(P, ⊤)).inv y))
        = f (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded y) := by
      rw [show (Spec.map (CommRingCat.ofHom
            (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded))).appTop
          ((Scheme.ΓSpecIso Γ(P, ⊤)).inv y)
        = (Scheme.ΓSpecIso (CommRingCat.of (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded)).inv
          (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded y)
        from bigJFixed_cone_lift_spec_appTop _ _]
      exact hχ _
    exact e2.trans (hf0 y)
  have ha : (χ ≫ Spec.map (CommRingCat.ofHom
        (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded)))
      ≫ (⟨⊤, h⟩ : P.affineOpens).property.fromSpec = T.hom ≫ i := by
    rw [key, Category.assoc, bigJFixed_cone_lift_toSpecΓ_fromSpec h, Category.comp_id]
  obtain ⟨c, hc⟩ := (bigJFixed_cone_chart i ⟨⊤, h⟩ T
    (χ ≫ Spec.map (CommRingCat.ofHom
      (algebraMap Γ(P, ⊤) (i.ker.ideal ⟨⊤, h⟩).AssociatedGraded))) ha).2 χ rfl
  refine ⟨c, fun x hx => ?_⟩
  rw [bigJFixed_cone_value i h T c χ hc x hx]
  exact hχ _

end HodgeAtoms
