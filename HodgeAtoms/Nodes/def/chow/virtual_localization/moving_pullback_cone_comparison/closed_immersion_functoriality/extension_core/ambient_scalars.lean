module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.PureRelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry Bicategory
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "sm(" f ")" => (show (schemeStack _).toSchPseudofunctor ⟶ (schemeStack _).toSchPseudofunctor from HodgeAtoms.schemeStackMap f)

set_option backward.isDefEq.respectTransparency false in
/-- Both ambient chart morphisms respect the same scalar map on the common affine
ambient. The first projection transfers relative smooth dimension to this algebra. -/
theorem coneSpecialization_ambientScalars {X S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor}
    {k : Type} [Field k] (π : S.toSchPseudofunctor ⟶ (schemeStack (Spec (.of k))).toSchPseudofunctor)
    {W₁ W₂ W : RelativeConeEmbeddingChart p} [IsAffine W₁.P] [IsAffine W.P]
    [Algebra k Γ(W₂.P, ⊤)] (s₁ : W₁.P ⟶ Spec (.of k)) (s₂ : W₂.P ⟶ Spec (.of k))
    (h₁ : W₁.toTarget.vcomp π = schemeStackMap s₁)
    (h₂ : W₂.toTarget.vcomp π = schemeStackMap s₂)
    (h : ∀ x, algebraMap k Γ(W₂.P, ⊤) x = s₂.appTop ((Scheme.ΓSpecIso (.of k)).inv x))
    (d : ℕ) [SmoothOfRelativeDimension d s₁] :
    let e := λ_ p ≪≫ (ρ_ p).symm
    ∀ (f : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e W₁ W)
      (g : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor) e W₂ W)
      [Etale f.r],
    ∃ (_ : Algebra k Γ(W.P, ⊤)),
      IsNoetherianRing Γ(W.P, ⊤) ∧ Etale (Spec.map f.r.appTop) ∧
      SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.P, ⊤)))) ∧
      ∃ u : Γ(W₂.P, ⊤) →ₐ[k] Γ(W.P, ⊤), u.toRingHom = g.r.appTop.hom := by
  intro e f g _
  have eq : f.r ≫ s₁ = g.r ≫ s₂ := by
    apply eq_of_schemeStackMap_iso
    let t₁ : (schemeStack W₁.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W₁.toTarget
    let t₂ : (schemeStack W₂.P).toSchPseudofunctor ⟶ S.toSchPseudofunctor := W₂.toTarget
    change t₁ ≫ π = sm(s₁) at h₁
    change t₂ ≫ π = sm(s₂) at h₂
    exact eqToIso (schemeStackMap_comp_eq f.r s₁) ≪≫ whiskerLeftIso sm(f.r) (eqToIso h₁.symm) ≪≫
      (α_ sm(f.r) t₁ π).symm ≪≫ whiskerRightIso (f.c₂.symm ≪≫ g.c₂) π ≪≫
      α_ sm(g.r) t₂ π ≪≫ whiskerLeftIso sm(g.r) (eqToIso h₂) ≪≫
        eqToIso (schemeStackMap_comp_eq g.r s₂).symm
  let s := f.r ≫ s₁
  let a := s.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  let _ := a.toAlgebra
  have hf : Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.P, ⊤))) = W.P.isoSpec.inv ≫ s := by
    change Spec.map ((Scheme.ΓSpecIso (.of k)).inv ≫ s.appTop) = _
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, Scheme.isoSpec_inv_naturality]
  have hd : SmoothOfRelativeDimension d (Spec.map (CommRingCat.ofHom (algebraMap k Γ(W.P, ⊤)))) := by
    rw [hf, show s = f.r ≫ s₁ from rfl]
    have : SmoothOfRelativeDimension 0 (W.P.isoSpec.inv ≫ f.r) :=
      (Etale.iff_smoothOfRelativeDimension_zero _).mp inferInstance
    rw [← Category.assoc]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) ((W.P.isoSpec.inv ≫ f.r) ≫ s₁))
  have hs := ((smoothOfRelativeDimension_iff_smooth_and_pureRelativeDimension _).mp hd).1
  have : Algebra.Smooth k Γ(W.P, ⊤) :=
    RingHom.smooth_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Smooth)).mp hs)
  refine ⟨inferInstance, Algebra.FiniteType.isNoetherianRing k _, ?_, hd,
    { g.r.appTop.hom with commutes' := ?_ }, rfl⟩
  · have ht : Spec.map f.r.appTop = W.P.isoSpec.inv ≫ f.r ≫ W₁.P.isoSpec.hom := by
      rw [← Category.assoc, ← Scheme.isoSpec_inv_naturality, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rw [ht]
    infer_instance
  · intro x
    rw [h]
    change _ = (f.r ≫ s₁).appTop ((Scheme.ΓSpecIso (.of k)).inv x)
    rw [eq, Scheme.Hom.comp_appTop]
    rfl

end HodgeAtoms.Stack
