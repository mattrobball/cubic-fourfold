module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Limits
import HodgeAtoms.Nodes.change.«4dc3bda2fc2f17511ff14076».stack_empty_fibre_contractible

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- The coproduct inclusions satisfy the fppf precoverage conditions on the coproduct. -/
private theorem sigmaInclusions_isCover {I : Type v} [Small.{u} I] (U : I → Scheme.{u}) :
    Presieve.ofArrows U (fun i => Limits.Sigma.ι U i) ∈ Scheme.fppfPrecoverage (∐ U) := by
  have hmem : Presieve.ofArrows U (fun i => Limits.Sigma.ι U i) ∈
      Scheme.precoverage (@Flat ⊓ @LocallyOfFinitePresentation) (∐ U) := by
    rw [Scheme.ofArrows_mem_precoverage_iff]
    refine ⟨?_, fun i => ⟨inferInstance, inferInstance⟩⟩
    intro x
    have hx : x ∈ (⊤ : Scheme.Opens (∐ U)) := trivial
    rw [← Scheme.OpenCover.iSup_opensRange (sigmaOpenCover U)] at hx
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
    exact ⟨i, hi⟩
  exact hmem

/-- Coproduct inclusions are monomorphisms. -/
private theorem mono_sigmaι {I : Type v} [Small.{u} I] (U : I → Scheme.{u}) (i : I) :
    Mono (Limits.Sigma.ι U i) := by
  have hoi : IsOpenImmersion (Limits.Sigma.ι U i) := by
    rw [← sigmaOpenCover_f U i]
    exact (sigmaOpenCover U).map_prop i
  infer_instance

/-- The compatibility morphism of the descent datum built from the objects `x i`. -/
private noncomputable def coproductDescentHom (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x : ∀ i, X.toSchPseudofunctor.obj ⟨op (U i)⟩)
    {Y : Scheme.{u}} (q : Y ⟶ ∐ U) {i₁ i₂ : I}
    (f₁ : Y ⟶ U i₁) (f₂ : Y ⟶ U i₂)
    (hf₁ : f₁ ≫ Limits.Sigma.ι U i₁ = q) (hf₂ : f₂ ≫ Limits.Sigma.ι U i₂ = q) :
    (X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj (x i₁) ⟶
      (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj (x i₂) := by
  by_cases h : i₁ = i₂
  · subst h
    have hfe : f₁ ≫ Limits.Sigma.ι U i₁ = f₂ ≫ Limits.Sigma.ι U i₁ := hf₁.trans hf₂.symm
    have hfm : f₁ = f₂ := (mono_sigmaι U i₁).right_cancellation f₁ f₂ hfe
    subst hfm
    exact 𝟙 _
  · have hne : Nonempty ((X.toSchPseudofunctor.map f₁.op.toLoc).toFunctor.obj (x i₁) ≅
        (X.toSchPseudofunctor.map f₂.op.toLoc).toFunctor.obj (x i₂)) :=
      (empty_fiber_iso_and_subsingleton X
        (isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h) _ _).1
    exact (Classical.choice hne).hom

/-- In the equal-index case the compatibility morphism is the identity. -/
private lemma coproductDescentHom_eq (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x : ∀ i, X.toSchPseudofunctor.obj ⟨op (U i)⟩)
    {Y : Scheme.{u}} (q : Y ⟶ ∐ U) {i : I} (f : Y ⟶ U i)
    (hf₁ : f ≫ Limits.Sigma.ι U i = q) (hf₂ : f ≫ Limits.Sigma.ι U i = q) :
    coproductDescentHom X U x q f f hf₁ hf₂ = 𝟙 _ := by
  unfold coproductDescentHom
  split
  · rfl
  · exact absurd rfl (by assumption)

/-- Objects of a stack in groupoids over the members of a coproduct family of schemes glue to an
object over the coproduct scheme. -/
@[blueprint "coproduct_stack_glue_objects"]
theorem coproduct_glueObjects_of_stack (X : StackInGroupoids.{u}) {I : Type v} [Small.{u} I]
    (U : I → Scheme.{u}) (x : ∀ i, X.toSchPseudofunctor.obj ⟨op (U i)⟩) :
    ∃ x₀ : X.toSchPseudofunctor.obj ⟨op (∐ U)⟩, ∀ i,
      Nonempty ((X.toSchPseudofunctor.map (Limits.Sigma.ι U i).op.toLoc).toFunctor.obj x₀
        ≅ x i) := by
  classical
  let D : X.toSchPseudofunctor.DescentData (fun i => Limits.Sigma.ι U i) :=
    { obj := fun i => x i
      hom := fun Y q i₁ i₂ f₁ f₂ hf₁ hf₂ => coproductDescentHom X U x q f₁ f₂ hf₁ hf₂
      pullHom_hom := by
        intro Y' Y g q q' hq i₁ i₂ f₁ f₂ hf₁ hf₂ gf₁ gf₂ hgf₁ hgf₂
        have hqf₁ : gf₁ ≫ Limits.Sigma.ι U i₁ = q' := by
          rw [← hgf₁, Category.assoc, hf₁]; exact hq
        have hqf₂ : gf₂ ≫ Limits.Sigma.ι U i₂ = q' := by
          rw [← hgf₂, Category.assoc, hf₂]; exact hq
        by_cases h : i₁ = i₂
        · subst h
          have hfe : f₁ ≫ Limits.Sigma.ι U i₁ = f₂ ≫ Limits.Sigma.ι U i₁ :=
            hf₁.trans hf₂.symm
          have hfme : f₁ = f₂ := (mono_sigmaι U i₁).right_cancellation _ _ hfe
          subst hfme
          have hgf : gf₁ ≫ Limits.Sigma.ι U i₁ = gf₂ ≫ Limits.Sigma.ι U i₁ :=
            hqf₁.trans hqf₂.symm
          have hgfe : gf₁ = gf₂ := (mono_sigmaι U i₁).right_cancellation _ _ hgf
          subst hgfe
          rw [coproductDescentHom_eq X U x q f₁ hf₁ hf₂,
            coproductDescentHom_eq X U x q' gf₁ hqf₁ hqf₂]
          simp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
          simp
        · have hY' : IsEmpty Y' := isEmpty_of_commSq_sigmaι_of_ne ⟨hqf₁.trans hqf₂.symm⟩ h
          exact @Subsingleton.elim _ ((empty_fiber_iso_and_subsingleton X hY' _ _).2) _ _
      hom_self := by
        intro Y q i g hg
        exact coproductDescentHom_eq X U x q g hg hg
      hom_comp := by
        intro Y q i₁ i₂ i₃ f₁ f₂ f₃ hf₁ hf₂ hf₃
        by_cases h13 : i₁ = i₃
        · by_cases h12 : i₁ = i₂
          · subst h13
            subst h12
            have hf12 : f₁ ≫ Limits.Sigma.ι U i₁ = f₂ ≫ Limits.Sigma.ι U i₁ :=
              hf₁.trans hf₂.symm
            have hf13 : f₁ ≫ Limits.Sigma.ι U i₁ = f₃ ≫ Limits.Sigma.ι U i₁ :=
              hf₁.trans hf₃.symm
            have hfm2 : f₁ = f₂ := (mono_sigmaι U i₁).right_cancellation _ _ hf12
            have hfm3 : f₁ = f₃ := (mono_sigmaι U i₁).right_cancellation _ _ hf13
            subst hfm2
            subst hfm3
            simp only [coproductDescentHom_eq X U x q]
            simp
          · have hY : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₂.symm⟩ h12
            exact @Subsingleton.elim _ ((empty_fiber_iso_and_subsingleton X hY _ _).2) _ _
        · have hY : IsEmpty Y := isEmpty_of_commSq_sigmaι_of_ne ⟨hf₁.trans hf₃.symm⟩ h13
          exact @Subsingleton.elim _ ((empty_fiber_iso_and_subsingleton X hY _ _).2) _ _
  }
  have hess : (X.toSchPseudofunctor.toDescentData
      (fun i => Limits.Sigma.ι U i)).EssSurj := by
    have := Pseudofunctor.isEquivalence_toDescentData X.toSchPseudofunctor
      (fun i => Limits.Sigma.ι U i)
      (Precoverage.generate_mem_toGrothendieck (sigmaInclusions_isCover U))
    infer_instance
  obtain ⟨x₀, ⟨α⟩⟩ := hess.mem_essImage D
  refine ⟨x₀, fun i => ?_⟩
  exact ⟨α.hom.hom i, α.symm.hom.hom i,
    congrArg (fun φ : Pseudofunctor.DescentData.Hom _ _ => φ.hom i) α.hom_inv_id,
    congrArg (fun φ : Pseudofunctor.DescentData.Hom _ _ => φ.hom i) α.inv_hom_id⟩

end HodgeAtoms.Stack
