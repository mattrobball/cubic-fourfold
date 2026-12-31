module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso
public import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map
public import HodgeAtoms.Nodes.Concepts.stack_cotangent_transitivity_for_composite
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory
public import HodgeAtoms.Nodes.«def».stack_layer.smooth_over
import HodgeAtoms.Nodes.Concepts.is_stable_map_square_obstruction_arrow.reduce_to_scheme_base
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_prestable_triangles
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_artin_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_tensor_ge
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_vanishing

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_mixed_ranks
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_relative_triangles
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_ranked_prestable_class
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_relative_class
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_ranked_cone
public noncomputable section
open CategoryTheory.Pretriangulated
open TauCeti.SheafOfModules (ringCatSheaf)

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false


/-- Compare the ordinary and mixed Behrend–Fantechi classes in matching degree using the relative obstruction triangle, the cotangent comparison and the smooth prestable projection. -/
theorem verticalVirtualClassComparison
    {S : Scheme.{0}} (b₀ : S ⟶ Spec (CommRingCat.of ℂ)) [Smooth b₀]
    {X B₁ C D : StackOver (Spec (CommRingCat.of ℂ))} {b c d : ℤ} {r₁ r₀ t₁' t₀' : ℕ}
    (hS : IsDeligneMumford (schemeStack S))
    (h₀ : IsDeligneMumford (schemeStack (Spec (CommRingCat.of ℂ))))
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, schemeStackMap b₀⟩ b)
    (h₁ : SmoothAlgebraicStackOfDimension B₁ b) (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X ⟨schemeStack S, schemeStackMap b₀⟩) (p₁ : StackOver.Hom X B₁)
    (g : StackOver.Hom X C) (h : StackOver.Hom C ⟨schemeStack S, schemeStackMap b₀⟩)
    (hSm : IsSmoothOver ⟨C.X, h.left⟩)
    (i₁ : StackInGroupoids.Hom B₁.X (schemeStack S))
    (hi₁ : ∀ V, (i₁.app V).toFunctor.IsEquivalence)
    (e₁ : p.left = p₁.left.vcomp i₁)
    (E₁ : RelativePerfectObstructionTheory (X := X.X) (Y := B₁.X) p₁.left hX.1 h₁.1)
    (H₁ : BehrendFantechiConeWitness hX h₁ p₁ E₁ r₁ r₀)
    (P₁ : RelativeDmCotangentPresentation (X := X.X) (S := (schemeStack S)) p.left)
    (t₁ : StackCotangentTransitivityForComposite (X := X.X) (B := B₁.X) (S := (schemeStack S))
      p₁.left i₁ hX.1 h₁.1 hB.1
      E₁.presentation (e₁ ▸ P₁))
    (hf : p.left = g.left.vcomp h.left)
    (R : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S)
      g.left h.left hX.1 hC.1 hB.1 R.presentation (hf ▸ P₁))
    (A : StableMapAbsoluteObstructionTheory g.left h.left p.left hf hX.1 hC.1 hB.1 R P₁ T)
    (hD : SmoothAlgebraicStackOfDimension D d) (hdim : c = d + b)
    (q : StackOver.Hom X D) (π : StackOver.Hom C D)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅ g.left ≫ π.left)
    (E : RelativePerfectObstructionTheory (X := X.X) (Y := D.X) q.left hX.1 hD.1)
    (W : BehrendFantechiConeWitness hX hD q E t₁' t₀')
    (V : DifferentialStackModules X.X)
    (hV : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)) V) :
    letI := smallEtaleHasDerivedCategory X.X
    letI : Category.{1} (DerivedCategory (DifferentialStackModules X.X)) :=
      @instCategoryDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X.X)
    let K := (DerivedCategory.singleFunctor (DifferentialStackModules X.X) 0).obj V
    ∀ (iK : K ≅ (dmStackDerivedPullback p.left hS hX.1).obj
          (dmEtaleCotangentComplex (schemeStackMap b₀) hS h₀))
      (u : K ⟶ DerivedCategory.Q.obj E.resolution)
      (x : DerivedCategory.Q.obj E.resolution ⟶ DerivedCategory.Q.obj R.resolution)
      (w : DerivedCategory.Q.obj R.resolution ⟶ K⟦(1 : ℤ)⟧),
    Triangle.mk u x w ∈ distTriang _ →
    IsIso ((DerivedCategory.homologyFunctor _ (-1)).map x) →
    x ≫ R.morphism = E.morphism ≫ (dmDerivedPullbackIdentityIso X.X hX.1).inv.app _ ≫
      (RelativeDmCotangentDescent hX.1 hX.1 hD.1 hC.1 q.left g.left (𝟙 _) π.left e
        E.presentation R.presentation).val →
    letI := smallEtaleHasDerivedCategory X.X
    ∀ j : @Iso _ (@instCategoryDerivedCategory _ _ _ (smallEtaleHasDerivedCategory X.X))
        (DerivedCategory.Q.obj E₁.resolution) A.homotopyFiber.fiber,
    let transport : ∀ {g g' : StackInGroupoids.Hom X.X (schemeStack S)} (e : g = g')
        (P : RelativeDmCotangentPresentation g),
        (e ▸ P : RelativeDmCotangentPresentation g').cotangentObject hX.1 hB.1 =
          P.cotangentObject hX.1 hB.1 := by
      intro g g' e P
      cases e
      rfl
    E₁.morphism = j.hom ≫ A.morphism ≫ eqToHom (transport hf P₁) ≫ eqToHom (transport e₁ P₁).symm ≫
      relativeDmCotangentChangeBaseMap i₁ _ t₁.chartComparison hX.1 h₁.1 hB.1 →
    ∀ hd : d + (t₀' : ℤ) - t₁' = b + (r₀ : ℤ) - r₁,
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hD q E W) =
        behrendFantechiVirtualClass hX h₁ p₁ E₁ H₁ := by
  intro K iK u x w ht hu sq j transport he hd
  obtain ⟨R', s₁, s₀, z, H, hr, hz⟩ := verticalRankedCone b₀ hB p.left hX hS h₀
    hC g E R W.presentation.obstructionRanks K iK u x w ht
  have dr : c + (s₀ : ℤ) - s₁ = d + (t₀' : ℤ) - t₁' := by omega
  have rel := verticalRelativeClass hX hC hD g q π hπ e E W R R' H z hz V hV u x w _ rfl ht hu sq dr
  rw [← rel, rationalChowReindex_trans]
  exact verticalRankedPrestableClass (schemeStackMap b₀) hX hB h₁ hC p p₁ g h hSm i₁ hi₁ e₁
    E₁ H₁ P₁ t₁ hf R R' H z hz T A j he (dr.trans hd)

end HodgeAtoms.Stack
