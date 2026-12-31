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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_data
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_product_charts
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_obstruction_theory.vertical_virtual_class_comparison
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


open CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry.Spaces
attribute [local instance_reducible] schemeStack AlgSpace.ofScheme
local notation "S₀" => Spec (CommRingCat.of ℂ)
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Relative obstruction data on the same universal curve with compatible evaluation and genus-zero trace give the same ordinary and mixed virtual class after reindexing, for a target which is a product étale locally. -/
theorem verticalDataClass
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
    (hD : SmoothAlgebraicStackOfDimension D d) (hdim : c = d + b)
    (q : StackOver.Hom X D) (π : StackOver.Hom C D)
    (hπ : IsRepresentableWith (HoldsViaSome @Smooth) π.left)
    (e : ((𝟙 _ : X.X.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor) ≫ q.left :
      X.X.toSchPseudofunctor ⟶ D.X.toSchPseudofunctor) ≅ g.left ≫ π.left)
    {Y Z L : Scheme.{0}} (pY : Y ⟶ S) [Smooth pY] [Smooth (pY ≫ b₀)]
    (gZ : Z ⟶ S₀) (l : L ⟶ S) [Etale l] [Surjective l]
    (z : pullback gZ (l ≫ b₀) ≅ pullback pY l)
    (hz : z.hom ≫ pullback.snd pY l = pullback.snd _ _)
    {U C₁ C₂ : StackInGroupoids.{0}} (r : St[U] ⟶ St[X.X]) {n₁ n₂ : ℤ}
    {q₁ : St[C₁] ⟶ St[D.X]} {q₂ : St[C₂] ⟶ St[C.X]}
    {ρ₁ : St[U] ⟶ St[C₁]} {ρ₂ : St[U] ⟶ St[C₂]}
    (ec₁ : r ≫ q.left ≅ ρ₁ ≫ q₁) (ec₂ : r ≫ g.left ≅ ρ₂ ≫ q₂)
    {is₁ : StackInGroupoids.Hom C₁ (schemeStack S₀) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    {is₂ : StackInGroupoids.Hom C₂ (schemeStack S) →
      StackInGroupoids.Hom U (schemeStack Y) → Prop}
    (D₁ : StableMapRelativePOTData (U := U) (pY ≫ b₀) n₁ X q.left q₁ r ρ₁ ec₁ is₁)
    (D₂ : StableMapRelativePOTData (U := U) pY n₂ ⟨X.X,p.left⟩ g.left q₂ r ρ₂ ec₂ is₂)
    (hF : D₂.F = D₁.F)
    (ev : D₁.F ≫ schemeStackMap pY ≅ r ≫ p.left)
    (j : St[C₂] ⟶ St[C₁])
    (dc : 𝟙 St[U] ≫ ρ₁ ≅ ρ₂ ≫ j)
    (β : q₂ ≫ π.left ≅ j ≫ q₁) (δ : D₂.h ≫ schemeStackMap b₀ ≅ j ≫ D₁.h)
    (coh : Bicategory.whiskerRightIso (ρ_ r ≪≫ (λ_ r).symm) q.left ≪≫
        ((α_ (𝟙 St[U]) r q.left) ≪≫ Bicategory.whiskerLeftIso (𝟙 St[U]) ec₁ ≪≫
          (α_ (𝟙 St[U]) ρ₁ q₁).symm ≪≫ Bicategory.whiskerRightIso dc q₁ ≪≫ α_ ρ₂ j q₁) =
      ((α_ r (𝟙 St[X.X]) q.left) ≪≫ Bicategory.whiskerLeftIso r e ≪≫
        (α_ r g.left π.left).symm ≪≫ Bicategory.whiskerRightIso ec₂ π.left ≪≫ α_ ρ₂ q₂ π.left) ≪≫
        Bicategory.whiskerLeftIso ρ₂ β)
    (cx : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (cs : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X.X))
    (dx : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (ds : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X.X)
    (hsch : ∀ (V : Scheme.{0}) (w : StackInGroupoids.Hom (schemeStack V) X.X),
      ∃ (R : SpaceRep r w) (Z : Scheme.{0}), Nonempty (R.space ≅ yoneda.obj Z))
    (hfib : HasPrestableGeometricFibres r)
    (hr : IsRepresentableWith (fun _ _ _ => True) r)
    (htr : IsIso (D₁.system.descent r D₁.hU D₁.hM D₁.hc).data.trace)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S)
      g.left h.left hX.1 hC.1 hB.1 D₂.pot.presentation (hf ▸ P₁))
    (A : StableMapAbsoluteObstructionTheory g.left h.left p.left hf hX.1 hC.1 hB.1 D₂.pot P₁ T)
    (W : BehrendFantechiConeWitness hX hD q D₁.pot t₁' t₀') :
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
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hD q D₁.pot W) =
        behrendFantechiVirtualClass hX h₁ p₁ E₁ H₁ := by
  intro ji transport he hd
  obtain ⟨I,T₀,t,ht,hcov,ct,dt,chart⟩ := verticalProductCharts b₀ pY gZ l z hz hX.1 p.left
  obtain ⟨V,hV,⟨iK⟩,u,x,w,ht₀,hu,sq⟩ :=
    verticalPOTDataTriangle (pY ≫ b₀) pY b₀ rfl X.toBase p.left r ec₁ ec₂ D₁ D₂ hF ev
      π.left j e dc β δ coh X.toBase cx cs dx ds hsch hfib hr htr T₀ t ht hcov ct dt gZ chart
  exact verticalVirtualClassComparison b₀ hS h₀ hX hB h₁ hC p p₁ g h hSm i₁ hi₁ e₁ E₁ H₁
    P₁ t₁ hf D₂.pot T A hD hdim q π hπ e D₁.pot W V hV iK u x w ht₀ hu sq ji he hd

end HodgeAtoms.Stack
