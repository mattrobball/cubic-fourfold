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
import HodgeAtoms.Nodes.Concepts.dm_cotangent_identity_square_iso_self
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_base_transport
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_artin_chart
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.smooth_tensor_ge
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.marked_slice_vanishing

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] CategoryTheory.GrothendieckTopology.wEqualsLocallyBijective_type_max
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false


/-- The absolute class presented over an equivalent base is the class
relative to the smooth Artin stack of curves, for a second relative theory
identified with the first, in the common dimension. -/
theorem verticalRankedPrestableClass
    {K : Type} [Field K] {S : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack S) (schemeStack (Spec (CommRingCat.of K))))
    {X B₁ C : StackOver (Spec (CommRingCat.of K))} {b c : ℤ} {r₁ r₀ s₁ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X)
    (hB : SmoothAlgebraicStackOfDimension ⟨schemeStack S, u⟩ b)
    (h₁ : SmoothAlgebraicStackOfDimension B₁ b) (hC : SmoothAlgebraicStackOfDimension C c)
    (p : StackOver.Hom X ⟨schemeStack S, u⟩) (p₁ : StackOver.Hom X B₁)
    (g : StackOver.Hom X C) (h : StackOver.Hom C ⟨schemeStack S, u⟩)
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
    (R' : RelativePerfectObstructionTheory (X := X.X) (Y := C.X) g.left hX.1 hC.1)
    (H : BehrendFantechiConeWitness hX hC g R' s₁ s₀)
    (z : DerivedCategory.Q.obj R'.resolution ≅ DerivedCategory.Q.obj R.resolution)
    (hz : z.hom ≫ R.morphism = R'.morphism ≫
      (dmCotangentIdentitySquareIso hX.1 hC.1 g.left R'.presentation R.presentation).hom)
    (T : StackCotangentTransitivityForComposite (X := X.X) (B := C.X) (S := schemeStack S)
      g.left h.left hX.1 hC.1 hB.1 R.presentation (hf ▸ P₁))
    (A : StableMapAbsoluteObstructionTheory g.left h.left p.left hf hX.1 hC.1 hB.1 R P₁ T)
    :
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
    ∀ hd : c + (s₀ : ℤ) - s₁ = b + (r₀ : ℤ) - r₁,
      rationalChowReindex (X := X.X) hd (behrendFantechiVirtualClass hX hC g R' H) =
        behrendFantechiVirtualClass hX h₁ p₁ E₁ H₁ := by
  intro j transport he hd
  obtain ⟨E, HE, a, ha, eq⟩ := behrendFantechiVirtualClass_reduce_etale_base hX hB h₁ p p₁ i₁ hi₁
    e₁ E₁ H₁ P₁ t₁ (j.hom ≫ A.morphism ≫ eqToHom (transport hf P₁))
    (by simpa only [Category.assoc] using he)
  rw [eq]
  obtain ⟨e, v, x, d, ht, hb, sq⟩ := verticalPrestableTriangles g.left h.left p.left hf hX.1 hC.1 hB.1
    R P₁ T A E (a ≪≫ j) (by simpa only [Iso.trans_hom, Category.assoc] using ha)
  have hleft : (Iso.refl _).hom ≫ E.morphism =
      E.morphism ≫
        (dmCotangentIdentitySquareIso hX.1 hB.1 p.left E.presentation E.presentation).hom := by
    rw [dmCotangentIdentitySquareIso_self]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  obtain ⟨v', x', d', ht', hb', sq'⟩ := verticalPresentationTriangles hX.1 hB.1 hC.1
    p.left g.left h.left e E R' E.presentation R.presentation E.morphism R.morphism
    (Iso.refl _) z hleft hz v x d ht hb sq.symm
  refine behrendFantechiVirtualClass_smoothBase_of_isZero hX hC hB g p h
    (fun _ t ht => smoothAtlasComposite hC.1 h.left hSm t ht) e E HE R' H T.pullback
    (markedSliceDualVanishing hX E R' T.pullback v' x' _ ht' ?_) v' x' _ _ rfl d' ht' hb' sq' rfl hd
  intro N hn
  rw [T.pullback_eq]
  exact smoothCotangentTensorGE g.left h.left hX.1 hC.1 hB.1 hSm R.presentation _ _ _ T.atlasLift N hn

end HodgeAtoms.Stack
