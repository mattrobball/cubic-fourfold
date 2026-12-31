module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.alg_space_pullback.etale_atlas
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_every_etale_presentation.api
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.smooth_artin_stack_definition
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

/-!
# Etale atlas of a pullback over an algebraic space, with properties transferred to the base
-/

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- Atlas transfer for a presheaf pullback over an algebraic space: given an etale atlas
`aV : h_V ⟶ F` of an algebraic space `F` (only its representable diagonal is used), a map
`β : Q ⟶ F` from an algebraic space `Q`, and a map `τ : Q ⟶ h_T` that is flat and locally of
finite presentation on some etale presentation and surjective on some etale presentation,
the pullback presheaf `h_V ×_F Q` admits a scheme etale atlas whose composite to `T` (through
the projection to `Q` and then `τ`) is flat, locally of finite presentation and surjective.
The atlas of the pullback is obtained from `exists_etaleAtlas_pullback`; its composite to `Q`
is an etale atlas of `Q` (composite of the atlas with the base change of `aV` along `β`), so
the properties of `τ` transfer by independence of the etale presentation. -/
@[blueprint "finite_inertia_slice_quotient_map_etale_chart_atlas"]
theorem finiteInertia_sliceQuotientMapEtaleChartAtlas {F Q : SchemePresheaf.{u}}
    {V T : Scheme.{u}} (aV : yoneda.obj V ⟶ F) (haV : EtaleAtlas aV)
    (β : Q ⟶ F) (τ : Q ⟶ yoneda.obj T)
    (hQ : IsAlgebraicSpace Q) (hFdiag : RepresentableDiagonal F)
    (hflat : HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation) τ)
    (hsurj : HoldsViaSome @Surjective τ) :
    ∃ (E : Scheme.{u}) (aE : yoneda.obj E ⟶ pullback aV β),
      MorphismProperty.presheaf @Etale.{u} aE ∧
      MorphismProperty.presheaf @Surjective.{u} aE ∧
      Flat (yoneda.preimage (aE ≫ pullback.snd aV β ≫ τ)) ∧
      LocallyOfFinitePresentation (yoneda.preimage (aE ≫ pullback.snd aV β ≫ τ)) ∧
      Surjective (yoneda.preimage (aE ≫ pullback.snd aV β ≫ τ)) := by
  have hflatSome : HoldsViaSome @Flat τ := by
    obtain ⟨π, hπ⟩ := hflat
    exact ⟨π, hπ.1⟩
  have hlfpSome : HoldsViaSome @LocallyOfFinitePresentation τ := by
    obtain ⟨π, hπ⟩ := hflat
    exact ⟨π, hπ.2⟩
  have hflatEvery : HoldsViaEvery @Flat τ :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inl rfl))) hQ τ).mp hflatSome
  have hlfpEvery : HoldsViaEvery @LocallyOfFinitePresentation τ :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hQ τ).mp hlfpSome
  have hsurjEvery : HoldsViaEvery @Surjective τ :=
    (holdsViaSome_iff_holdsViaEvery (Or.inr (Or.inl rfl)) hQ τ).mp hsurj
  obtain ⟨E, aE, haE⟩ := exists_etaleAtlas_pullback aV β
    ⟨V, 𝟙 _, EtaleAtlas.of_isIso _⟩ hQ.exists_etaleAtlas hFdiag
  have hsnd : ∀ (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange],
      MorphismProperty.presheaf P aV → MorphismProperty.presheaf P (pullback.snd aV β) := by
    intro P _ hP
    haveI : (MorphismProperty.presheaf P).IsStableUnderBaseChange :=
      MorphismProperty.relative_isStableUnderBaseChange P
    exact MorphismProperty.pullback_snd aV β hP
  have hetaleComp : MorphismProperty.presheaf @Etale.{u} (aE ≫ pullback.snd aV β) := by
    haveI : MorphismProperty.IsStableUnderComposition @Etale.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    haveI : (MorphismProperty.presheaf @Etale.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Etale.{u})
    exact MorphismProperty.comp_mem _ _ _ haE.etale (hsnd @Etale haV.etale)
  have hsurjComp : MorphismProperty.presheaf @Surjective.{u} (aE ≫ pullback.snd aV β) := by
    haveI : MorphismProperty.IsStableUnderComposition @Surjective.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    haveI : (MorphismProperty.presheaf @Surjective.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @Surjective.{u})
    exact MorphismProperty.comp_mem _ _ _ haE.surjective (hsnd @Surjective haV.surjective)
  have hatlasQ : EtaleAtlas (aE ≫ pullback.snd aV β) := ⟨hetaleComp, hsurjComp⟩
  set πQ : EtalePresentation Q := ⟨E, aE ≫ pullback.snd aV β, hatlasQ⟩ with hπQ
  refine ⟨E, aE, haE.etale, haE.surjective, ?_, ?_, ?_⟩
  · exact (holdsViaEvery_iff_forall τ).mp hflatEvery πQ
  · exact (holdsViaEvery_iff_forall τ).mp hlfpEvery πQ
  · exact (holdsViaEvery_iff_forall τ).mp hsurjEvery πQ

end HodgeAtoms.Stack
