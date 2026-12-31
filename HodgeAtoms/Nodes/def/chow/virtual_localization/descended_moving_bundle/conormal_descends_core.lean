module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presents
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.dual_pullback
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.induced_normal_cone_embedding_public.squareCellComponent
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.lies_over
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_presentation_exists
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_atlas_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_lies_over
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.conormal_quotient_natural
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion.api

/-!
# Descent of a conormal surjection from an equivariant surjection, for squares of stacks
-/

public section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Base[" k "]" => (⟨schemeStack Pt[k], 𝟙 (schemeStack Pt[k]).toSchPseudofunctor⟩ :
  StackOver Pt[k])
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let `f` be a morphism of quotients with atlases `t` and `tX` and closed base change `i` on the
atlases. An equivariant surjection `q` from the dual of the pullback of `N` onto the conormal module of
`i` descends to a surjection from the dual of `N` onto the conormal sheaf of `f`. -/
theorem exists_conormalSurjection_liesOver_of_equivariant {F X Q R P Z : StackInGroupoids.{u}} {t : StackInGroupoids.Hom F Q}
    {f : StackInGroupoids.Hom Q R} {i : StackInGroupoids.Hom F X} {tX : StackInGroupoids.Hom X R}
    {p₁ p₂ : StackInGroupoids.Hom P F} {j : StackInGroupoids.Hom P Z} {g₁ g₂ : StackInGroupoids.Hom Z X}
    {hF : IsDeligneMumford F} {hX : IsDeligneMumford X}
    {hP : IsDeligneMumford P} {hZ : IsDeligneMumford Z}
    (hi : Stack.IsClosedImmersion i) (hf : Stack.IsClosedImmersion f)
    {S : Scheme.{u}} (toBaseX : StackInGroupoids.Hom X (schemeStack S))
    (κ : Cell(F, R; t.vcomp f, i.vcomp tX)) (hκ : IsTwoCartesianWithCell f tX t i κ)
    (c₁ : Cell(P, X; p₁.vcomp i, j.vcomp g₁)) (hc₁ : IsTwoCartesianWithCell i g₁ p₁ j c₁)
    (c₂ : Cell(P, X; p₂.vcomp i, j.vcomp g₂)) (hc₂ : IsTwoCartesianWithCell i g₂ p₂ j c₂)
    (l : Cell(P, Q; p₁.vcomp t, p₂.vcomp t)) (m : Cell(Z, R; g₁.vcomp tX, g₂.vcomp tX))
    (hm : IsTwoCartesianWithCell tX tX g₁ g₂ m)
    (compat : ∀ z, (Pseudofunctor.CoGrothendieck.map f).map (squareCellComponent p₁ t p₂ t l z) ≫
        squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₂).obj z) ≫
          (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₂ i j g₂ c₂ z) =
      squareCellComponent t f i tX κ ((Pseudofunctor.CoGrothendieck.map p₁).obj z) ≫
        (Pseudofunctor.CoGrothendieck.map tX).map (squareCellComponent p₁ i j g₁ c₁ z) ≫
          squareCellComponent g₁ tX g₂ tX m ((Pseudofunctor.CoGrothendieck.map j).obj z))
    (lift : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) R), IsRepresentableWith (HoldsViaSome @Smooth) t →
      ∃ (T₁ : Scheme.{u}) (t₁ : StackInGroupoids.Hom (schemeStack T₁) X)
        (b : (Pseudofunctor.CoGrothendieck.map tX).obj (schemePointObject t₁) ⟶ schemePointObject t),
        IsRepresentableWith (HoldsViaSome @Smooth) t₁ ∧ Smooth (show T₁ ⟶ T from b.base) ∧ Surjective (show T₁ ⟶ T from b.base))
    (smooth : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp tX))
    (smooth₁ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₁))
    (smooth₂ : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) Z), IsRepresentableWith (HoldsViaSome @Smooth) t →
      IsRepresentableWith (HoldsViaSome @Smooth) (t.vcomp g₂))
    (charts : ∀ (T : Scheme.{u}) (r : StackInGroupoids.Hom (schemeStack T) X), IsRepresentableWith (HoldsViaSome @Smooth) r →
      ∀ (y : Z.toSchPseudofunctor.CoGrothendieck) (v : (Pseudofunctor.CoGrothendieck.map g₁).obj y ⟶ schemePointObject r),
        ∃ (T' : Scheme.{u}) (r' : StackInGroupoids.Hom (schemeStack T') Z) (_ : IsRepresentableWith (HoldsViaSome @Smooth) r')
          (v₁ : y ⟶ schemePointObject r')
          (v₂ : (Pseudofunctor.CoGrothendieck.map g₁).obj (schemePointObject r') ⟶ schemePointObject r),
          (Pseudofunctor.CoGrothendieck.map g₁).map v₁ ≫ v₂ = v)
    (N : StackFiniteLocallyFreeModule Q)
    {M : DifferentialStackModules F}
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t (stackFiniteLocallyFree_dual N))) ≅ M)
    (q : M ⟶ dmConormalModule i hX hF)
    (_ : Epi q)
    (lin : (dmModulePullback p₁ hF hP).obj M ≅ (dmModulePullback p₂ hF hP).obj M)
    (hlin : IsQuotientModuleLinearization t p₁ p₂ hF hP (stackFiniteLocallyFree_dual N) M ε l lin)
    {b₁ : (dmModulePullback p₁ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₁ : IsDmConormalBaseChange hF hX hP hZ i g₁ p₁ j c₁ b₁)
    {b₂ : (dmModulePullback p₂ hF hP).obj (dmConormalModule i hX hF) ⟶ dmConormalModule j hZ hP}
    (hb₂ : IsDmConormalBaseChange hF hX hP hZ i g₂ p₂ j c₂ b₂)
    (equivariant : (dmModulePullback p₁ hF hP).map q ≫ b₁ =
      lin.hom ≫ (dmModulePullback p₂ hF hP).map q ≫ b₂) :
    ∃ Q₁ : StackConormalSurjection f N,
      ConormalSurjectionLiesOver (i := i) (hF := hF) (hX := hX) t tX Q₁ toBaseX ε
        (q ≫ dmConormalDifferential hF hX (schemeStack_isDeligneMumford S) i toBaseX) := by
  have hj := isClosedImmersion_of_isTwoCartesianWithCell _ _ _ _ _ hi hc₁
  obtain ⟨Q₀, h₀⟩ := exists_conormalSurjection_presents hF hX hi (stackFiniteLocallyFree_pullback t N)
    ((dualPullbackEtaleIso t N).inv ≫ ε.hom ≫ q) inferInstance
  obtain ⟨Q₁, hQ⟩ := exists_descended_stackConormalSurjection hf κ hκ lift smooth N Q₀
    (h₀.natural_of_equivariant hi hj κ hκ c₁ hc₁ c₂ hc₂ l m hm compat smooth₁ smooth₂ charts N ε q lin
      hlin hb₁ hb₂ equivariant)
  exact ⟨Q₁, conormalSurjectionLiesOver_of_presents hi toBaseX κ ε q h₀ smooth hQ⟩

end HodgeAtoms
