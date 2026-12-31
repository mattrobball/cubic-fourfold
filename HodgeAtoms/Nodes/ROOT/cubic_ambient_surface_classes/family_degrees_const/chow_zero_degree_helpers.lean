module

public import HodgeAtoms.Nodes.ROOT.cubic_ambient_surface_classes.fiber_pairing_data_public.cubicFiberGeometry
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Commuting
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Restriction
public import StacksFrontier.AlgebraicGeometry.Chow.Bivariant.Transport
public import StacksFrontier.AlgebraicGeometry.Chow.FieldSituation
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.DiagonalSelfIntersection
public import StacksFrontier.AlgebraicGeometry.WeilCohomology.SmoothProjectiveScheme
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.AffineBase
import StacksFrontier.AlgebraicGeometry.WeilCohomology.Concrete.EquidimensionalCorrespondence
import StacksFrontier.AlgebraicGeometry.WeilDeRham.TraceAxiomAlgClosedPointGeneration
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.Chow
open Stacks.WeilCohomology

namespace HodgeAtoms

/-- The zero-cycle degree of the fundamental class `[Spec ℂ]_0` is `1`. -/
theorem zeroDegree_fundamentalChowClass_spec :
    zeroDegree ℂ (𝟙 (fieldChowSituation ℂ).S) rfl
      (fundamentalChowClass (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0) = 1 := by
  have hmk := chowDegree_mk (fieldChowSituation ℂ)
    (fun s => fieldChowSituation_dimensionFunction_eq_zero ℂ s)
    (𝟙 (fieldChowSituation ℂ).S) (genericPoint (fieldChowSituation ℂ).S)
    (fundamentalCycle (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0)
  have h0 : zeroDegree ℂ (𝟙 (fieldChowSituation ℂ).S) rfl
      (fundamentalChowClass (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0) =
      cycleDegree (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S)
        (genericPoint (fieldChowSituation ℂ).S)
        (fundamentalCycle (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0) := by
    exact hmk
  rw [h0]
  change (properPushforward (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S)
    (𝟙 (fieldChowSituation ℂ).S) (𝟙 (fieldChowSituation ℂ).S)
    (Category.comp_id (𝟙 (fieldChowSituation ℂ).S)) 0
    (fundamentalCycle (fieldChowSituation ℂ) (𝟙 (fieldChowSituation ℂ).S) 0)).val
    (genericPoint (fieldChowSituation ℂ).S) = 1
  rw [properPushforward_id]
  exact fundamentalCycle_apply_genericPoint (fieldChowSituation ℂ)
    (𝟙 (fieldChowSituation ℂ).S) (Stacks.WeilDeRham.schemeDeltaDimension_id_fieldChowSituation (k := ℂ))

/-- Standard cartesian square for the base change of a test-scheme morphism `h : T' ⟶ T`
along `f : X ⟶ Y` over `g : T ⟶ Y`. -/
theorem isPullback_bivariantBaseChange {X Y T T' : Scheme.{0}}
    (f : X ⟶ Y) (g : T ⟶ Y) (h : T' ⟶ T) :
    let h' : Limits.pullback f (h ≫ g) ⟶ Limits.pullback f g :=
      pullback.lift (pullback.fst f (h ≫ g)) (pullback.snd f (h ≫ g) ≫ h)
        (by rw [pullback.condition, Category.assoc])
    IsPullback (pullback.snd f (h ≫ g)) h' h (pullback.snd f g) := by
  intro h'
  have hfst : h' ≫ pullback.fst f g = pullback.fst f (h ≫ g) := pullback.lift_fst _ _ _
  have hs : IsPullback (h' ≫ pullback.fst f g) (pullback.snd f (h ≫ g)) f (h ≫ g) := by
    rw [hfst]
    exact IsPullback.of_hasPullback f (h ≫ g)
  have hp : h' ≫ pullback.snd f g = pullback.snd f (h ≫ g) ≫ h := pullback.lift_snd _ _ _
  exact (IsPullback.of_right hs hp (IsPullback.of_hasPullback f g)).flip

/-- Zero-cycle degree of a cap with a restricted bivariant class equals the zero-cycle degree
of the cap with the original class at the composite test morphism. -/
theorem zeroDegree_bivariantRestriction_cap
    {X Y Y' T : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sX]
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ sY = sX)
    (h : Y' ⟶ Y) [LocallyOfFiniteType h] (p : ℤ)
    (c : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sX sY f hf p)
    (g : T ⟶ Y') [LocallyOfFiniteType g] (k : ℤ) (hk : k - p = 0)
    [IsProper (pullback.fst (pullback.snd f h) g ≫ (pullback.fst f h ≫ sX))]
    [IsProper (pullback.fst f (g ≫ h) ≫ sX)]
    (α : chowGroup (fieldChowSituation ℂ) (g ≫ (h ≫ sY)) k) :
    zeroDegree ℂ (pullback.fst (pullback.snd f h) g ≫ (pullback.fst f h ≫ sX)) hk
      ((bivariantRestriction (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
        sX sY f hf h p (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso _) c).cap g k α) =
    zeroDegree ℂ (pullback.fst f (g ≫ h) ≫ sX) hk
      (c.cap (g ≫ h) k
        (chowGroupCongr (fieldChowSituation ℂ) (Category.assoc g h sY).symm k α)) := by
  rw [bivariantRestriction_cap]
  exact zeroDegree_chowPushforwardOfIso _ _ (pullbackLeftPullbackSndIso f h g).inv (by simp) hk _

/-- Zero-cycle degree of a cap with a transported bivariant class equals the zero-cycle degree
of the cap with the original class. -/
theorem zeroDegree_bivariantTransport_cap
    {A B W T : Scheme.{0}}
    (sA : A ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sA]
    (sB : B ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sB]
    (sW : W ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sW]
    (v : A ⟶ W) [LocallyOfFiniteType v] (hv : v ≫ sW = sA)
    (u : B ⟶ W) [LocallyOfFiniteType u] (hu : u ≫ sW = sB)
    (θ : A ≅ B) (hθ : θ.hom ≫ u = v) (p : ℤ)
    (c : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sA sW v hv p)
    (g : T ⟶ W) [LocallyOfFiniteType g] (k : ℤ) (hk : k - p = 0)
    [IsProper (pullback.fst u g ≫ sB)] [IsProper (pullback.fst v g ≫ sA)]
    (α : chowGroup (fieldChowSituation ℂ) (g ≫ sW) k) :
    zeroDegree ℂ (pullback.fst u g ≫ sB) hk
      ((bivariantTransport (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
        sA sB sW v hv u hu θ hθ p (gysinSystemOfInvertible_isNaturalUnderBaseChangeIso _) c).cap
        g k α) =
    zeroDegree ℂ (pullback.fst v g ≫ sA) hk (c.cap g k α) := by
  rw [bivariantTransport_cap]
  exact zeroDegree_chowPushforwardOfIso _ _ (transportPullbackIso v u θ hθ g).hom
    (transportPullbackIso_hom_comp_base (fieldChowSituation ℂ) sA sB sW v hv u hu θ hθ g) hk _

/-- Commuting bivariant classes have the same zero-cycle degree for both orders of iterated cap. -/
theorem zeroDegree_bivariantCommute
    {X Z₁ Z₂ T : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sX]
    (f₁ : Z₁ ⟶ X) [LocallyOfFiniteType f₁]
    (f₂ : Z₂ ⟶ X) [LocallyOfFiniteType f₂]
    (p₁ p₂ : ℤ)
    (c₁ : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      (f₁ ≫ sX) sX f₁ rfl p₁)
    (c₂ : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      (f₂ ≫ sX) sX f₂ rfl p₂)
    (hcomm : BivariantCommute (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sX f₁ f₂ p₁ p₂ c₁ c₂)
    (t : T ⟶ X) [LocallyOfFiniteType t] (k : ℤ)
    (hk1 : (k - p₂) - p₁ = 0) (hk2 : (k - p₁) - p₂ = 0)
    [IsProper (pullback.fst f₁ (pullback.fst f₂ t ≫ f₂) ≫ (f₁ ≫ sX))]
    [IsProper (pullback.fst f₂ (pullback.fst f₁ t ≫ f₁) ≫ (f₂ ≫ sX))]
    (α : chowGroup (fieldChowSituation ℂ) (t ≫ sX) k) :
    zeroDegree ℂ (pullback.fst f₁ (pullback.fst f₂ t ≫ f₂) ≫ (f₁ ≫ sX)) hk1
      (bivariantIteratedCap (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
        sX f₁ f₂ p₁ p₂ c₁ c₂ t k α) =
    zeroDegree ℂ (pullback.fst f₂ (pullback.fst f₁ t ≫ f₁) ≫ (f₂ ≫ sX)) hk2
      (bivariantIteratedCap (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
        sX f₂ f₁ p₂ p₁ c₂ c₁ t k α) := by
  have hc := hcomm t k α
  have h1 := zeroDegree_chowPushforwardOfIso
    (pullback.fst f₁ (pullback.fst f₂ t ≫ f₂) ≫ (f₁ ≫ sX))
    (pullback.fst f₂ (pullback.fst f₁ t ≫ f₁) ≫ (f₂ ≫ sX))
    (commuteComparisonHom f₁ f₂ t)
    (commuteComparisonHom_comp_structureMorphism (fieldChowSituation ℂ) sX f₁ f₂ t) hk1
    (bivariantIteratedCap (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sX f₁ f₂ p₁ p₂ c₁ c₂ t k α)
  rw [← h1, hc]
  exact zeroDegree_heq rfl hk1 hk2 (chowGroupDegreeEquiv_heq _ _ _ _)

/-- Zero-cycle degree of a bivariant class capped against a proper pushforward equals the
zero-cycle degree of capping at the pulled-back test morphism. -/
theorem zeroDegree_cap_properPushforward
    {X Y T T' : Scheme.{0}}
    (sX : X ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sX]
    (sY : Y ⟶ (fieldChowSituation ℂ).S) [LocallyOfFiniteType sY]
    (f : X ⟶ Y) [LocallyOfFiniteType f] (hf : f ≫ sY = sX) (p : ℤ)
    (c : BivariantClass (fieldChowSituation ℂ) (gysinSystemOfInvertible (fieldChowSituation ℂ))
      sX sY f hf p)
    (g : T ⟶ Y) [LocallyOfFiniteType g] (h : T' ⟶ T) [IsProper h]
    (k : ℤ) (hk : k - p = 0)
    [IsProper (pullback.fst f g ≫ sX)] [IsProper (pullback.fst f (h ≫ g) ≫ sX)]
    (α : chowGroup (fieldChowSituation ℂ) ((h ≫ g) ≫ sY) k) :
    zeroDegree ℂ (pullback.fst f g ≫ sX) hk
      (c.cap g k (properChowPushforward (fieldChowSituation ℂ) ((h ≫ g) ≫ sY) (g ≫ sY) h
        (by simp [Category.assoc]) k
        (properPushforwardFactorsThroughRationalEquivalence_of_isProper _ _ _ _ _ _) α)) =
    zeroDegree ℂ (pullback.fst f (h ≫ g) ≫ sX) hk (c.cap (h ≫ g) k α) := by
  let h' : Limits.pullback f (h ≫ g) ⟶ Limits.pullback f g :=
    pullback.lift (pullback.fst f (h ≫ g)) (pullback.snd f (h ≫ g) ≫ h)
      (by rw [pullback.condition, Category.assoc])
  have sq : IsPullback (pullback.snd f (h ≫ g)) h' h (pullback.snd f g) :=
    isPullback_bivariantBaseChange f g h
  have hfst : h' ≫ pullback.fst f g = pullback.fst f (h ≫ g) := pullback.lift_fst _ _ _
  have : IsProper h' := MorphismProperty.of_isPullback sq (P := @IsProper) inferInstance
  rw [c.cap_properPushforward g h h' sq hfst k α]
  exact zeroDegree_properChowPushforward (pullback.fst f (h ≫ g) ≫ sX) (pullback.fst f g ≫ sX)
    h' (by rw [← Category.assoc, hfst]) hk _ _

/-- The product of a closed immersion with itself over a base scheme is a closed immersion. -/
theorem isClosedImmersion_exteriorToSelfProduct
    {X W S : Scheme.{0}} (sX : X ⟶ S) (j : W ⟶ X) [IsClosedImmersion j] :
    IsClosedImmersion (pullback.lift (f := sX) (g := sX)
      (pullback.fst (j ≫ sX) (j ≫ sX) ≫ j)
      (pullback.snd (j ≫ sX) (j ≫ sX) ≫ j)
      (by rw [Category.assoc, Category.assoc, pullback.condition])) := by
  let f1 : Limits.pullback (j ≫ sX) (j ≫ sX) ⟶ Limits.pullback (j ≫ sX) sX :=
    pullback.mapSnd (j ≫ sX) sX (j ≫ sX) j rfl
  let f2 : Limits.pullback (j ≫ sX) sX ⟶ Limits.pullback sX sX :=
    (pullbackSymmetry (j ≫ sX) sX).hom ≫
      pullback.mapSnd sX sX (j ≫ sX) j rfl ≫
      (pullbackSymmetry sX sX).hom
  have : IsClosedImmersion f1 := inferInstance
  have : IsClosedImmersion f2 := inferInstance
  have hcomp : f1 ≫ f2 =
      pullback.lift (f := sX) (g := sX)
        (pullback.fst (j ≫ sX) (j ≫ sX) ≫ j)
        (pullback.snd (j ≫ sX) (j ≫ sX) ≫ j)
        (by rw [Category.assoc, Category.assoc, pullback.condition]) := by
    apply pullback.hom_ext <;> simp [f1, f2]
  rw [← hcomp]
  infer_instance

/-- Bridge from `AlgebraicGeometry.IsProjective` (explicit projective-space embedding) to
`Stacks.AlgebraicGeometry.IsProjective` over an affine base. -/
theorem stacksIsProjective_of_isProjective {X S : Scheme.{0}} [IsAffine S] (f : X ⟶ S)
    [h : AlgebraicGeometry.IsProjective f] :
    Stacks.AlgebraicGeometry.IsProjective f := by
  obtain ⟨⟨P⟩⟩ := h
  exact (Stacks.AlgebraicGeometry.isProjective_iff_isProjectiveMorphism_of_isAffine (f := f)).mpr
    ⟨P.ambientDimension, P.immersion, P.isClosedImmersion, P.immersion_toBase⟩

/-- The smooth cubic fourfold fiber `cubicFiberX b` packaged as an object of
`SmoothProjectiveScheme ℂ`. -/
noncomputable def cubicFiberSmoothProj
    (b : ComplexPoint (Over.mk
      («def.parameter_space_of_cubics».2.1.ι ≫ «def.parameter_space_of_cubics».1.hom))) :
    (SmoothProjectiveScheme ℂ).FullSubcategory :=
  have : AlgebraicGeometry.IsProjective (cubicFiberX b).hom := (cubicFiberGeometry b).2.2.2.2.1
  ⟨cubicFiberX b, ⟨(cubicFiberGeometry b).2.2.2.2.2.2.1,
    stacksIsProjective_of_isProjective (cubicFiberX b).hom⟩⟩

end HodgeAtoms
