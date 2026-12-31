module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.etale_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.separated_space_hom
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Properties
public import StacksFrontier.AlgebraicGeometry.Properties.Normal


public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
import HodgeAtoms.Nodes.Concepts.torus_fixed_stage_closed_image.etale_extension
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.EtaleLocalStructure
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Normal
import StacksFrontier.RingTheory.Valuation.Criteria
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Closed conditions on a flat scheme over an irreducible base can be checked
on the generic fibre. -/
theorem eq_univ_of_isClosed_of_generic_fibre {Y B : Scheme.{u}} [IrreducibleSpace B]
    (p : Y ⟶ B) [Flat p] {O : Set Y} (hO : IsClosed O)
    (h : ∀ z, p z = genericPoint B → z ∈ O) : O = Set.univ := by
  apply Set.eq_univ_of_forall
  intro y
  obtain ⟨z, hzy, hz⟩ := Flat.generalizingMap p (a := y) (genericPoint_specializes (p y))
  exact hO.stableUnderSpecialization hzy (h z hz)

/-- For a smooth affine family with geometrically connected fibres over a valuation
ring, the étale neighbourhood carrying the extension can be taken to cover the base. -/
theorem exists_etale_extension_over_smooth_family
    {V0 K : Type u} [CommRing V0] [IsDomain V0] [ValuationRing V0] [Field K] [Algebra V0 K]
    [IsFractionRing V0 K]
    {P : Scheme.{u}}
    (p : P ⟶ Spec (.of V0)) [IsAffineHom p] [Smooth p] [GeometricallyConnected p]
    {I : SchemePresheaf.{u}} (q : I ⟶ yoneda.obj P) (hsep : Stack.IsSeparatedHom q)
    (pi : Stack.EtalePresentation I)
    (hun : FormallyUnramified (yoneda.preimage (pi.a ≫ q)))
    (hlft : LocallyOfFiniteType (yoneda.preimage (pi.a ≫ q)))
    (e : Spec (.of V0) ⟶ P) (he : e ≫ p = 𝟙 _)
    (eps : yoneda.obj (Spec (.of V0)) ⟶ I) (heps : eps ≫ q = yoneda.map e)
    (s : yoneda.obj (pullback p (Spec.map (CommRingCat.ofHom (algebraMap V0 K)))) ⟶ I)
    (hs : s ≫ q = yoneda.map (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K)))))
    (hcomp : yoneda.map (Spec.map (CommRingCat.ofHom (algebraMap V0 K))) ≫ eps =
       yoneda.map (pullback.lift (Spec.map (CommRingCat.ofHom (algebraMap V0 K)) ≫ e)
         (𝟙 (Spec (.of K))) (by simp [he])) ≫ s) :
    ∃ (Q : Scheme.{u}) (c : Q ⟶ P) (m : yoneda.obj Q ⟶ I),
      Etale c ∧ IsIntegral Q ∧ m ≫ q = yoneda.map c ∧
      Surjective (c ≫ p) ∧
      yoneda.map (pullback.fst c (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K))))) ≫ m =
        yoneda.map (pullback.snd c (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap V0 K))))) ≫ s := by
  have : IsIntegrallyClosed V0 := Stacks.valuationRing_isIntegrallyClosed V0
  have : Stacks.AlgebraicGeometry.IsNormal (Spec (.of V0)) :=
    Stacks.AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed V0
  have : Stacks.AlgebraicGeometry.IsNormal P := Stacks.AlgebraicGeometry.isNormal_of_smooth p
  have : IsAffine P := isAffine_of_isAffineHom p
  have : GeometricallyIrreducible p :=
    Stacks.AlgebraicGeometry.geometricallyIrreducible_of_geometricallyConnected_of_smooth p
      inferInstance
  have : IrreducibleSpace P := GeometricallyIrreducible.irreducibleSpace p p.isOpenMap
  have : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  obtain ⟨Q, c, m, hc, hQ, hm, ⟨z, hz⟩, hgen⟩ :=
    exists_etale_extension_section (K := K) p q hsep pi hun hlft e he eps heps s hs hcomp
  refine ⟨Q, c, m, hc, hQ, hm, ⟨fun y => ?_⟩, hgen⟩
  have hy : y ⤳ (c ≫ p) z := by
    rw [hz]
    exact IsLocalRing.specializes_closedPoint y
  obtain ⟨w, _, hw⟩ := Flat.generalizingMap (c ≫ p) (a := z) hy
  exact ⟨w, hw⟩

end HodgeAtoms
