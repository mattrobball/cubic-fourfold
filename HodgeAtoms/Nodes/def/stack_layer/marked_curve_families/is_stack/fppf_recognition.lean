module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_family.genus_zero
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.alg_space_fppf_descent
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_local_models
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.genus_zero

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits Opposite
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v

/-- Recognize a marked prestable curve of genus zero from its fppf-local marked models. -/
@[blueprint "marked_curve_family_fppf_recognition"]
theorem markedCurveFamily_fppfRecognition {n : ℕ} {T : Scheme.{u}} {ι : Type v}
    {U : ι → Scheme.{u}} (f : ∀ i, U i ⟶ T)
    (hcover : Sieve.ofArrows U f ∈ Scheme.fppfTopology T)
    (X : SchemePresheaf.{u}) (hX : Presheaf.IsSheaf Scheme.fppfTopology X)
    (π : X ⟶ yoneda.obj T) (s : Fin n → (yoneda.obj T ⟶ X))
    (hs : ∀ j, s j ≫ π = 𝟙 _) (F : ∀ i, MarkedCurveFamily (U i) n)
    (hgenus : ∀ i, (F i).GenusZero)
    (a : ∀ i, (F i).space.left.obj ⟶ X)
    (ha : ∀ i, IsPullback (a i) (F i).space.hom.hom π (yoneda.map (f i)))
    (ha_marking : ∀ i j, ((F i).marking j).hom ≫ a i = yoneda.map (f i) ≫ s j) :
    ∃ (G : MarkedCurveFamily T n) (_ : G.GenusZero)
      (e : X ≅ G.space.left.obj),
      e.hom ≫ G.space.hom.hom = π ∧ ∀ j, s j ≫ e.hom = (G.marking j).hom := by
  obtain hAlg := isAlgebraicSpace_of_fppf_pullbacks f hcover X hX π (fun i =>
    TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_iso (ha i).isoPullback
      (F i).space.left.property)
  obtain hEt := markedCurveFamilyFppfRecognitionEtaleLocalModels f hcover X hX hAlg π s hs F a ha
    ha_marking
  obtain hGen := markedCurveFamily_fppfRecognition_genusZero f hcover X π s F hgenus a ha
  refine ⟨{ space := Over.mk (ObjectProperty.homMk
              (X := (⟨X, hAlg⟩ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u}))
              (Y := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T) π),
            marking := fun j => ObjectProperty.homMk
              (X := TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj T)
              (Y := (⟨X, hAlg⟩ : TauCeti.AlgebraicGeometry.Spaces.AlgSpace.{u})) (s j),
            marking_comp_hom := fun j => ?_,
            etaleLocally := hEt }, ?_, Iso.refl X, ?_, ?_⟩
  · ext1
    exact hs j
  · intro V g hg P e he hm
    exact hGen V g hg P e he hm
  · exact Category.id_comp π
  · intro j
    exact Category.comp_id (s j)

end HodgeAtoms.Stack
