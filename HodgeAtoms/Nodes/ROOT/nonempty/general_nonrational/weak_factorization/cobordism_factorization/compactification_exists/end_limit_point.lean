module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.toroidal_dictionary.realization_unique_local_package.chart_comparison
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import StacksFrontier.AlgebraicGeometry.Morphisms.Open.OverField
import TauCeti.AlgebraicGeometry.Pullback.Carrier

/-!
# Points whose limit lies in an invariant open
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj

namespace HodgeAtoms

universe u

variable {K : Type u} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)

/-- Let `j : G ⟶ A` have dense range and let `T` be a scheme over a field. A nonempty open of
`A × T` meets the image of `G × T`. -/
private theorem exists_whiskerRight_mem {G A : Over 𝐒} (j : G ⟶ A) (hj : DenseRange j.left)
    (T : Over 𝐒) [UniversallyOpen T.hom] (O : (A ⊗ T).left.Opens)
    (hO : (O : Set (A ⊗ T).left).Nonempty) :
    ∃ w : (G ⊗ T).left, (j ▷ T).left w ∈ O := by
  have hsq := (isPullback_whiskerRight_fst j T).map (Over.forget 𝐒)
  have hopen : IsOpenMap (fst A T).left := by
    have h : (fst A T).left = Limits.pullback.fst A.hom T.hom := rfl
    rw [h]
    exact (Limits.pullback.fst A.hom T.hom).isOpenMap
  obtain ⟨_, ⟨o, hoO, rfl⟩, g, hg⟩ :=
    hj.inter_open_nonempty _ (hopen _ O.isOpen) (hO.image _)
  have hr := Scheme.Pullback.range_fst_of_isPullback hsq
  have ho : o ∈ Set.range ((Over.forget 𝐒).map (j ▷ T)) := by
    rw [hr]
    exact ⟨g, hg⟩
  obtain ⟨w, hw⟩ := ho
  exact ⟨w, hw ▸ hoO⟩

/-- Let a group `G` act on a scheme `Z` over a field and let `D` be an invariant open of `Z`. Let
`j : G ⟶ A` have dense range and let `z : 1 ⟶ A` be a point. If the orbit map of a morphism
`f : T ⟶ Z` extends along `j` to `A × T`, and the restriction of the extension to `z` maps to `D`,
then `f` maps to `D`. -/
theorem range_subset_of_limit_subset {G A Z T : Over 𝐒} [GrpObj G] [ModObj G Z]
    (D : Z.left.Opens)
    (hD : (ModObj.smul (M := G) (X := Z)).left ⁻¹ᵁ D ≤ (snd G Z).left ⁻¹ᵁ D)
    (j : G ⟶ A) (hj : DenseRange j.left) (z : 𝟙_ (Over 𝐒) ⟶ A) (f : T ⟶ Z) (F : A ⊗ T ⟶ Z)
    (hF : j ▷ T ≫ F = G ◁ f ≫ ModObj.smul (M := G) (X := Z))
    (hlim : Set.range (((λ_ T).inv ≫ z ▷ T) ≫ F).left ⊆ (D : Set Z.left)) :
    Set.range f.left ⊆ (D : Set Z.left) := by
  rintro _ ⟨t, rfl⟩
  let T' : Over 𝐒 := Over.mk (T.left.fromSpecResidueField t ≫ T.hom)
  let σ : T' ⟶ T := Over.homMk (T.left.fromSpecResidueField t) rfl
  have hσ : ∀ s : T'.left, σ.left s = t := fun s => T.left.fromSpecResidueField_apply t s
  have : Nonempty T'.left := inferInstanceAs (Nonempty (Spec (T.left.residueField t)))
  have : UniversallyOpen T'.hom := Stacks.AlgebraicGeometry.universallyOpen_of_field K _
  have hz : ((λ_ T').inv ≫ z ▷ T') ≫ A ◁ σ ≫ F = σ ≫ ((λ_ T).inv ≫ z ▷ T) ≫ F := by
    rw [Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc, Category.assoc]
  obtain ⟨s⟩ := ‹Nonempty T'.left›
  have hne : (((A ◁ σ ≫ F).left ⁻¹ᵁ D : (A ⊗ T').left.Opens) : Set (A ⊗ T').left).Nonempty := by
    refine ⟨((λ_ T').inv ≫ z ▷ T').left s, ?_⟩
    have h := congrArg (fun h : T' ⟶ Z => h.left s) hz
    have h2 : (A ◁ σ ≫ F).left (((λ_ T').inv ≫ z ▷ T').left s) =
        (((λ_ T).inv ≫ z ▷ T) ≫ F).left (σ.left s) := h
    exact (congrArg (· ∈ D) h2).mpr (hlim ⟨_, rfl⟩)
  obtain ⟨w, hw⟩ := exists_whiskerRight_mem j hj T' _ hne
  have hsm : j ▷ T' ≫ A ◁ σ ≫ F = G ◁ (σ ≫ f) ≫ ModObj.smul (M := G) (X := Z) := by
    rw [← whisker_exchange_assoc, hF, whiskerLeft_comp, Category.assoc]
  have hw' : (G ◁ (σ ≫ f)).left w ∈ (ModObj.smul (M := G) (X := Z)).left ⁻¹ᵁ D := by
    have h : (A ◁ σ ≫ F).left ((j ▷ T').left w) =
        (ModObj.smul (M := G) (X := Z)).left ((G ◁ (σ ≫ f)).left w) :=
      congrArg (fun h : G ⊗ T' ⟶ Z => h.left w) hsm
    exact (congrArg (· ∈ D) h).mp hw
  have hs : (snd G Z).left ((G ◁ (σ ≫ f)).left w) = f.left (σ.left ((snd G T').left w)) :=
    congrArg (fun h : G ⊗ T' ⟶ Z => h.left w) (whiskerLeft_snd G (σ ≫ f))
  have h := hD hw'
  rw [← hσ ((snd G T').left w), ← hs]
  exact h

end HodgeAtoms
