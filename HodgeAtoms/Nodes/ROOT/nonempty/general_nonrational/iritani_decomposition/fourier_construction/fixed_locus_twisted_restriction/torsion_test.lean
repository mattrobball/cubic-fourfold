module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.torsion_dense
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.scheme_fixed_locus.fixed_point_functor
import HodgeAtoms.Nodes.«def».chow.good_pair_quotient_smooth
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Pullback.Carrier

public section
open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.SplitTorus
open MonoidalCategory CartesianMonoidalCategory
open scoped MonObj
namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => Grp.X (groupScheme ℂ (ULift.{0} (Fin 1)))

/-- The constant torsion sections over a universally open complex base
have dense union of images in the torus product. -/
theorem bigJFixed_torsion_product (U : Over S) [UniversallyOpen U.hom]
    (π : U ⟶ Over.mk (𝟙 S)) :
    Dense (⋃ g : {g : Over.mk (𝟙 S) ⟶ T // IsOfFinOrder g},
      Set.range (CartesianMonoidalCategory.lift (π ≫ g.val) (𝟙 U)).left) := by
  have pi : π.left = U.hom := by simpa using Over.w π
  have b : IsPullback (fst T U).left (snd T U).left (T).hom U.hom :=
    IsPullback.of_hasPullback _ _
  have : UniversallyOpen (fst T U).left :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen) b.flip inferInstance
  apply (bigJFixed_torsion_dense.preimage (fst T U).left.isOpenMap).mono
  intro x hx
  obtain ⟨g,hg,eq⟩ := hx
  refine Set.mem_iUnion.mpr ⟨⟨g,hg⟩,?_⟩
  let r := CartesianMonoidalCategory.lift (π ≫ g) (𝟙 U)
  have f : r.left ≫ (fst T U).left = U.hom ≫ g.left := by
    rw [← pi]
    exact congrArg Over.Hom.left (CartesianMonoidalCategory.lift_fst _ _)
  have l : r.left ≫ (snd T U).left = 𝟙 _ :=
    congrArg Over.Hom.left (CartesianMonoidalCategory.lift_snd _ _)
  have gg : g.left ≫ (T).hom = 𝟙 S := Over.w g
  have out : IsPullback (r.left ≫ (snd T U).left) U.hom U.hom (g.left ≫ (T).hom) := by
    rw [l,gg]; exact IsPullback.of_horiz_isIso ⟨by simp⟩
  have pb := out.of_right f b.flip
  change x ∈ Set.range r.left
  rw [Scheme.Pullback.range_fst_of_isPullback pb]
  exact ⟨_,eq⟩

/-- On a reduced universally open complex source, being fixed by all
constant torsion sections implies the scheme-theoretic fixed-point
condition for a separated target. -/
theorem bigJFixed_torsion_test (U Y : Over S) [UniversallyOpen U.hom] [IsReduced U.left]
    [IsSeparated Y.hom] [ModObj T Y] (π : U ⟶ Over.mk (𝟙 S)) (m : U ⟶ Y)
    (h : ∀ g : Over.mk (𝟙 S) ⟶ T, IsOfFinOrder g → (π ≫ g) • m = m) :
    m ∈ (fixedPointFunctor T Y).obj (op U) := by
  let a := MonoidalCategory.whiskerLeft T m ≫ ModObj.smul (M := T) (X := Y)
  let b := snd T U ≫ m
  change a = b
  have : SmoothOfRelativeDimension 1 (T).hom := Stack.splitTorusGroup_smoothOfRelativeDimension 1
  have : Smooth (T).hom := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (snd T U).left := inferInstanceAs (Smooth (pullback.snd (T).hom U.hom))
  have : IsReduced (T ⊗ U).left := (snd T U).left.isReduced_of_smooth
  apply Over.OverMorphism.ext
  apply ext_of_dense_iUnion_range_of_isSeparated Y.hom ((Over.w a).trans (Over.w b).symm)
    (fun g : {g : Over.mk (𝟙 S) ⟶ T // IsOfFinOrder g} =>
      (CartesianMonoidalCategory.lift (π ≫ g.val) (𝟙 U)).left) (bigJFixed_torsion_product U π)
  intro g
  apply congrArg Over.Hom.left (show CartesianMonoidalCategory.lift (π ≫ g.val) (𝟙 U) ≫ a =
    CartesianMonoidalCategory.lift (π ≫ g.val) (𝟙 U) ≫ b from ?_)
  unfold a b
  rw [← Category.assoc,CartesianMonoidalCategory.lift_whiskerLeft,Category.id_comp,
    ← Category.assoc _ (snd T U),CartesianMonoidalCategory.lift_snd,Category.id_comp]
  exact h g.val g.property

end HodgeAtoms
