module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Scheme.Points
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.api
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.glued_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.affine_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.luna_fundamental_lemma.saturated_restriction.restrict_action

/-!
# The good quotient of an affine invariant morphism

A scheme of finite type over a field with an action of the multiplicative group and an invariant
affine morphism to a separated scheme has an affine good quotient, glued from the quotients of the
preimages of the affine opens of the target.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

universe u

namespace HodgeAtoms

/-- An affine good quotient is an epimorphism of schemes. -/
theorem epi_left_of_goodQuotient {S : Scheme.{u}} (G Y Q : Over S) [GrpObj G]
    (act : ModObj G Y) (q : Y ⟶ Q) (hq : act.smul ≫ q = snd G Y ≫ q)
    (hgood : affineGoodQuotient G Y Q act q hq) : Epi q.left := by
  let := act
  have := hgood.2.1
  exact epi_of_surjective_of_injective_app q.left fun O =>
    (affineGoodQuotient_sectionwise G Y Q q (congrArg Over.Hom.left hq) hgood O).1

/-- Let the multiplicative group over a field act on a scheme `V` locally of finite type, and let
`ω : V ⟶ T` be an invariant affine morphism to a separated scheme. Then `V` has an affine good
quotient `N`, locally of finite type, and `ω` factors through it. -/
theorem exists_affineGoodQuotient_of_isAffineHom (K : Type u) [Field K]
    (V T : Over (Spec (CommRingCat.of K))) [LocallyOfFiniteType V.hom] [IsSeparated T.hom]
    [ModObj (multiplicativeGroupScheme K).X V] (ω : V ⟶ T) [IsAffineHom ω.left]
    (hω : γ[(multiplicativeGroupScheme K).X, V] ≫ ω = snd (multiplicativeGroupScheme K).X V ≫ ω) :
    ∃ (N : Over (Spec (CommRingCat.of K))) (p : V ⟶ N)
      (hp : γ[(multiplicativeGroupScheme K).X, V] ≫ p = snd (multiplicativeGroupScheme K).X V ≫ p)
      (r : N ⟶ T), affineGoodQuotient (multiplicativeGroupScheme K).X V N inferInstance p hp ∧
        p ≫ r = ω ∧ LocallyOfFiniteType N.hom := by
  let U : T.left.affineOpens → V.left.Opens := fun A => ω.left ⁻¹ᵁ A.1
  have h1 := fun A : T.left.affineOpens =>
    modObjRestrict_openPreimage (multiplicativeGroupScheme K).X V T inferInstance ω hω A.1
  choose act iY iT ω' hω' hiY hiT hmod hcomp hleft hsm using h1
  have hUaff : ∀ A, IsAffine (Over.mk ((U A).ι ≫ V.hom)).left := fun A => A.2.preimage ω.left
  have hUft : ∀ A, LocallyOfFiniteType (Over.mk ((U A).ι ≫ V.hom)).hom := fun A =>
    inferInstanceAs (LocallyOfFiniteType ((U A).ι ≫ V.hom))
  have h2 := fun A : T.left.affineOpens =>
    let := act A
    exists_affineGoodQuotient_of_isAffine K (Over.mk ((U A).ι ≫ V.hom))
  choose N q hq hNaff hNft _ hgood using h2
  have hTaff : ∀ A : T.left.affineOpens, IsAffine (Over.mk (A.1.ι ≫ T.hom)).left := fun A => A.2
  have hq' : ∀ A, (act A).smul ≫ q A =
      snd (multiplicativeGroupScheme K).X (Over.mk ((U A).ι ≫ V.hom)) ≫ q A := fun A =>
    Over.OverMorphism.ext (hq A)
  have h3 := fun A : T.left.affineOpens =>
    exists_factor_of_isAffine (multiplicativeGroupScheme K).X _ (N A) (Over.mk (A.1.ι ≫ T.hom))
      (act A) (q A) (hq' A) (hgood A) (ω' A) (hω' A)
  choose t ht using h3
  have hqι : ∀ A, (q A).left ≫ t A ≫ A.1.ι = (U A).ι ≫ ω.left := fun A => by
    rw [← Category.assoc, ht, hleft]
    exact morphismRestrict_ι ω.left A.1
  have hepi : ∀ A, Epi (q A).left := fun A =>
    epi_left_of_goodQuotient _ _ _ (act A) (q A) (hq' A) (hgood A)
  have hover : ∀ A, (t A ≫ A.1.ι) ≫ T.hom = (N A).hom := fun A => by
    have := hepi A
    rw [← cancel_epi (q A).left, ← Category.assoc, hqι, Category.assoc, Over.w, Over.w]
    rfl
  have hιaff : ∀ A : T.left.affineOpens, IsAffineHom A.1.ι := fun A => by
    have : IsAffine A.1.toScheme := A.2
    have : IsAffineHom (A.1.ι ≫ T.hom) := inferInstance
    exact IsAffineHom.of_comp A.1.ι T.hom
  obtain ⟨Y, p, hp, r, jN, hgoodY, hpr, -, hjN, hpb, hcov⟩ :=
    exists_affineGoodQuotient_of_openCover (multiplicativeGroupScheme K).X V U
      (fun z => by
        obtain ⟨A, hA, hz, -⟩ := exists_isAffineOpen_mem_and_subset
          (show ω.left z ∈ (⊤ : T.left.Opens) from trivial)
        exact ⟨⟨A, hA⟩, hz⟩)
      act
      (fun A => by
        have h4 : iY A = Over.homMk (U A).ι rfl := Over.OverMorphism.ext (hiY A)
        exact h4 ▸ hmod A)
      N q hq' hgood
      (fun A B => by
        refine ⟨t A ⁻¹ᵁ (A.1.ι ⁻¹ᵁ B.1), ?_, ?_⟩
        · have := hιaff A
          have : IsAffineHom (t A) := isAffineHom_of_isAffine _
          exact (B.2.preimage A.1.ι).preimage (t A)
        · change ((q A).left ≫ t A ≫ A.1.ι) ⁻¹ᵁ B.1 = _
          rw [hqι]
          rfl)
      T ω (fun A => Over.homMk (t A ≫ A.1.ι) (hover A))
      (fun A => Over.OverMorphism.ext (hqι A))
  refine ⟨Y, p, hp, r, hgoodY, hpr, ?_⟩
  let 𝒰 : Y.left.OpenCover := Scheme.Cover.mkOfCovers T.left.affineOpens (fun i => (N i).left)
    (fun i => (jN i).left) hcov (fun _ => inferInstance)
  have : IsZariskiLocalAtSource @LocallyOfFiniteType.{u} :=
    HasRingHomProperty.instIsZariskiLocalAtSource (P := @LocallyOfFiniteType.{u})
  refine IsZariskiLocalAtSource.of_openCover (P := @LocallyOfFiniteType) 𝒰 fun A => ?_
  change LocallyOfFiniteType ((jN A).left ≫ Y.hom)
  rw [Over.w]
  exact hNft A

end HodgeAtoms
