module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
import HodgeAtoms.Nodes.«def».normalized_blow_up.api
import HodgeAtoms.Nodes.«def».normalized_blow_up.complement_nonempty
import HodgeAtoms.Nodes.«def».normalized_blow_up.dominant
import HodgeAtoms.Nodes.«def».normalized_blow_up.generator_locus_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.geometry
import HodgeAtoms.Nodes.«def».normalized_blow_up.good_quotient_lift
import HodgeAtoms.Nodes.«def».normalized_blow_up.invertible
import HodgeAtoms.Nodes.«def».normalized_blow_up.universal_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.invariant_functions
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.geometric_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.canonical_toroidal_lifting.end_ideal_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.torification.local_toric_action.coordinate_chart.chart_restriction
import Mathlib.AlgebraicGeometry.Noetherian

/-!
# The good quotient of an equivariant normalized blow-up as a normalized blow-up of the quotient

Let `B` be a normal variety with an action of the rank-one torus and affine good quotient `p` to
`Q`, let `J` be an ideal on `Q`, and let `f : B' ⟶ B` be an equivariant normalized blow-up of the
pullback of `J`. The normalized blow-up `Q'` of `Q` along `J` is an affine good quotient of `B'`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

local notation "𝐒" => Spec (CommRingCat.of ℂ)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme ℂ)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := ℂ) (sigma := Fin 1) ψ₁
local notation "read" => Iso.inv (Scheme.ΓSpecIso (CommRingCat.of ℂ))

/-- A function on the preimage of an open of the good quotient that all translations fix is the
pullback of a function on the open. -/
theorem exists_app_eq_of_translation {B : Scheme} (b : B ⟶ Spec (CommRingCat.of ℂ)) [IsReduced B]
    [LocallyOfFiniteType b]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk b)]
    (Q : Over (Spec (CommRingCat.of ℂ))) (p : Over.mk b ⟶ Q)
    (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      act.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) p hp) {d : ℤ} (hd : d = 0)
    (T : Q.left.Opens) (m : Γ(B, p.left ⁻¹ᵁ T))
    (hm : ∀ (u : ℂˣ) (hle : p.left ⁻¹ᵁ T ≤ (translation b u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ T),
      (translation b u).hom.left.appLE _ _ hle m =
        B.presheaf.map (homOfLE le_top).op (b.appTop (read ((u ^ d : ℂˣ) : ℂ))) * m) :
    ∃ m₀ : Γ(Q.left, T), p.left.app T m₀ = m := by
  have hinv := invariant_of_gmToSplit p hp
  have hO : ∀ u : ℂˣ, p.left ⁻¹ᵁ T ≤ (translation b u).hom.left ⁻¹ᵁ p.left ⁻¹ᵁ T := fun u y hy => by
    have h1 : (translation b u).hom ≫ p = p := by
      rw [translation]
      exact translation_hom_comp_invariant 𝐆 (Over.mk b) Q p hinv _
    have h2 : ((translation b u).hom.left ≫ p.left) y = p.left y :=
      congrArg (fun g : Over.mk b ⟶ Q => g.left y) h1
    exact (congrArg (· ∈ T) h2).mpr hy
  refine exists_app_eq_of_sectionsAgree 𝐆 p hinv (affineGoodQuotient_of_gmToSplit p hp hgood hinv) m
    (sectionsAgree_of_translation b m hO fun u => ?_)
  rw [hm u (hO u), hd, zpow_zero, Units.val_one, map_one, map_one, map_one, one_mul]

/-- The normalized blow-up `Q'` of the good quotient `Q` of `B` along `J` is a good quotient of the
equivariant normalized blow-up `B'` of `B` along the pullback of `J`, and the locus in `B'` where
the pullback of an element of `J` generates is the preimage of an affine open of `Q'`. -/
theorem IsNormalizedBlowUp.exists_goodQuotient_isNormalizedBlowUp {B B' : Scheme}
    (b : B ⟶ Spec (CommRingCat.of ℂ)) [IsIntegral B] [LocallyOfFiniteType b]
    (normal : ∀ x : B, IsIntegrallyClosed (B.presheaf.stalk x))
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk b)]
    (Q : Over (Spec (CommRingCat.of ℂ))) [IsIntegral Q.left] [IsSeparated Q.hom]
    [LocallyOfFiniteType Q.hom] [QuasiCompact Q.hom] [Stacks.AlgebraicGeometry.IsNormal Q.left]
    (p : Over.mk b ⟶ Q) (hp : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
      act.smul ≫ p = snd 𝔾 (Over.mk b) ≫ p)
    (hgood : affineGoodQuotient 𝔾 (Over.mk b) Q
      (Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)) p hp) (J : Q.left.IdealSheafData)
    {f : B' ⟶ B} (hf : IsNormalizedBlowUp (J.comap p.left) f)
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))) (Over.mk (f ≫ b))]
    (hfe : IsModHom 𝐆 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b)) :
    ∃ (Q' : Over (Spec (CommRingCat.of ℂ))) (_ : IsIntegral Q'.left) (_ : IsSeparated Q'.hom)
      (_ : LocallyOfFiniteType Q'.hom) (_ : QuasiCompact Q'.hom) (p' : Over.mk (f ≫ b) ⟶ Q')
      (hp' : let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))
        act.smul ≫ p' = snd 𝔾 (Over.mk (f ≫ b)) ≫ p')
      (_ : affineGoodQuotient 𝔾 (Over.mk (f ≫ b)) Q'
        (Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))) p' hp') (rQ : Q' ⟶ Q),
      IsNormalizedBlowUp J rQ.left ∧
      p' ≫ rQ = (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ p ∧
      have : IsAffineHom p.left := hgood.1
      ∀ (T : Q.left.affineOpens), ∀ m₀ ∈ J.ideal T, ∃ D : Q'.left.Opens, IsAffineOpen D ∧
        p'.left.base ⁻¹' (D : Set Q'.left) =
          generatorLocus (J.comap p.left) f ⟨p.left ⁻¹ᵁ T.1, T.2.preimage p.left⟩
            (p.left.app T.1 m₀) := by
  have haff : IsAffineHom p.left := hgood.1
  have hsurj : Surjective p.left := hgood.2.1
  have i₁ : IsIntegral (Over.mk b).left := ‹IsIntegral B›
  obtain ⟨hB', hB'n, -⟩ := (isNormalizedBlowUp_iff _ _).mp hf
  obtain ⟨x₀, hx₀⟩ := hf.exists_notMem_support
  have hy₀ : p.left (f x₀) ∉ J.support := fun h =>
    hx₀ ((mem_support_comap p.left J (f x₀)).mpr h)
  obtain ⟨N, rN, hrN⟩ := exists_isNormalizedBlowUp Q.hom hy₀
  obtain ⟨hN, -, -⟩ := (isNormalizedBlowUp_iff _ _).mp hrN
  have hrNp : IsProper rN := hrN.isProper Q.hom
  have hfp : IsProper f := hf.isProper b
  have hfd : IsDominant f := hf.isDominant
  have hgd : IsDominant (f ≫ p.left) := inferInstance
  have hB'N : IsLocallyNoetherian B' := LocallyOfFiniteType.isLocallyNoetherian (f ≫ b)
  have hinvt : (J.comap (f ≫ p.left)).IsInvertible := by
    rw [Scheme.IdealSheafData.comap_comp]
    exact hf.isInvertible_comap
  obtain ⟨l, hl⟩ := hrN.exists_lift hB'n (f ≫ p.left) hinvt
  let Q' : Over 𝐒 := Over.mk (rN ≫ Q.hom)
  let rQ : Q' ⟶ Q := Over.homMk rN rfl
  have hlw : l ≫ rN ≫ Q.hom = f ≫ b := by
    rw [← Category.assoc, hl, Category.assoc]
    exact congrArg (f ≫ ·) (Over.w p)
  let p' : Over.mk (f ≫ b) ⟶ Q' := Over.homMk l hlw
  have hcomm : p' ≫ rQ = (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) ≫ p :=
    Over.OverMorphism.ext hl
  let act := Mod.scalarRestriction (gmHom).hom.hom (Over.mk b)
  let act' := Mod.scalarRestriction (gmHom).hom.hom (Over.mk (f ≫ b))
  have hfe' : IsModHom 𝔾 (Over.homMk f rfl : Over.mk (f ≫ b) ⟶ Over.mk b) :=
    Mod.scalarRestriction_hom (gmHom).hom.hom _ _ _
  have i₂ : Stacks.AlgebraicGeometry.IsNormal (Over.mk b).left := ⟨fun _ => inferInstance, normal⟩
  have i₃ : LocallyOfFiniteType (Over.mk b).hom := ‹LocallyOfFiniteType b›
  obtain ⟨hp', hgood'⟩ := affineGoodQuotient_of_normalizedBlowUp_lift ℂ (Over.mk b) Q
    (Over.mk (f ≫ b)) Q' p hp hgood (Over.homMk f rfl) J hf rQ hrN p' hcomm
  refine ⟨Q', hN, inferInstanceAs (IsSeparated (rN ≫ Q.hom)),
    inferInstanceAs (LocallyOfFiniteType (rN ≫ Q.hom)), inferInstanceAs (QuasiCompact (rN ≫ Q.hom)),
    p', hp', hgood', rQ, hrN, hcomm, fun T m₀ hm₀ => ?_⟩
  obtain ⟨D, hD, hDe⟩ := hrN.exists_isAffineOpen_generatorLocus T hm₀
  have h1 : p.left.appLE T.1 (p.left ⁻¹ᵁ T.1) le_rfl = p.left.app T.1 := Scheme.Hom.appLE_eq_app _
  have h2 := generatorLocus_lift_preimage p.left hsurj.surj f hf rN hrN l hl T m₀ hm₀
  rw [h1] at h2
  exact ⟨D, hD, (congrArg (l.base ⁻¹' ·) hDe).trans h2⟩

end HodgeAtoms
