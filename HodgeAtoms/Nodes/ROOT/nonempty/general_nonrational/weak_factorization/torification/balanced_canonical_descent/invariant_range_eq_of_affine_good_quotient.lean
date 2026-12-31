module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.quotients.invariant_functions.api

/-!
# Range of the invariant-function inclusion for an affine good quotient

For an affine good quotient, the comparison `O_Q -> (pi_* O_W)^G` is an isomorphism and
factors the pullback map `O_Q -> pi_* O_W` through the invariant-function inclusion.
Hence that inclusion and the pullback agree on ranges of sections over every open of `Q`.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

universe u

/-- For an affine good quotient `pi`, the range on sections over any open `U` of the
invariant-function inclusion equals the range of `pi` on sections over `U`. -/
@[blueprint "invariant_range_eq_of_affine_good_quotient"]
theorem invariantRange_eq_of_affineGoodQuotient
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {W Q : Scheme.{u}} (w : W ⟶ S) (q : Q ⟶ S)
    (act : ModObj G (Over.mk w)) (pi : Over.mk w ⟶ Over.mk q)
    (invariant : letI := act; γ[G, Over.mk w] ≫ pi = snd G (Over.mk w) ≫ pi)
    (hgood : affineGoodQuotient G (Over.mk w) (Over.mk q) act pi invariant) :
    ∀ U : Q.Opens,
      Set.range ((invariantFunctions w q act pi invariant).2.2.1.hom.app (op U)) =
        Set.range (pi.left.app U) := by
  set F := invariantFunctions w q act pi invariant with hFdef
  -- Third conjunct of `affineGoodQuotient` is now `IsIso` of the shared comparison.
  haveI : IsIso F.2.1 := hgood.2.2
  have hfact : F.2.1 ≫ F.2.2.1 =
      ((ObjectProperty.homMk pi.left.c) :
        Q.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf) :=
    F.2.2.2.1
  intro U
  have hfactU : ∀ t : Γ(Q, U),
      F.2.2.1.hom.app (op U) (F.2.1.hom.app (op U) t) = pi.left.app U t := by
    intro t
    have h : ((F.2.1 ≫ F.2.2.1).hom.app (op U)) t =
        ((ObjectProperty.homMk pi.left.c :
          Q.sheaf ⟶
            (TopCat.Sheaf.pushforward CommRingCat pi.left.base).obj W.sheaf).hom.app
              (op U)) t := by
      rw [hfact]
    rw [TopCat.Sheaf.comp_app] at h
    simp only [CommRingCat.comp_apply] at h
    exact h
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    have hcc : F.2.1.hom.app (op U)
        ((inv F.2.1).hom.app (op U) u) = u := by
      have h1 : ((inv F.2.1).hom.app (op U)) ≫ (F.2.1.hom.app (op U)) = 𝟙 _ := by
        simpa using (CategoryTheory.Iso.inv_hom_id_app (asIso F.2.1) (op U))
      have h2 : (((inv F.2.1).hom.app (op U)) ≫ (F.2.1.hom.app (op U))).hom
          u = u := by
        rw [h1]
        rfl
      exact h2
    refine ⟨(inv F.2.1).hom.app (op U) u, ?_⟩
    rw [← hfactU]
    exact congrArg (F.2.2.1.hom.app (op U)) hcc
  · rintro ⟨t, rfl⟩
    exact ⟨F.2.1.hom.app (op U) t, hfactU t⟩

end HodgeAtoms
