module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.relative_git_chamber_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.trivial_torsor_quotient
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.compactification_exists.unit_point

public section

open AlgebraicGeometry CategoryTheory
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

/-- Let `p : P ⟶ D` be invariant under the rank-one torus, with a section on which an invertible
function `w` of weight one is `1`. If a point of `P` is determined by its image in `D` and the
value of `w`, then `p` is an affine good quotient. -/
@[blueprint "good_quotient_of_unit_coordinate"]
theorem affineGoodQuotient_of_weight_one_unit {P D : Over 𝐒} [ModObj 𝐆 P] (p : P ⟶ D)
    (hp : γ[𝐆, P] ≫ p = snd 𝐆 P ≫ p) (s : D ⟶ P) (hs : s ≫ p = 𝟙 D) (w : Γ(P.left, ⊤)ˣ)
    (hw : (γ[𝐆, P]).left.appTop (w : Γ(P.left, ⊤)) =
      (fst 𝐆 P).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) *
        (snd 𝐆 P).left.appTop (w : Γ(P.left, ⊤)))
    (hsw : s.left.appTop (w : Γ(P.left, ⊤)) = 1)
    (hinj : ∀ (T : Over 𝐒) (a b : T ⟶ P), a ≫ p = b ≫ p →
      a.left.appTop (w : Γ(P.left, ⊤)) = b.left.appTop (w : Γ(P.left, ⊤)) → a = b) :
    affineGoodQuotient 𝐆 P D inferInstance p hp := by
  obtain ⟨haff, Φ, hΦnat, hΦχ, hΦsurj⟩ := exists_unitPoint (K := K)
  have hcomp : ∀ {A B C : Over 𝐒} (f : A ⟶ B) (g : B ⟶ C) (t : Γ(C.left, ⊤)),
      (f ≫ g).left.appTop t = f.left.appTop (g.left.appTop t) := by
    intro A B C f g t
    rw [Over.comp_left, Scheme.Hom.comp_appTop]
    rfl
  have huniq : ∀ (T : Over 𝐒) {a b : T ⟶ 𝐆},
      a.left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) =
        b.left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) → a = b := by
    intro T a b h
    obtain ⟨wa, rfl⟩ := hΦsurj T a
    obtain ⟨wb, rfl⟩ := hΦsurj T b
    exact congrArg _ (Units.ext ((hΦχ T wa).symm.trans (h.trans (hΦχ T wb))))
  let θ : 𝐆 ⊗ D ⟶ P := (𝐆 ◁ s) ≫ γ[𝐆, P]
  let ζ : P ⟶ 𝐆 ⊗ D := lift (Φ P w) p
  have hθp : θ ≫ p = snd 𝐆 D := by
    change ((𝐆 ◁ s) ≫ γ[𝐆, P]) ≫ p = _
    rw [Category.assoc, hp, whiskerLeft_snd_assoc, hs, Category.comp_id]
  have hθw : θ.left.appTop (w : Γ(P.left, ⊤)) =
      (fst 𝐆 D).left.appTop (rankOneTorusCharacterOnOpen (𝟙 𝐆.left) ⊤ 1) := by
    refine (hcomp (𝐆 ◁ s) (γ[𝐆, P]) _).trans ?_
    refine (congrArg _ hw).trans ((map_mul _ _ _).trans ?_)
    rw [← hcomp, ← hcomp, whiskerLeft_fst, whiskerLeft_snd, hcomp (snd 𝐆 D) s, hsw, map_one,
      mul_one]
  refine affineGoodQuotient_of_trivialTorsor 𝐆 P D p hp s hs ⟨ζ, ?_, ?_⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · refine huniq _ ?_
      have h1 : (θ ≫ ζ) ≫ fst 𝐆 D = θ ≫ Φ P w := by rw [Category.assoc, lift_fst]
      have h2 : ((𝐆 ◁ s) ≫ γ[𝐆, P]) ≫ ζ = θ ≫ ζ := rfl
      rw [h2, h1, Category.id_comp, hcomp, hΦχ, hθw]
    · have h1 : (θ ≫ ζ) ≫ snd 𝐆 D = θ ≫ p := by rw [Category.assoc, lift_snd]
      exact h1.trans (hθp.trans (Category.id_comp _).symm)
  · refine hinj _ _ _ ?_ ?_
    · have h1 : (ζ ≫ θ) ≫ p = ζ ≫ snd 𝐆 D := by rw [Category.assoc, hθp]
      exact h1.trans ((lift_snd _ _).trans (Category.id_comp _).symm)
    · refine (hcomp ζ θ _).trans ((congrArg _ hθw).trans ?_)
      rw [← hcomp, lift_fst, hΦχ]
      exact (ConcreteCategory.congr_hom (Scheme.Hom.id_appTop (X := P.left)) _).symm

end HodgeAtoms
