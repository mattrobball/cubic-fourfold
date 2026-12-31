module

public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.affine_good_quotient.of_sectionwise
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.semi_invariant
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.no_limit_quotient.torus_comparison

/-!
# Good quotients for the split torus and for the multiplicative group

An affine surjective morphism that is invariant under the rank-one split torus and identifies the
functions on its target with the invariant functions is a good quotient for the multiplicative
group.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open TauCeti.DiagonalizableGroup
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

variable {K : Type} [Field K]

local notation "𝐒" => Spec (CommRingCat.of K)
local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))
local notation "𝔾" => Grp.X (multiplicativeGroupScheme K)
local notation "ψ₁" => MulEquiv.toMonoidHom (AddEquiv.toMultiplicative (AddEquiv.trans
  (LinearEquiv.toAddEquiv (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 1)))
  (AddEquiv.piUnique (fun _ : Fin 1 => ℤ))))
local notation "gmHom" => TauCeti.SplitTorus.cocharacterGroupSchemeMap (R := K) (sigma := Fin 1) ψ₁

/-- If an affine surjective morphism is invariant under the rank-one split torus and identifies the
functions on its target with the invariant functions, then it is a good quotient for the
multiplicative group acting through the split torus. -/
theorem affineGoodQuotient_gm_of_sections {X Q : Over (Spec (CommRingCat.of K))}
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) X] (q : X ⟶ Q)
    (hinv : γ[𝐆, X] ≫ q = snd 𝐆 X ≫ q) (haff : IsAffineHom q.left)
    (hsurj : Function.Surjective q.left)
    (hsec : ∀ (O : Q.left.Opens), Function.Injective (q.left.app O) ∧
      ∀ (s : Γ(X.left, q.left ⁻¹ᵁ O)), SectionsAgree (γ[𝐆, X]).left (snd 𝐆 X).left s →
        ∃ t : Γ(Q.left, O), (q.left.app O) t = s) :
    ∃ hq : (Mod.scalarRestriction (gmHom).hom.hom X).smul ≫ q = snd 𝔾 X ≫ q,
      affineGoodQuotient 𝔾 X Q (Mod.scalarRestriction (gmHom).hom.hom X) q hq := by
  let φ : 𝔾 ⟶ 𝐆 := (gmHom).hom.hom
  let act := Mod.scalarRestriction φ X
  have hsm : act.smul = φ ▷ X ≫ γ[𝐆, X] := rfl
  have hq : act.smul ≫ q = snd 𝔾 X ≫ q := by
    rw [hsm, Category.assoc, hinv, whiskerRight_snd_assoc]
  have hφ : IsIso φ := by
    have hiso := isIso_gmToSplit K
    have h2 : IsIso ((Grp.forget (Over 𝐒)).map (gmHom)) := inferInstance
    exact h2
  refine ⟨hq, affineGoodQuotient_of_sectionwise 𝔾 X Q q (congrArg Over.Hom.left hq) haff ⟨hsurj⟩
    fun O => ⟨(hsec O).1, fun s hs => (hsec O).2 s ?_⟩⟩
  have h1 : SectionsAgree act.smul.left (snd 𝔾 X).left s := by
    rw [sectionsAgree_iff]
    intro A ha hb
    have h2 := congrArg ((𝔾 ⊗ X).left.presheaf.map (homOfLE ha).op) hs
    refine Eq.trans ?_ (h2.trans ?_)
    · exact ConcreteCategory.comp_apply (act.smul.left.app (q.left ⁻¹ᵁ O))
        ((𝔾 ⊗ X).left.presheaf.map (homOfLE ha).op) s
    · exact (ConcreteCategory.comp_apply _ _ _).symm.trans
        (ConcreteCategory.congr_hom (Scheme.Hom.appLE_map _ _ _) s)
  refine h1.precomp (inv φ ▷ X).left ?_ ?_
  · have h3 : γ[𝐆, X] = inv φ ▷ X ≫ act.smul := by
      rw [hsm, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, IsIso.inv_hom_id,
        MonoidalCategory.id_whiskerRight, Category.id_comp]
    exact congrArg Over.Hom.left h3
  · exact congrArg Over.Hom.left (whiskerRight_snd (inv φ) X).symm

end HodgeAtoms
