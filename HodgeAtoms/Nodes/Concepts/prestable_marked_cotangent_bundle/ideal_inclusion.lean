module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_conormal
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.split_difference
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.split_etale_ideal.split_etale_chart_data

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Scheme.Modules
open scoped MonoidalCategory
open HodgeAtoms.Nodes.«def».c.square_zero_thickening

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- Recover the ideal summand of the split algebra as a sheaf map, with its
normalization on every associated global section. -/
theorem markedSplitIdealInclusion (R : CommRingCat.{u}) (N : ModuleCat.{u} R) :
    letI : Module (MulOpposite R) N :=
      Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
    letI : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
    let A := CommRingCat.of (TrivSqZeroExt R N)
    let k := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom)
    let r := Spec.map (CommRingCat.ofHom (TrivSqZeroExt.inlHom R N))
    let J := (Scheme.Modules.pullback k).obj k.ker.sheaf
    IsSquareZeroThickening k ∧ k ≫ r = 𝟙 _ ∧
    ∃ (β : J ≅ tilde N) (e : J ≅ (pushforward r).obj k.ker.sheaf),
      (∀ (U : (Spec R).Opens) (s : Γ(J, U)) (h : k ⁻¹ᵁ (r ⁻¹ᵁ U) ≤ U),
        ((pullbackPushforwardAdjunction k).unit.app k.ker.sheaf).app (r ⁻¹ᵁ U)
          (e.hom.app U s) = J.val.map (homOfLE h).op s) ∧
      ∀ x : N, (Scheme.ΓSpecIso A).hom
        ((β.inv ≫ e.hom ≫ (pushforward r).map k.ker.sheafι).app ⊤ (tilde.toOpen N ⊤ x)) =
          TrivSqZeroExt.inr x := by
  intro A k r J
  let : Module (MulOpposite R) N :=
    Module.compHom N (RingEquiv.toOpposite R).symm.toRingHom
  let : IsCentralScalar R N := ⟨fun _ _ => rfl⟩
  have hk := splitEtale_isSquareZero R (Spec R) (Iso.refl _) N
  change HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening (𝟙 _ ≫ k) at hk
  rw [Category.id_comp] at hk
  have hr : k ≫ r = 𝟙 _ := by
    dsimp only [k, r]
    rw [← Spec.map_comp]
    have hbase : CommRingCat.ofHom (TrivSqZeroExt.inlHom R N) ≫
      CommRingCat.ofHom (TrivSqZeroExt.fstHom R R N).toRingHom = 𝟙 R := by
        ext x
        rfl
    rw [hbase]
    exact Spec.map_id R
  obtain ⟨β, hβ⟩ := markedSplitConormalIso R N
  obtain ⟨e, he⟩ := splitThickeningDifference k r hk hr
  refine ⟨hk, hr, β, e, he, fun x => ?_⟩
  obtain ⟨s, hs, h⟩ := hβ x
  let η := (pullbackPushforwardAdjunction k).unit.app k.ker.sheaf
  have : IsIso (η.app ⊤) := Scheme.Modules.Hom.isIso_iff_isIso_app.mp
    (squareZero_unit_isIso k hk k.ker rfl) ⊤
  have h₁ : β.inv.app ⊤ (tilde.toOpen N ⊤ x) = η.app ⊤ s := by
    rw [← h]
    exact congrArg (fun l => l.app ⊤ (η.app ⊤ s)) β.hom_inv_id
  have h₂ : e.hom.app ⊤ (η.app ⊤ s) = s := by
    apply (ConcreteCategory.bijective_of_isIso (η.app ⊤)).1
    refine (he ⊤ (η.app ⊤ s) le_top).trans ?_
    exact congrArg (fun l => l (η.app ⊤ s)) (J.val.map_id (op ⊤))
  change (Scheme.ΓSpecIso A).hom (k.ker.sheafι.app ⊤
    (e.hom.app ⊤ (β.inv.app ⊤ (tilde.toOpen N ⊤ x)))) = _
  rw [h₁, h₂]
  exact hs

end HodgeAtoms.Stack
