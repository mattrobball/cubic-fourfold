module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.presentation.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.quotient_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.product_action
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.restrict_hom.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torsor_dm
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.torus
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_refined_gysin_public.equivariantChowRefinedGysin.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_exists.induction.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.is_two_cartesian_equiv_two_fibre_product
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {k : Type u} [Field k] {r s : ℕ}

local notation "Torus" n:max => TauCeti.SplitTorus.groupScheme k (ULift (Fin n))
set_option quotPrecheck false in
local notation "Quot" n:max A:max => stackActionQuotient (Torus n) (A).stack (A).action
set_option quotPrecheck false in
local notation "Fn" X:max => StackInGroupoids.toSchPseudofunctor (StackOver.X X)

/-- A 2-Cartesian square stays 2-Cartesian when its upper right corner is replaced along an
equivalence. -/
private theorem isTwoCartesian_replace_right {A B B' C D : StackInGroupoids.{u}}
    {t : StackInGroupoids.Hom A B} {l : StackInGroupoids.Hom A C}
    {f : StackInGroupoids.Hom B D} {b : StackInGroupoids.Hom C D}
    (h : IsTwoCartesian t l f b) (q : StackInGroupoids.Hom B B') (hq : q.IsFiberwiseEquiv)
    (f' : StackInGroupoids.Hom B' D)
    (i : @Iso (B.toSchPseudofunctor ⟶ D.toSchPseudofunctor) _ (q ≫ f') f) :
    IsTwoCartesian (t.vcomp q) l f' b := by
  let I : StackInGroupoids.Hom D D := 𝟙 D.toSchPseudofunctor
  have hI : I.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => by
    change (𝟭 _).IsEquivalence
    infer_instance
  let j : @Iso (B.toSchPseudofunctor ⟶ D.toSchPseudofunctor) _ (q ≫ f') (f ≫ I) :=
    i ≪≫ (Bicategory.rightUnitor (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) f).symm
  have hK : IsTwoCartesian q f f' I :=
    isTwoCartesian_of_isFiberwiseEquiv hq hI j.hom.as fun U => ⟨j.inv.as.app U,
      congrArg (fun z => z.as.app U) j.hom_inv_id, congrArg (fun z => z.as.app U) j.inv_hom_id⟩
  exact isTwoCartesian_of_iso_bottom
    (Bicategory.rightUnitor (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) b)
    (isTwoCartesian_paste_left hK h rfl rfl)

/-- Pasting used to compare two maps to the test target over a fibre product. -/
private theorem over_paste {B : Type*} [Bicategory B] {x e₁ e₂ y₁ y₂ z : B} (s₁ : x ⟶ e₁)
    (s₂ : x ⟶ e₂) (p₁ : e₁ ⟶ z) (p₂ : e₂ ⟶ z) (i₁ : e₁ ⟶ y₁) (i₂ : e₂ ⟶ y₂) (w₁ : y₁ ⟶ z)
    (w₂ : y₂ ⟶ z) (h : x ⟶ z) (ε : s₁ ≫ p₁ ≅ s₂ ≫ p₂) (c₁ : i₁ ≫ w₁ ≅ p₁ ≫ 𝟙 z)
    (c₂ : i₂ ≫ w₂ ≅ p₂ ≫ 𝟙 z) (n : h ≅ s₁ ≫ i₁ ≫ w₁) : Nonempty (s₂ ≫ i₂ ≫ w₂ ≅ h) :=
  ⟨Bicategory.whiskerLeftIso s₂ (c₂ ≪≫ ρ_ p₂) ≪≫ ε.symm ≪≫
    Bicategory.whiskerLeftIso s₁ (c₁ ≪≫ ρ_ p₁).symm ≪≫ n.symm⟩

/-- Two induced tests of the restricted identity test, at pairs `a` and `b`, have a common
refinement: a `T`-stack `V` over both whose quotient is the common mixed space of the two pairs,
with maps to the two tests inducing the two projections. -/
theorem exists_commonRefinement (ρ : Torus s ⟶ Torus r) (Y : AffineEquivariantDMStack k r) (j : ℤ)
    (a b : EdidinGrahamStablePair (K := k) s j (Y.restrictGroup ρ).toStackOver.chowDimension)
    (w₁ w₂ : EquivariantChowTest Y)
    (e₁ : StackOver.Hom (Quot r w₁.source) (a.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (e₂ : StackOver.Hom (Quot r w₂.source) (b.mixed (stackActionQuotientForget (Torus s)
      (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)))
    (h₁ : IsEquivariantChowInducedTest ρ (EquivariantChowTest.mk (Y.restrictGroup ρ)
      (𝟙 (Y.restrictGroup ρ).action.action)) a w₁ e₁)
    (h₂ : IsEquivariantChowInducedTest ρ (EquivariantChowTest.mk (Y.restrictGroup ρ)
      (𝟙 (Y.restrictGroup ρ).action.action)) b w₂ e₂) :
    ∃ (V : AffineEquivariantDMStack k r) (h : V.action.action ⟶ Y.action.action)
      (φ₁ : V.action.action ⟶ w₁.source.action.action)
      (φ₂ : V.action.action ⟶ w₂.source.action.action)
      (d : StackOver.Hom (Quot r V) (a.common b (stackActionQuotientForget (Torus s)
        (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action))),
      (∀ x : Scheme.{u}ᵒᵖ, (d.left.app ⟨x⟩).toFunctor.IsEquivalence) ∧
      Nonempty (φ₁ ≫ w₁.hom ≅ h) ∧ Nonempty (φ₂ ≫ w₂.hom ≅ h) ∧
      Nonempty (@Iso (Fn (Quot r V) ⟶ Fn (a.mixed (stackActionQuotientForget (Torus s)
          (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action))) _
        ((stackActionQuotientMap (Torus r) V.stack w₁.source.stack V.action w₁.source.action
          φ₁).left ≫ e₁.left)
        (d.left ≫ (a.commonFst b (stackActionQuotientForget (Torus s)
          (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)).left)) ∧
      Nonempty (@Iso (Fn (Quot r V) ⟶ Fn (b.mixed (stackActionQuotientForget (Torus s)
          (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action))) _
        ((stackActionQuotientMap (Torus r) V.stack w₂.source.stack V.action w₂.source.action
          φ₂).left ≫ e₂.left)
        (d.left ≫ (a.commonSnd b (stackActionQuotientForget (Torus s)
          (Y.restrictGroup ρ).stack (Y.restrictGroup ρ).action)).left)) := by
  let Z := Y.restrictGroup ρ
  let z := stackActionQuotientForget (Torus s) Z.stack Z.action
  have hcomp := Z.comparisons j
  obtain ⟨E₁, p₁, i₁, q₁, -, -, u₁, ⟨c₁⟩, hq₁, ⟨m₁⟩, at₁⟩ := h₁.exists_presentation
  obtain ⟨E₂, p₂, i₂, q₂, -, -, u₂, ⟨c₂⟩, hq₂, ⟨m₂⟩, at₂⟩ := h₂.exists_presentation
  obtain ⟨W₀, A, s₁, s₂, ε, -, hc⟩ := exists_equivariant_fibreProduct (Torus s) Z.stack E₁.stack
    E₂.stack Z.action E₁.action E₂.action p₁ p₂
  obtain ⟨g₁, hg₁⟩ := StackOver.exists_comp_hom
    (stackActionQuotientMap (Torus s) W₀ E₁.stack A E₁.action s₁) q₁
  obtain ⟨g₂, hg₂⟩ := StackOver.exists_comp_hom
    (stackActionQuotientMap (Torus s) W₀ E₂.stack A E₂.action s₂) q₂
  have hc' : IsTwoCartesian g₁.left g₂.left (a.toQuotient z).left (b.toQuotient z).left := by
    rw [hg₁, hg₂]
    exact isTwoCartesian_swap (isTwoCartesian_replace_right (isTwoCartesian_swap
      (isTwoCartesian_replace_right hc q₁.left
        ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => hq₁ (op U)) _ m₁))
      q₂.left ((StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun U => hq₂ (op U)) _ m₂)
  obtain ⟨q, hq, ⟨n₂⟩, ⟨n₁⟩⟩ := isTwoCartesian_equiv_twoFibreProduct (b.toQuotient z)
    (a.toQuotient z) g₂ g₁ hc'
  have hq' : ∀ x : Scheme.{u}ᵒᵖ, (q.left.app ⟨x⟩).toFunctor.IsEquivalence :=
    fun x => (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mp hq x.unop
  have hM : IsSeparatedDMFiniteType (a.common b z) := hcomp.comparisonDM a b
  let E : AffineEquivariantDMStack k s :=
    ⟨W₀, A, isSeparatedDMFiniteType_of_torusQuotient W₀ A (a.common b z) hM q hq'⟩
  obtain ⟨V, i, d, u₀, hd, ⟨m, hm⟩⟩ := exists_torusInduction ρ E (a.common b z) q hM hq'
  have at₀ := nonempty_iso_of_modification_isIso m hm
  rw [← AffineEquivariantDMStack.restrictGroupHom_eq] at c₁ c₂
  obtain ⟨h, hn, -⟩ := (isTorusInductionUnit_iff ρ E V i).mp u₀ Y
    (s₁ ≫ i₁ ≫ AffineEquivariantDMStack.restrictGroupHom ρ w₁.hom)
  rw [← AffineEquivariantDMStack.restrictGroupHom_eq] at hn
  obtain ⟨n⟩ := hn
  obtain ⟨φ₁, hφ₁, hh₁⟩ := u₀.lift_over ρ i₁ s₁ h w₁.hom ⟨n.symm⟩
  obtain ⟨φ₂, hφ₂, hh₂⟩ := u₀.lift_over ρ i₂ s₂ h w₂.hom
    (over_paste s₁ s₂ p₁ p₂ i₁ i₂ _ _ _ ε c₁ c₂ n)
  rw [AffineEquivariantDMStack.restrictGroupHom_eq] at hφ₁ hφ₂
  refine ⟨V, h, φ₁, φ₂, d, hd, hh₁, hh₂, ?_, ?_⟩
  · refine inducedQuotient_square ρ E E₁ V w₁.source i i₁ s₁ φ₁ hφ₁ (a.common b z) (a.mixed z) hM
      (hcomp.mixedDM a) q hq' d hd at₀ q₁ hq₁ e₁ at₁ (a.commonFst b z) ?_
    rw [hg₁] at n₁
    exact ⟨n₁.symm⟩
  · refine inducedQuotient_square ρ E E₂ V w₂.source i i₂ s₂ φ₂ hφ₂ (a.common b z) (b.mixed z) hM
      (hcomp.mixedDM b) q hq' d hd at₀ q₂ hq₂ e₂ at₂ (a.commonSnd b z) ?_
    rw [hg₂] at n₂
    exact ⟨n₂.symm⟩

end HodgeAtoms.Stack
