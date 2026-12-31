module

public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.firstChernNormalizedDivisor
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_public.rationalSectionPullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.divisorial_order
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.cycle_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.inverse_image_components_finite
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks_public.wholeIntegralClosedSubstack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
import Mathlib.CategoryTheory.Category.Cat
import Mathlib.CategoryTheory.Groupoid
import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.substack_function_field_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_local_orders_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_horizontal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.normalized_divisor_component_vertical
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.horizontal
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_order_oz

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u v

section
attribute [local irreducible] inducedEtaleRingedToposMorphism inducedEtaleGeometricMorphism
  structureSheafCommRing

/-- A modification between strong transformations of pseudofunctors to `Cat` whose target
fibres are groupoids is invertible, since its components are morphisms in a groupoid. -/
theorem nonempty_iso_of_modification {B : Type u} [Bicategory.{v} B]
    {F G : Pseudofunctor B Cat.{v}} {η θ : F ⟶ G}
    (hG : ∀ a, IsGroupoid (G.obj a))
    (Γ : Pseudofunctor.StrongTrans.Modification η θ) : Nonempty (η ≅ θ) := by
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun a => ?_) (fun f => ?_)⟩
  · haveI := hG a
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun X => ?_) (fun f => ?_))
    · exact @asIso _ _ _ _ ((Γ.app a).toNatTrans.app X)
        (IsGroupoid.all_isIso ((Γ.app a).toNatTrans.app X))
    · exact (Γ.app a).toNatTrans.naturality f
  · apply Cat.Hom₂.ext
    ext X
    have h := congrArg Cat.Hom₂.toNatTrans (Γ.naturality f)
    have hX := NatTrans.congr_app h X
    exact hX

/-- For `0 ≤ k`, assemble the function-field pullbacks, divisor classification `img`,
ramification indices `ram`, and integer section-divisor coefficients `oz` for all
inverse-image components, proving both the divisorial-order dichotomy and the horizontal
section-divisor vanishing (`img Z E = none → oz Z E = 0`). -/
theorem assemble_ge_with_oz
    (K : Type u) [Field K]
    [(Spec (CommRingCat.of K)).IsSeparated]
    [CompactSpace (Spec (CommRingCat.of K))]
    [IsLocallyNoetherian (Spec (CommRingCat.of K))]
    {X Y : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Y ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (g : StackOver.Hom X Y) (hg : IsFlatMorphismDMStacks g.left)
    (n : ℕ) (hn : IsPureRelativeDimensionDMStacks g.left n)
    (k : ℤ) (hk0 : 0 ≤ k) (W : IntegralClosedSubstack Y)
    (hW : W.dimension = if 0 ≤ k + 1 then ((k + 1).toNat : WithBot ℕ∞) else ⊥)
    (F : SheafOfModules.{u + 1} (structureSheaf W.W.toStack.toSchPseudofunctor))
    (hF : TauCeti.SheafOfModules.IsInvertible
      (R := structureSheaf W.W.toStack.toSchPseudofunctor) F)
    (s : rationalSection W.W.toStack F) (hs : s ≠ zeroRationalSection W.W.toStack F)
    (ν : normalizationDatum Y W)
    (ow : {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k} → ℤ)
    (how : ∀ D,
      firstChernNormalizedDivisor Y W
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF s hs ν k D = (ow D : ℚ))
    (NZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      normalizationDatum X Z.1)
    (hd : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      Z.1.dimension =
        if 0 ≤ k + (n : ℤ) + 1 then ((k + (n : ℤ) + 1).toNat : WithBot ℕ∞) else ⊥)
    (φ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y))
    (hcomm : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}, Nonempty
      (((show Z.1.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
          (φ Z).left) ≫
        (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver Y W.W).left)) ≅
      ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
          (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))))
    (f : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      dmFiniteTypeProperStacks.points Z.1.W.toStack →
        dmFiniteTypeProperStacks.points W.W.toStack)
    (hf : ∀ Z, @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack)
      (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) (f Z))
    (hpoints : ∀ Z (S : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack S) Z.1.W.toStack) (x : S),
      f Z (dmFiniteTypeProperStacks.pointOfScheme Z.1.W.toStack S t x) =
        dmFiniteTypeProperStacks.pointOfScheme W.W.toStack S
          (Pseudofunctor.StrongTrans.vcomp t (φ Z).left) x)
    (hdense : ∀ Z (A : Set (dmFiniteTypeProperStacks.points W.W.toStack)),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) A →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology Z.1.W.toStack) ((f Z) ⁻¹' A))
    (sZ : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      let PZ := rationalSectionPullbackTarget
        (show StackInGroupoids.Hom Z.1.W.toStack W.W.toStack from (φ Z).left)
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F
      rationalSection Z.1.W.toStack PZ)
    (hsZ : ∀ Z, sZ Z ≠ zeroRationalSection Z.1.W.toStack _)
    (hsZpull : ∀ Z, sZ Z =
      rationalSectionPullback
        (show StackInGroupoids.Hom Z.1.W.toStack W.W.toStack from (φ Z).left)
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (wholeIntegralClosedSubstack Y W).isDeligneMumford F
        (f Z) (hf Z) (hpoints Z) (hdense Z) s)
    (oz : ∀ Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z},
      {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} → ℤ)
    (hoz : ∀ (Z : {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}) E,
      firstChernNormalizedDivisor X Z.1
        (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
        (let PZ := rationalSectionPullbackTarget
          (show StackInGroupoids.Hom Z.1.W.toStack W.W.toStack from (φ Z).left)
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F
         PZ)
        (isInvertible_rationalSectionPullbackTarget
          (show StackInGroupoids.Hom Z.1.W.toStack W.W.toStack from (φ Z).left)
          (wholeIntegralClosedSubstack X Z.1).isDeligneMumford
          (wholeIntegralClosedSubstack Y W).isDeligneMumford F hF)
        (sZ Z) (hsZ Z) (NZ Z) (k + (n : ℤ)) E = (oz Z E : ℚ)) :
    let C := {Z : IntegralClosedSubstack X // IsInverseImageComponent g W Z}
    let IW := {D : IntegralClosedSubstack ν.source //
      D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    ∃ (φff : ∀ Z : C, substackFunctionField Y W →+* substackFunctionField X Z.1)
      (img : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        Option IW)
      (ram : ∀ Z : C,
        {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
        ℕ),
      (∀ Z : C,
        ∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ (φff Z)) ∧
      (∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none →
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧
          ∀ u : (substackFunctionField Y W)ˣ,
            divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
              (by simpa [E.2.2] using E.2.1)
              (Additive.ofMul (Units.map (φff Z).toMonoidHom u)) =
            (ram Z E : ℤ) *
              divisorialOrder K Y W k hW ν D.1
                (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) ∧
      (∀ (Z : C)
        (E : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)}),
        (img Z E = none → oz Z E = 0) ∧
        (∀ D : IW, img Z E = some D →
          ram Z E ≠ 0 ∧ oz Z E = (ram Z E : ℤ) * ow D)) := by
  classical
  intro C IW
  have hZ_ex : ∀ Z : C,
      ∃ (φZ : substackFunctionField Y W →+* substackFunctionField X Z.1)
        (imgZ : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
          Option IW)
        (ramZ : {E : IntegralClosedSubstack (NZ Z).source //
          E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)} →
          ℕ),
        (∃ fZ : StackOver.Hom (Z.1.W.toStackOver X) (W.W.toStackOver Y),
          Nonempty (Pseudofunctor.StrongTrans.Modification
            (fZ.left.vcomp (ClosedSubstack.inclusionOver Y W.W).left)
            ((ClosedSubstack.inclusionOver X Z.1.W).left.vcomp g.left)) ∧
          SubstackFunctionFieldPullback Y X W Z.1 fZ φZ) ∧
        (∀ E,
          (imgZ E = none →
            ∀ u : (substackFunctionField Y W)ˣ,
              divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
                (by simpa [E.2.2] using E.2.1)
                (Additive.ofMul (Units.map φZ.toMonoidHom u)) = 0) ∧
          (∀ D : IW, imgZ E = some D →
            ramZ E ≠ 0 ∧
            ∀ u : (substackFunctionField Y W)ˣ,
              divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
                (by simpa [E.2.2] using E.2.1)
                (Additive.ofMul (Units.map φZ.toMonoidHom u)) =
              (ramZ E : ℤ) *
                divisorialOrder K Y W k hW ν D.1
                  (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) ∧
        (∀ E,
          (imgZ E = none → oz Z E = 0) ∧
          (∀ D : IW, imgZ E = some D →
            ramZ E ≠ 0 ∧ oz Z E = (ramZ E : ℤ) * ow D)) := by
    intro Z
    obtain ⟨φZ, fZ, c, U, i, j, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩ :=
      flat_pullback_normalized_divisor_local_orders_chart K hX hY g hg W Z.1 Z.2
    obtain ⟨gNorm, ψ, hgNorm, hψ, hφ⟩ :=
      flat_pullback_normalized_divisor_local_orders_lift K hX hY g hg n hn k hk0 W hW ν
        Z.1 Z.2 (NZ Z) (hd Z) φZ
        ⟨fZ, c, U, i, j, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩
    have hE_ex : ∀ E : {E : IntegralClosedSubstack (NZ Z).source //
        E.dimension = WithBot.some (Int.toNat (k + (n : ℤ)) : ℕ∞) ∧ 0 ≤ k + (n : ℤ)},
        ∃ (o : Option IW) (e : ℕ),
          ((o = none →
            ∀ u : (substackFunctionField Y W)ˣ,
              divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
                (by simpa [E.2.2] using E.2.1)
                (Additive.ofMul (Units.map φZ.toMonoidHom u)) = 0) ∧
          (∀ D : IW, o = some D →
            e ≠ 0 ∧
            ∀ u : (substackFunctionField Y W)ˣ,
              divisorialOrder K X Z.1 (k + (n : ℤ)) (hd Z) (NZ Z) E.1
                (by simpa [E.2.2] using E.2.1)
                (Additive.ofMul (Units.map φZ.toMonoidHom u)) =
              (e : ℤ) *
                divisorialOrder K Y W k hW ν D.1
                  (by simpa [D.2.2] using D.2.1) (Additive.ofMul u))) ∧
          ((o = none → oz Z E = 0) ∧
          (∀ D : IW, o = some D → e ≠ 0 ∧ oz Z E = (e : ℤ) * ow D)) := by
      intro E
      have hE : E.1.dimension =
          if 0 ≤ k + (n : ℤ) then ((k + (n : ℤ)).toNat : WithBot ℕ∞) else ⊥ := by
        simpa [E.2.2] using E.2.1
      rcases flat_pullback_normalized_divisor_component_image K hX hY g hg n hn k hk0 W hW ν
          Z.1 Z.2 (NZ Z) (hd Z) gNorm hgNorm E.1 hE with
        hHoriz | ⟨D, hD, hcont, hmin⟩
      · refine ⟨none, 0, ⟨fun _ u => ?_, fun _ h => by simp at h⟩,
          ⟨fun _ => ?_, fun _ h => by simp at h⟩⟩
        · rw [hφ]
          exact flat_pullback_normalized_divisor_component_horizontal K hX hY g hg n hn k hk0
            W hW ν Z.1 Z.2 (NZ Z) (hd Z) gNorm hgNorm ψ hψ E.1 hE hHoriz u
        · have hz0 : (oz Z E : ℚ) = 0 := by
            rw [← hoz Z E]
            exact oz_eq_zero_of_horizontal g W ν Z.1 (NZ Z) gNorm hgNorm (φ Z) (hcomm Z)
              F hF s hs (f Z) (hf Z) (hpoints Z) (hdense Z) (sZ Z) (hsZ Z) (hsZpull Z)
              (k + (n : ℤ)) E hHoriz
          exact_mod_cast hz0
      · have hφffPull : SubstackFunctionFieldPullback Y X W Z.1 fZ φZ := by
          rw [substackFunctionFieldPullback_def]
          exact ⟨c, U, i, j, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩
        have hfZiso : Nonempty
            (((show Z.1.W.toStack.toSchPseudofunctor ⟶ W.W.toStack.toSchPseudofunctor from
                fZ.left) ≫
              (show W.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
                (ClosedSubstack.inclusionOver Y W.W).left)) ≅
            ((show Z.1.W.toStack.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor from
                (ClosedSubstack.inclusionOver X Z.1.W).left) ≫
              (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from g.left))) :=
          nonempty_iso_of_modification (fun a => inferInstance) hm1.some
        obtain ⟨e, he, hscale, hfst⟩ :=
          oz_eq_mul_ow_of_vertical K hX hY g hg n hn k hk0 W hW F hF s hs ν
            Z.1 Z.2 (NZ Z) (hd Z) gNorm hgNorm ψ hψ φZ fZ hfZiso hφffPull hφ (φ Z) (hcomm Z) (f Z) (hf Z)
            (hpoints Z) (hdense Z) (sZ Z) (hsZ Z) (hsZpull Z) E.1 hE D hD hcont hmin
        have hDdim : D.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k :=
          ⟨by simpa [hk0] using hD, hk0⟩
        refine ⟨some ⟨D, hDdim⟩, e, ⟨fun h => by simp at h, fun D' hEq => ?_⟩,
          ⟨fun h => by simp at h, fun D' hEq => ?_⟩⟩
        · have hDD : D' = ⟨D, hDdim⟩ := (Option.some.inj hEq).symm
          subst hDD
          exact ⟨he, fun u => by rw [hφ]; exact hscale u⟩
        · have hDD : D' = ⟨D, hDdim⟩ := (Option.some.inj hEq).symm
          subst hDD
          refine ⟨he, ?_⟩
          have h1 : (oz Z E : ℚ) = (e : ℤ) * (ow ⟨D, hDdim⟩ : ℚ) := by
            rw [← hoz Z E, ← how ⟨D, hDdim⟩]
            exact hfst
          exact_mod_cast h1
    choose imgZ ramZ hspec using hE_ex
    refine ⟨φZ, imgZ, ramZ, ⟨fZ, hm1, ?_⟩, fun E => (hspec E).1, fun E => (hspec E).2⟩
    have : IsIntegral (selectedCoarseDenseAffineOpen X Z.1).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties X Z.1).2.2
    have : IsIntegral (selectedCoarseDenseAffineOpen Y W).2.2.1 :=
      (selectedCoarseDenseAffineOpen_properties Y W).2.2
    rw [substackFunctionFieldPullback_def]
    exact ⟨c, U, i, j, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9⟩
  choose φff img ram hPull hVal hOz using hZ_ex
  exact ⟨φff, img, ram, hPull, hVal, hOz⟩

end

end HodgeAtoms.Stack
