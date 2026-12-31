module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.pull_evaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.product_sum_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_compose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.augmented_product_iso
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open DerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts hasBinaryBiproducts_of_finite_biproducts
local notation "pt[" K "]" => schemeStack (Spec (CommRingCat.of K))

/-- The exterior product theory computes the exterior virtual class and
preserves the evaluation identity for every compatible value on either arm. -/
theorem bigJFixed_augmented_sum_evaluation {K : Type} [Field K]
    {X Y P A B D : StackOver (Spec (CommRingCat.of K))} {l n : ℤ} {r s r₀ s₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y) (hP : IsSeparatedDMFiniteType P)
    (x : StackOver.Hom P X) (y : StackOver.Hom P Y)
    (xy : IsTwoCartesian x.left y.left X.toBase Y.toBase)
    (hA : SmoothAlgebraicStackOfDimension A l) (hB : SmoothAlgebraicStackOfDimension B n)
    (hD : SmoothAlgebraicStackOfDimension D (l + n))
    (i : StackOver.Hom X A) (j : StackOver.Hom Y B) (k : StackOver.Hom P D)
    (E : RelativePerfectObstructionTheory i.left hX.1 hA.1)
    (F : RelativePerfectObstructionTheory j.left hY.1 hB.1)
    (H : BehrendFantechiConeWitness hX hA i E r r₀) (I : BehrendFantechiConeWitness hY hB j F s s₀)
    (u : StackOver.Hom D A) (v : StackOver.Hom D B)
    (uv : IsTwoCartesian u.left v.left A.toBase B.toBase)
    (e : (x.left ≫ i.left : P.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅ k.left ≫ u.left)
    (f : (y.left ≫ j.left : P.X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor) ≅ k.left ≫ v.left)
    {V₁ M₁ : D[X.X]} {V₂ M₂ : D[Y.X]}
    (k₁ : V₁ ⊞ M₁ ≅ Q.obj E.resolution) (k₂ : V₂ ⊞ M₂ ≅ Q.obj F.resolution) :
    ∃ (G : RelativePerfectObstructionTheory k.left hP.1 hD.1)
      (_ : ∃ at₀, G.presentation = .ofSmoothAtlas hP.1 hD.1 at₀)
      (J : BehrendFantechiConeWitness hP hD k G (r + s) (r₀ + s₀))
      (sum : (dmStackDerivedPullback x.left hX.1 hP.1).obj (Q.obj E.resolution) ⊞
        (dmStackDerivedPullback y.left hY.1 hP.1).obj (Q.obj F.resolution) ≅ Q.obj G.resolution),
      sum.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x.left hX.1 hP.1).map E.morphism ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y.left hY.1 hP.1).map F.morphism ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val) ∧
      (∀ (a b : ℤ) (ha : l + (r₀ : ℤ) - r = a) (hb : n + (s₀ : ℤ) - s = b)
        (hd : l + n + ((r₀ + s₀ : ℕ) : ℤ) - ((r + s : ℕ) : ℤ) = a + b),
        (bigJFixed_chow_product hX hY hP x y xy a b).exists.choose
            (rationalChowReindex ha (behrendFantechiVirtualClass hX hA i E H))
            (rationalChowReindex hb (behrendFantechiVirtualClass hY hB j F I)) =
          rationalChowReindex hd (behrendFantechiVirtualClass hP hD k G J)) ∧
      ∃ iso : ((dmStackDerivedPullback x.left hX.1 hP.1).obj V₁ ⊞
        (dmStackDerivedPullback y.left hY.1 hP.1).obj V₂) ⊞
        ((dmStackDerivedPullback x.left hX.1 hP.1).obj M₁ ⊞
        (dmStackDerivedPullback y.left hY.1 hP.1).obj M₂) ≅ Q.obj G.resolution,
      biprod.inl ≫ iso.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x.left hX.1 hP.1).map (biprod.inl ≫ k₁.hom ≫ E.morphism) ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y.left hY.1 hP.1).map (biprod.inl ≫ k₂.hom ≫ F.morphism) ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val) ∧
      biprod.inr ≫ iso.hom ≫ G.morphism = biprod.desc
        ((dmStackDerivedPullback x.left hX.1 hP.1).map (biprod.inr ≫ k₁.hom ≫ E.morphism) ≫
          (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left x.left u.left e
            E.presentation G.presentation).val)
        ((dmStackDerivedPullback y.left hY.1 hP.1).map (biprod.inr ≫ k₂.hom ≫ F.morphism) ≫
          (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left y.left v.left f
            F.presentation G.presentation).val) ∧
      (∀ {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hS : IsAlgebraicStack pt[K])
        {z : T.toSchPseudofunctor ⟶ (pt[K]).toSchPseudofunctor}
        {t : X.X.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
        (dt : t ≫ z ≅ i.left ≫ A.toBase) (L : RelativeDmCotangentPresentation z)
        {U : D[T]} (φ : U ≅ L.cotangentObject hT hS)
        {V : D[X.X]} (Θ : V₁ ≅ complexDual V)
        (a : V ⟶ (dmStackDerivedPullback t hT hX.1).obj (complexDual U)),
        pullbackToDual hX.1 hT t U ≫ complexDualMap a ≫ Θ.inv ≫ (biprod.inl ≫ k₁.hom ≫ E.morphism) =
          (dmStackDerivedPullback t hT hX.1).map φ.hom ≫
            (RelativeDmCotangentDescent hT hX.1 hS hA.1 z i.left t A.toBase dt L E.presentation).val →
        ∀ {Z : D[P.X]} (c : (dmStackDerivedPullback x.left hX.1 hP.1).obj (complexDual V) ≅ complexDual Z)
          (w : Z ⟶ (dmStackDerivedPullback (x.left ≫ t) hT hP.1).obj (complexDual U)),
          (dmStackDerivedPullback x.left hX.1 hP.1).map (complexDualMap a) ≫ c.hom =
            dualPullback hX.1 hP.1 x.left ((dmStackDerivedPullback t hT hX.1).obj (complexDual U)) ≫
            complexDualMap ((dmDerivedPullbackCompIso t x.left hT hX.1 hP.1).hom.app (complexDual U)) ≫
            complexDualMap w →
          ∀ (δ : ((x.left ≫ t) ≫ z : P.X.toSchPseudofunctor ⟶ (pt[K]).toSchPseudofunctor) ≅ k.left ≫ D.toBase),
          let R := dmStackDerivedPullback x.left hX.1 hP.1
          pullbackToDual hP.1 hT (x.left.vcomp t) U ≫ complexDualMap w ≫ (R.mapIso Θ ≪≫ c).inv ≫
            R.map (biprod.inl ≫ k₁.hom ≫ E.morphism) ≫ (RelativeDmCotangentDescent hX.1 hP.1 hA.1 hD.1 i.left k.left
              x.left u.left e E.presentation G.presentation).val =
            (dmStackDerivedPullback (x.left ≫ t) hT hP.1).map φ.hom ≫
              (RelativeDmCotangentDescent hT hP.1 hS hD.1 z k.left (x.left ≫ t) D.toBase δ L G.presentation).val) ∧
      (∀ {T : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hS : IsAlgebraicStack pt[K])
        {z : T.toSchPseudofunctor ⟶ (pt[K]).toSchPseudofunctor}
        {t : Y.X.toSchPseudofunctor ⟶ T.toSchPseudofunctor}
        (dt : t ≫ z ≅ j.left ≫ B.toBase) (L : RelativeDmCotangentPresentation z)
        {U : D[T]} (φ : U ≅ L.cotangentObject hT hS)
        {V : D[Y.X]} (Θ : V₂ ≅ complexDual V)
        (a : V ⟶ (dmStackDerivedPullback t hT hY.1).obj (complexDual U)),
        pullbackToDual hY.1 hT t U ≫ complexDualMap a ≫ Θ.inv ≫ (biprod.inl ≫ k₂.hom ≫ F.morphism) =
          (dmStackDerivedPullback t hT hY.1).map φ.hom ≫
            (RelativeDmCotangentDescent hT hY.1 hS hB.1 z j.left t B.toBase dt L F.presentation).val →
        ∀ {Z : D[P.X]} (c : (dmStackDerivedPullback y.left hY.1 hP.1).obj (complexDual V) ≅ complexDual Z)
          (w : Z ⟶ (dmStackDerivedPullback (y.left ≫ t) hT hP.1).obj (complexDual U)),
          (dmStackDerivedPullback y.left hY.1 hP.1).map (complexDualMap a) ≫ c.hom =
            dualPullback hY.1 hP.1 y.left ((dmStackDerivedPullback t hT hY.1).obj (complexDual U)) ≫
            complexDualMap ((dmDerivedPullbackCompIso t y.left hT hY.1 hP.1).hom.app (complexDual U)) ≫
            complexDualMap w →
          ∀ (δ : ((y.left ≫ t) ≫ z : P.X.toSchPseudofunctor ⟶ (pt[K]).toSchPseudofunctor) ≅ k.left ≫ D.toBase),
          let R := dmStackDerivedPullback y.left hY.1 hP.1
          pullbackToDual hP.1 hT (y.left.vcomp t) U ≫ complexDualMap w ≫ (R.mapIso Θ ≪≫ c).inv ≫
            R.map (biprod.inl ≫ k₂.hom ≫ F.morphism) ≫ (RelativeDmCotangentDescent hY.1 hP.1 hB.1 hD.1 j.left k.left
              y.left v.left f F.presentation G.presentation).val =
            (dmStackDerivedPullback (y.left ≫ t) hT hP.1).map φ.hom ≫
              (RelativeDmCotangentDescent hT hP.1 hS hD.1 z k.left (y.left ≫ t) D.toBase δ L G.presentation).val) := by
  obtain ⟨G, pres, J, sum, hs, hc⟩ := exists_sum_virtualClass hX hY hP x y xy hA hB hD
    i j k E F H I u v uv e f
  have hx := dmStackDerivedPullback_additive x.left hX.1 hP.1
  have hy := dmStackDerivedPullback_additive y.left hY.1 hP.1
  obtain ⟨iso,hl,hr⟩ := bigJFixed_augmented_product_iso (dmStackDerivedPullback x.left hX.1 hP.1)
    (dmStackDerivedPullback y.left hY.1 hP.1) k₁ k₂ sum E.morphism F.morphism _ _ G.morphism hs
  refine ⟨G, pres, J, sum, hs, hc, iso, hl, hr, ?_, ?_⟩
  · intro T hT hS z t dt L U φ V Θ a ha Z c w hw
    have hu : u.left ≫ A.toBase = D.toBase := Over.w u
    rw [← hu]
    intro δ
    have hh := bigJFixed_pull_evaluation hT hX.1 hP.1 hS hA.1 hD.1 dt e
      L E.presentation G.presentation φ (biprod.inl ≫ k₁.hom ≫ E.morphism) Θ a ha c w hw
    dsimp only at hh
    convert hh using 3 <;> try rfl
    congr 1
    apply Iso.ext
    ext b obj
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := Spec (CommRingCat.of K)) b _ _
  · intro T hT hS z t dt L U φ V Θ a ha Z c w hw
    have hu : v.left ≫ B.toBase = D.toBase := Over.w v
    rw [← hu]
    intro δ
    have hh := bigJFixed_pull_evaluation hT hY.1 hP.1 hS hB.1 hD.1 dt f
      L F.presentation G.presentation φ (biprod.inl ≫ k₂.hom ≫ F.morphism) Θ a ha c w hw
    dsimp only at hh
    convert hh using 3 <;> try rfl
    congr 1
    apply Iso.ext
    ext b obj
    exact HodgeAtoms.schemeStack_hom_subsingleton (S := Spec (CommRingCat.of K)) b _ _

end HodgeAtoms.Stack
