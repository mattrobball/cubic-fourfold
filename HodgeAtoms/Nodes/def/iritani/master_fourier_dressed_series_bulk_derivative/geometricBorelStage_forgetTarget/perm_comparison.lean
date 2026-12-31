module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_homology_public.mkStandardStablePair
public import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart
public import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle
public import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections
public import Other.AlgebraicGeometry.ComplexPoint.Basic
import HodgeAtoms.Nodes.Concepts.borel_associated_bundle_chart.api
import HodgeAtoms.Nodes.Concepts.is_algebraic_associated_bundle.api
import HodgeAtoms.Nodes.change.geometric_borel_evaluation_projections.api
import HodgeAtoms.Nodes.change.virtual_borel_pushforward.borel_lambda_stage.api
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.associated_bundle_unique
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.stage_eval_comparison
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.standard_pair_charts.slice.api
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Algebraic coordinate permutations on the rank-one standard Borel torsor

Any permutation of the affine coordinates of the rank-one Edidin–Graham standard
stable pair lifts to a torus-equivariant automorphism of its punctured affine
torsor `U` and descends to an automorphism of its quotient `B`. Given two
associated-bundle presentations of the same torus action over `B` whose Borel
coordinate charts are intertwined by such a torsor automorphism, any reindexing
map of marking sets induces a scheme morphism of evaluation products over `Spec ℂ`
whose analytification strictly preserves the base projection and reindexes the
marked projections.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj

namespace HodgeAtoms

attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
attribute [local instance high] SubMulAction.mulAction
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))

/-- Any permutation `τ` of the affine coordinates of the rank-one standard stable pair at level
`s + 1` lifts to a `T`-equivariant automorphism `ψU` of the open torsor `U` and descends to an
automorphism `ψB` of the quotient `B`, permuting global affine coordinates via `τ`. -/
theorem mkStandardStablePair_rankOne_perm (v d : ℤ) (s : ℕ)
    (hc : d - v < ((s + 1 : ℕ) : ℤ))
    (τ : Equiv.Perm
      (ULift.{0} (Fin (mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc).pair.dimension))) :
    let a := mkStandardStablePair (k := ℂ) (r := 1) v d (s + 1) hc
    letI := a.pair.action
    let U := a.pair.torsorObject.E
    let B := a.pair.quotient
    let π := a.pair.torsorObject.π
    let ε := a.pair.openTorsor.eps
    letI := a.pair.torsorObject.act
    ∃ (ψU : U ≅ U) (ψB : B ≅ B),
      (γ[(T).X, U] ≫ ψU.hom = ((T).X ◁ ψU.hom) ≫ γ[(T).X, U]) ∧
      (π ≫ ψB.hom = ψU.hom ≫ π) ∧
      (∀ k, (ψU.hom ≫ ε).left.appTop (AffineSpace.coord S k) =
        ε.left.appTop (AffineSpace.coord S (τ k))) := by
  intro a
  let _ := a.pair.action
  intro U B π ε
  let _ := a.pair.torsorObject.act
  have _ : IsFppfGTorsor (G := (T).X) π := a.pair.torsorObject.isTorsor
  have _ : IsOpenImmersion ε.left := a.pair.isOpen
  let I := ULift.{0} (Fin a.pair.dimension)
  let V : Over S := Over.mk (AffineSpace I S ↘ S)
  obtain ⟨hScale, hRange⟩ := mkStandardStablePair_rankOne_scale_range v d s hc
  -- Step 1: Coordinate permutation on affine space `V`.
  let mkV : Equiv.Perm I → (V ⟶ V) := fun σ =>
    Over.homMk
      (AffineSpace.homOfVector (AffineSpace I S ↘ S) (fun k : I => AffineSpace.coord S (σ k)))
      (AffineSpace.homOfVector_over _ _)
  have hmkV_coord : ∀ (σ : Equiv.Perm I) (k : I),
      (mkV σ).left.appTop (AffineSpace.coord S k) = AffineSpace.coord S (σ k) := fun σ k =>
    AffineSpace.homOfVector_appTop_coord (AffineSpace I S ↘ S)
      (fun k : I => AffineSpace.coord S (σ k)) k
  have hmkV_comp : ∀ σ₁ σ₂ : Equiv.Perm I, mkV σ₁ ≫ mkV σ₂ = mkV (σ₂.trans σ₁) := by
    intro σ₁ σ₂
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · change ((mkV σ₁).left ≫ (mkV σ₂).left) ≫ V.hom = (mkV (σ₂.trans σ₁)).left ≫ V.hom
      rw [Category.assoc, (mkV σ₂).w, (mkV σ₁).w, (mkV (σ₂.trans σ₁)).w]
    · intro k
      calc (mkV σ₁ ≫ mkV σ₂).left.appTop (AffineSpace.coord S k)
          = (mkV σ₁).left.appTop ((mkV σ₂).left.appTop (AffineSpace.coord S k)) := by
            rw [Over.comp_left, Scheme.Hom.comp_appTop]; rfl
        _ = AffineSpace.coord S (σ₁ (σ₂ k)) := by
            rw [hmkV_coord σ₂ k, hmkV_coord σ₁ (σ₂ k)]
        _ = (mkV (σ₂.trans σ₁)).left.appTop (AffineSpace.coord S k) :=
            (hmkV_coord (σ₂.trans σ₁) k).symm
  have hmkV_refl : mkV (Equiv.refl I) = 𝟙 V := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · change (mkV (Equiv.refl I)).left ≫ V.hom = 𝟙 V.left ≫ V.hom
      rw [(mkV (Equiv.refl I)).w, Category.id_comp]
    · intro k
      exact (hmkV_coord (Equiv.refl I) k).trans (by
        rw [Over.id_left, Scheme.Hom.id_appTop]; rfl)
  -- Step 2: Lift `mkV σ` to the open subscheme `U`.
  have hRangeSub : ∀ σ : Equiv.Perm I, Set.range (ε.left ≫ (mkV σ).left) ⊆ Set.range ε.left := by
    intro σ
    rintro _ ⟨u, rfl⟩
    obtain ⟨k, hk⟩ := (hRange (ε.left u)).mp ⟨u, rfl⟩
    refine (hRange _).mpr ⟨σ.symm k, ?_⟩
    change ε.left u ∈ (mkV σ).left ⁻¹ᵁ V.left.basicOpen (AffineSpace.coord S (σ.symm k))
    rw [Scheme.preimage_basicOpen_top, hmkV_coord σ (σ.symm k), Equiv.apply_symm_apply]
    exact hk
  let mkU : Equiv.Perm I → (U ⟶ U) := fun σ =>
    Over.homMk (IsOpenImmersion.lift ε.left (ε.left ≫ (mkV σ).left) (hRangeSub σ)) (by
      have hεw : ε.left ≫ V.hom = U.hom := ε.w
      rw [← hεw, ← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, (mkV σ).w])
  have hmkU_eps : ∀ σ : Equiv.Perm I, mkU σ ≫ ε = ε ≫ mkV σ := fun σ => by
    apply Over.OverMorphism.ext
    exact IsOpenImmersion.lift_fac ε.left (ε.left ≫ (mkV σ).left) (hRangeSub σ)
  have hmkU_comp : ∀ σ₁ σ₂ : Equiv.Perm I, mkU σ₁ ≫ mkU σ₂ = mkU (σ₂.trans σ₁) := by
    intro σ₁ σ₂
    have h : (mkU σ₁ ≫ mkU σ₂) ≫ ε = mkU (σ₂.trans σ₁) ≫ ε := by
      rw [Category.assoc, hmkU_eps σ₂, ← Category.assoc, hmkU_eps σ₁, Category.assoc,
        hmkV_comp, hmkU_eps]
    exact Over.OverMorphism.ext ((cancel_mono ε.left).mp (congrArg CommaMorphism.left h))
  have hmkU_refl : mkU (Equiv.refl I) = 𝟙 U := by
    have h : mkU (Equiv.refl I) ≫ ε = 𝟙 U ≫ ε := by
      rw [hmkU_eps, hmkV_refl, Category.comp_id, Category.id_comp]
    exact Over.OverMorphism.ext ((cancel_mono ε.left).mp (congrArg CommaMorphism.left h))
  let ψU : U ≅ U :=
    { hom := mkU τ
      inv := mkU τ.symm
      hom_inv_id := by rw [hmkU_comp, Equiv.symm_trans_self, hmkU_refl]
      inv_hom_id := by rw [hmkU_comp, Equiv.self_trans_symm, hmkU_refl] }
  -- Step 3: `T`-equivariance of `mkV σ` via affinity of `(T).X ⊗ V`, hence of `mkU σ`.
  have hpbTV : IsPullback (fst (T).X V).left (snd (T).X V).left (T).X.hom V.hom :=
    Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk (fst (T).X V) (snd (T).X V))
      (CartesianMonoidalCategory.tensorProductIsBinaryProduct (T).X V)
  have _ : IsAffineHom V.hom := inferInstanceAs (IsAffineHom (AffineSpace I S ↘ S))
  have _ : IsAffineHom (fst (T).X V).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom) hpbTV.flip inferInstance
  have _ : IsAffine (T).X.left := isAffine_of_isAffineHom (T).X.hom
  have _ : IsAffine ((T).X ⊗ V).left := isAffine_of_isAffineHom (fst (T).X V).left
  let W : Over S := (T).X ⊗ V
  let R : CommRingCat.{0} := Γ(W.left, ⊤)
  let j : Spec R ⟶ W.left := W.left.isoSpec.inv
  let _ : Algebra ℂ R := (Spec.preimage (j ≫ W.hom)).hom.toAlgebra
  let WSpec : Over S := (Spec R).asOver S
  have hbase : j ≫ W.hom = WSpec.hom := (Spec.map_preimage (j ≫ W.hom)).symm
  let isoW : WSpec ⟶ W := Over.homMk j hbase
  have _ : IsIso isoW.left := inferInstanceAs (IsIso W.left.isoSpec.inv)
  let gW : WSpec ⟶ (T).X := isoW ≫ fst (T).X V
  let vW : WSpec ⟶ V := isoW ≫ snd (T).X V
  have hisoW_lift : lift gW vW = isoW := by
    apply hom_ext
    · rw [lift_fst]
    · rw [lift_snd]
  have hmkV_equiv : ∀ σ : Equiv.Perm I,
      γ[(T).X, V] ≫ mkV σ = ((T).X ◁ mkV σ) ≫ γ[(T).X, V] := by
    intro σ
    have h : isoW ≫ (γ[(T).X, V] ≫ mkV σ) = isoW ≫ (((T).X ◁ mkV σ) ≫ γ[(T).X, V]) := by
      apply Over.OverMorphism.ext
      apply AffineSpace.hom_ext
      · change (isoW ≫ γ[(T).X, V] ≫ mkV σ).left ≫ V.hom =
          (isoW ≫ ((T).X ◁ mkV σ) ≫ γ[(T).X, V]).left ≫ V.hom
        rw [(isoW ≫ γ[(T).X, V] ≫ mkV σ).w, (isoW ≫ ((T).X ◁ mkV σ) ≫ γ[(T).X, V]).w]
      · intro k
        have hL : (isoW ≫ γ[(T).X, V] ≫ mkV σ).left.appTop (AffineSpace.coord S k) =
            (lift gW vW ≫ γ[(T).X, V]).left.appTop (AffineSpace.coord S (σ k)) := by
          rw [hisoW_lift, ← Category.assoc, Over.comp_left, Scheme.Hom.comp_appTop]
          change (isoW ≫ γ[(T).X, V]).left.appTop ((mkV σ).left.appTop (AffineSpace.coord S k)) = _
          rw [hmkV_coord σ k]
        have hR : (isoW ≫ ((T).X ◁ mkV σ) ≫ γ[(T).X, V]).left.appTop (AffineSpace.coord S k) =
            (lift gW (vW ≫ mkV σ) ≫ γ[(T).X, V]).left.appTop (AffineSpace.coord S k) := by
          rw [← hisoW_lift, ← Category.assoc, lift_whiskerLeft]
        refine hL.trans (Eq.trans ?_ hR.symm)
        rw [hScale R gW vW (σ k), hScale R gW (vW ≫ mkV σ) k]
        congr 1
        rw [Over.comp_left, Scheme.Hom.comp_appTop]
        change vW.left.appTop (AffineSpace.coord S (σ k)) =
          vW.left.appTop ((mkV σ).left.appTop (AffineSpace.coord S k))
        rw [hmkV_coord σ k]
    exact Over.OverMorphism.ext ((cancel_epi isoW.left).mp (congrArg CommaMorphism.left h))
  have hmkU_equiv : ∀ σ : Equiv.Perm I,
      γ[(T).X, U] ≫ mkU σ = ((T).X ◁ mkU σ) ≫ γ[(T).X, U] := by
    intro σ
    have h : (γ[(T).X, U] ≫ mkU σ) ≫ ε = (((T).X ◁ mkU σ) ≫ γ[(T).X, U]) ≫ ε := by
      have heq_eps : γ[(T).X, U] ≫ ε = ((T).X ◁ ε) ≫ γ[(T).X, V] :=
        a.pair.openTorsor.isEquivariant.smul_hom
      calc (γ[(T).X, U] ≫ mkU σ) ≫ ε
          = γ[(T).X, U] ≫ (ε ≫ mkV σ) := by rw [Category.assoc, hmkU_eps σ]
        _ = ((T).X ◁ ε) ≫ (γ[(T).X, V] ≫ mkV σ) := by rw [← Category.assoc, heq_eps, Category.assoc]
        _ = ((T).X ◁ (ε ≫ mkV σ)) ≫ γ[(T).X, V] := by
            rw [hmkV_equiv σ, ← Category.assoc, whiskerLeft_comp]
        _ = ((T).X ◁ (mkU σ ≫ ε)) ≫ γ[(T).X, V] := by rw [← hmkU_eps σ]
        _ = ((T).X ◁ mkU σ) ≫ (((T).X ◁ ε) ≫ γ[(T).X, V]) := by
            rw [whiskerLeft_comp, Category.assoc]
        _ = (((T).X ◁ mkU σ) ≫ γ[(T).X, U]) ≫ ε := by rw [← heq_eps, Category.assoc]
    exact Over.OverMorphism.ext ((cancel_mono ε.left).mp (congrArg CommaMorphism.left h))
  -- Step 4: Descend `mkU τ` and `mkU τ.symm` along the fppf torsor `π : U ⟶ B`.
  have hdesc : ∀ σ : Equiv.Perm I, ∃! f : B ⟶ B, π ≫ f = mkU σ ≫ π := fun σ =>
    IsFppfGTorsor.existsUnique_descend (G := (T).X) π (mkU σ ≫ π) (by
      rw [← Category.assoc, hmkU_equiv σ, Category.assoc,
        IsFppfGTorsor.actOver (G := (T).X) (π := π), ← Category.assoc, whiskerLeft_snd,
        Category.assoc])
  obtain ⟨fB, hfB, _⟩ := hdesc τ
  obtain ⟨gB, hgB, _⟩ := hdesc τ.symm
  have _ : Flat π.left := IsFppfGTorsor.isFlat (G := (T).X) (π := π)
  have _ : Surjective π.left := IsFppfGTorsor.isSurjective (G := (T).X) (π := π)
  have _ : Epi π.left := Flat.epi_of_flat_of_surjective π.left
  let ψB : B ≅ B :=
    { hom := fB
      inv := gB
      hom_inv_id := by
        have h : π ≫ (fB ≫ gB) = π ≫ 𝟙 B := by
          rw [← Category.assoc, hfB, Category.assoc, hgB, ← Category.assoc, hmkU_comp,
            Equiv.symm_trans_self, hmkU_refl, Category.id_comp, Category.comp_id]
        exact Over.OverMorphism.ext ((cancel_epi π.left).mp (congrArg CommaMorphism.left h))
      inv_hom_id := by
        have h : π ≫ (gB ≫ fB) = π ≫ 𝟙 B := by
          rw [← Category.assoc, hgB, Category.assoc, hfB, ← Category.assoc, hmkU_comp,
            Equiv.self_trans_symm, hmkU_refl, Category.id_comp, Category.comp_id]
        exact Over.OverMorphism.ext ((cancel_epi π.left).mp (congrArg CommaMorphism.left h)) }
  refine ⟨ψU, ψB, hmkU_equiv τ, hfB, fun k => ?_⟩
  change (mkU τ ≫ ε).left.appTop (AffineSpace.coord S k) = _
  rw [hmkU_eps τ, Over.comp_left, Scheme.Hom.comp_appTop]
  change ε.left.appTop ((mkV τ).left.appTop (AffineSpace.coord S k)) = _
  rw [hmkV_coord τ k]

/-- Given two algebraic associated-bundle presentations `(Y₁, cover₁)` and `(Y₂, cover₂)` over the
same rank-one torus torsor `π : U ⟶ B` with Borel charts `(coordinates₁, eB₁, eY₁)` and
`(coordinates₂, eB₂, eY₂)`, if a `T`-equivariant torsor automorphism `(ψU, ψB)` intertwines
`coordinates₁` with `coordinates₂`, then any map `u : Fin m → Fin k` of marking sets induces a
scheme morphism of evaluation products over `Spec ℂ` whose analytification strictly preserves the
base projection and reindexes the marked projections along `u`. -/
theorem borelEvaluationProjections_comparison_of_torsor_iso
    {s k m : ℕ} {U X B : Over S} [ModObj (T).X U] {actX : (T).X ⊗ X ⟶ X}
    [MulAction ℂˣ (ComplexPoint X)]
    {π : U ⟶ B} [IsFppfGTorsor (G := (T).X) π]
    {Y₁ Y₂ : Over B.left}
    {cover₁ : U ⊗ X ⟶ (Over.map B.hom).obj Y₁}
    {cover₂ : U ⊗ X ⟶ (Over.map B.hom).obj Y₂}
    {coordinates₁ coordinates₂ : ComplexPoint U ≃ₜ Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)}
    {eB₁ eB₂ : ComplexPoint B ≃ₜ borelApproximation PUnit.{1} s}
    {eY₁ : ComplexPoint ((Over.map B.hom).obj Y₁) ≃ₜ borelApproximation (ComplexPoint X) s}
    {eY₂ : ComplexPoint ((Over.map B.hom).obj Y₂) ≃ₜ borelApproximation (ComplexPoint X) s}
    (hChart₁ : BorelAssociatedBundleChart s U X B Y₁ π cover₁ coordinates₁ eB₁ eY₁)
    (hChart₂ : BorelAssociatedBundleChart s U X B Y₂ π cover₂ coordinates₂ eB₂ eY₂)
    (hAss₁ : IsAlgebraicAssociatedBundle γ[(T).X, U] actX π Y₁ cover₁)
    (hAss₂ : IsAlgebraicAssociatedBundle γ[(T).X, U] actX π Y₂ cover₂)
    (ψU : U ≅ U) (ψB : B ≅ B)
    (hEquiv : γ[(T).X, U] ≫ ψU.hom = ((T).X ◁ ψU.hom) ≫ γ[(T).X, U])
    (hBase : π ≫ ψB.hom = ψU.hom ≫ π)
    (hCoord : ∀ u : ComplexPoint U, coordinates₂ (Point.map ψU.hom u) = coordinates₁ u)
    (u : Fin m → Fin k) :
    ∃ c : (Over.map B.hom).obj (∏ᶜ fun _ : Fin k => Y₁) ⟶
          (Over.map B.hom).obj (∏ᶜ fun _ : Fin m => Y₂),
      complexAnalytification.map c ≫ (geometricBorelEvaluationProjections s m B Y₂ eB₂ eY₂).1 =
        (geometricBorelEvaluationProjections s k B Y₁ eB₁ eY₁).1 ∧
      ∀ i : Fin m,
        complexAnalytification.map c ≫ (geometricBorelEvaluationProjections s m B Y₂ eB₂ eY₂).2 i =
          (geometricBorelEvaluationProjections s k B Y₁ eB₁ eY₁).2 (u i) := by
  obtain ⟨hpb₂, hInv₂⟩ := (isAlgebraicAssociatedBundle_iff _ _ _ _ _).mp hAss₂
  -- Twist the structure map of `Y₂` by `ψB.inv` so the pulled-back cover lies over `B` via `𝟙 B`.
  let Y₂' : Over B.left := Over.mk (Y₂.hom ≫ ψB.inv.left)
  let eY₂' : (Over.map B.hom).obj Y₂ ⟶ (Over.map B.hom).obj Y₂' :=
    Over.homMk (𝟙 Y₂.left) (by
      change 𝟙 Y₂.left ≫ ((Y₂.hom ≫ ψB.inv.left) ≫ B.hom) = Y₂.hom ≫ B.hom
      rw [Category.id_comp, Category.assoc, ψB.inv.w])
  let g : U ⊗ X ⟶ (Over.map B.hom).obj Y₂' := (ψU.hom ▷ X) ≫ cover₂ ≫ eY₂'
  have hgB : g ≫ (Over.homMk Y₂'.hom rfl : (Over.map B.hom).obj Y₂' ⟶ B) = fst U X ≫ π := by
    have hcov₂ : cover₂.left ≫ Y₂.hom = (fst U X).left ≫ π.left :=
      congrArg CommaMorphism.left hpb₂.w
    have hfst : (ψU.hom ▷ X).left ≫ (fst U X).left = (fst U X).left ≫ ψU.hom.left :=
      congrArg CommaMorphism.left (whiskerRight_fst ψU.hom X)
    have hbase' : ψU.hom.left ≫ π.left = π.left ≫ ψB.hom.left :=
      (congrArg CommaMorphism.left hBase).symm
    have hinv' : ψB.hom.left ≫ ψB.inv.left = 𝟙 B.left :=
      congrArg CommaMorphism.left ψB.hom_inv_id
    apply Over.OverMorphism.ext
    calc ((ψU.hom ▷ X).left ≫ cover₂.left ≫ 𝟙 Y₂.left) ≫ (Y₂.hom ≫ ψB.inv.left)
        = (ψU.hom ▷ X).left ≫ (cover₂.left ≫ Y₂.hom) ≫ ψB.inv.left := by
          rw [show cover₂.left ≫ 𝟙 Y₂.left = cover₂.left from Category.comp_id _,
            Category.assoc, Category.assoc]
      _ = ((ψU.hom ▷ X).left ≫ (fst U X).left) ≫ π.left ≫ ψB.inv.left := by
          rw [hcov₂, Category.assoc, ← Category.assoc (ψU.hom ▷ X).left]
      _ = (fst U X).left ≫ (ψU.hom.left ≫ π.left) ≫ ψB.inv.left := by
          rw [hfst, Category.assoc, Category.assoc]
      _ = (fst U X).left ≫ π.left ≫ (ψB.hom.left ≫ ψB.inv.left) := by
          rw [hbase', Category.assoc]
      _ = (fst U X).left ≫ π.left := by rw [hinv', Category.comp_id]
  have hgInv : lift ((T).X ◁ fst U X ≫ γ[(T).X, U]) ((T).X ◁ snd U X ≫ actX) ≫ g =
      snd (T).X (U ⊗ X) ≫ g := by
    have hcomm :
        lift ((T).X ◁ fst U X ≫ γ[(T).X, U]) ((T).X ◁ snd U X ≫ actX) ≫ (ψU.hom ▷ X) =
          ((T).X ◁ (ψU.hom ▷ X)) ≫
            lift ((T).X ◁ fst U X ≫ γ[(T).X, U]) ((T).X ◁ snd U X ≫ actX) := by
      apply hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, Category.assoc, hEquiv,
          Category.assoc, lift_fst, ← Category.assoc, ← Category.assoc, ← whiskerLeft_comp,
          ← whiskerLeft_comp, whiskerRight_fst]
      · rw [Category.assoc, whiskerRight_snd, lift_snd, Category.assoc, lift_snd, ← Category.assoc,
          ← whiskerLeft_comp, whiskerRight_snd]
    dsimp [g]
    rw [← Category.assoc, ← Category.assoc, hcomm, Category.assoc, Category.assoc,
      ← Category.assoc _ cover₂, hInv₂, ← Category.assoc, whiskerLeft_snd_assoc, Category.assoc,
      Category.assoc]
  obtain ⟨φ, hφ, _⟩ := isAlgebraicAssociatedBundle_existsUnique_hom hAss₁ g hgB hgInv
  have hφ_base : φ.left ≫ Y₂.hom = Y₁.hom ≫ ψB.hom.left := by
    have hw : φ.left ≫ Y₂.hom ≫ ψB.inv.left = Y₁.hom := φ.w
    calc φ.left ≫ Y₂.hom
        = φ.left ≫ Y₂.hom ≫ (ψB.inv ≫ ψB.hom).left := by
          rw [ψB.inv_hom_id, Over.id_left, Category.comp_id]
      _ = (φ.left ≫ Y₂.hom ≫ ψB.inv.left) ≫ ψB.hom.left := by
          rw [Over.comp_left, Category.assoc, Category.assoc]
      _ = Y₁.hom ≫ ψB.hom.left := by rw [hw]
  let φS : (Over.map B.hom).obj Y₁ ⟶ (Over.map B.hom).obj Y₂ :=
    Over.homMk φ.left (by
      change φ.left ≫ (Y₂.hom ≫ B.hom) = Y₁.hom ≫ B.hom
      rw [← Category.assoc, hφ_base, Category.assoc, ψB.hom.w])
  have hφS_cover : cover₁ ≫ φS = (ψU.hom ▷ X) ≫ cover₂ := by
    apply Over.OverMorphism.ext
    have h1 := congrArg CommaMorphism.left hφ
    dsimp [g, eY₂'] at h1
    rw [Category.comp_id] at h1
    exact h1
  -- Exact chart agreement on `B` and `Y₁ → Y₂`.
  have heB : ∀ b : ComplexPoint B, eB₂ (Point.map ψB.hom b) = eB₁ b := by
    intro b
    have hrep : ∃ (v : Units.nonZeroSubMul ℂ (Fin (s + 1) → ℂ)) (p : PUnit.{1}),
        eB₁ b = TauCeti.BalancedProduct.mk ℂˣ v p :=
      TauCeti.BalancedProduct.ind (fun v p => ⟨v, p, rfl⟩) (eB₁ b)
    obtain ⟨v, p, hv⟩ := hrep
    cases p
    let u₀ := coordinates₁.symm v
    have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hChart₁).2 u₀
    have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hChart₂).2
      (Point.map ψU.hom u₀)
    have hb : Point.map π u₀ = b := by
      apply eB₁.injective
      rw [h1.1, hv, show coordinates₁ u₀ = v from coordinates₁.apply_symm_apply v]
    rw [← hb, ← Point.map_comp_apply, hBase, Point.map_comp_apply, h2.1, hCoord u₀, h1.1]
  have heY : ∀ y : ComplexPoint ((Over.map B.hom).obj Y₁), eY₂ (Point.map φS y) = eY₁ y := by
    intro y
    obtain ⟨u₀, x₀, rfl⟩ := BorelAssociatedBundleChart.cover_surjective hChart₁ y
    have h1 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hChart₁).2 u₀
    have h2 := ((borelAssociatedBundleChart_iff _ _ _ _ _ _ _ _ _ _).mp hChart₂).2
      (Point.map ψU.hom u₀)
    have hpt : Point.map (ψU.hom ▷ X) (lift u₀ x₀) = lift (Point.map ψU.hom u₀) x₀ := by
      change lift u₀ x₀ ≫ (ψU.hom ▷ X) = lift (u₀ ≫ ψU.hom) x₀
      rw [lift_whiskerRight]
    rw [← Point.map_comp_apply, hφS_cover, Point.map_comp_apply, hpt, h2.2 x₀, hCoord u₀, h1.2 x₀]
  -- Build the comparison morphism of evaluation products over `Spec ℂ`.
  let P₁ : Over B.left := ∏ᶜ fun _ : Fin k => Y₁
  let P₂ : Over B.left := ∏ᶜ fun _ : Fin m => Y₂
  let proj : ∀ i : Fin m, (Over.map ψB.hom.left).obj P₁ ⟶ Y₂ := fun i =>
    Over.homMk ((Pi.π (fun _ : Fin k => Y₁) (u i)).left ≫ φ.left) (by
      change ((Pi.π (fun _ : Fin k => Y₁) (u i)).left ≫ φ.left) ≫ Y₂.hom = P₁.hom ≫ ψB.hom.left
      rw [Category.assoc, hφ_base, ← Category.assoc, (Pi.π (fun _ : Fin k => Y₁) (u i)).w])
  let cOverB : (Over.map ψB.hom.left).obj P₁ ⟶ P₂ := Pi.lift proj
  let c : (Over.map B.hom).obj P₁ ⟶ (Over.map B.hom).obj P₂ :=
    Over.homMk cOverB.left (by
      change cOverB.left ≫ (P₂.hom ≫ B.hom) = P₁.hom ≫ B.hom
      rw [← Category.assoc, cOverB.w]
      change (P₁.hom ≫ ψB.hom.left) ≫ B.hom = P₁.hom ≫ B.hom
      rw [Category.assoc, ψB.hom.w])
  refine ⟨c, ?_, fun i => ?_⟩
  · have hcB : c ≫ (Over.homMk P₂.hom rfl : (Over.map B.hom).obj P₂ ⟶ B) =
        (Over.homMk P₁.hom rfl : (Over.map B.hom).obj P₁ ⟶ B) ≫ ψB.hom := by
      apply Over.OverMorphism.ext
      exact cOverB.w
    ext x
    refine (geometricBorelEvaluationProjections_fst_apply s m B Y₂ eB₂ eY₂ (Point.map c x)).trans ?_
    refine Eq.trans ?_ (geometricBorelEvaluationProjections_fst_apply s k B Y₁ eB₁ eY₁ x).symm
    rw [← Point.map_comp_apply, hcB, Point.map_comp_apply]
    exact heB _
  · have hcProj : c ≫ (Over.map B.hom).map (Pi.π (fun _ : Fin m => Y₂) i) =
        (Over.map B.hom).map (Pi.π (fun _ : Fin k => Y₁) (u i)) ≫ φS := by
      have h := congrArg CommaMorphism.left (Pi.lift_comp_π proj i)
      exact Over.OverMorphism.ext h
    ext x
    refine (geometricBorelEvaluationProjections_snd_apply s m B Y₂ eB₂ eY₂ i (Point.map c x)).trans ?_
    refine Eq.trans ?_ (geometricBorelEvaluationProjections_snd_apply s k B Y₁ eB₁ eY₁ (u i) x).symm
    rw [← Point.map_comp_apply, hcProj, Point.map_comp_apply]
    exact heY _

end HodgeAtoms
