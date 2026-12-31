module
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transported_coevaluation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.curve_boundary_factor
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

set_option synthInstance.maxSize 512

open CategoryTheory.Limits
attribute [local irreducible] inducedEtaleRingedToposMorphism Sheaf.modulePullback
  Sheaf.modulePullbackDirectImageAdjunction ringedToposTotalLeftPullback
  dmDerivedPullbackCompIso dmEtaleDerivedTwoMorphism
set_option cleanup.letToHave false
/-- A negative cotangent boundary contracted by a pulled coevaluation gives the
ordinary tensor boundary when the coefficient map changes sign. -/
theorem traceKernel_signed_contraction
    {Y D : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    {f₀ f : StackInGroupoids.Hom D Y}
    (κ : (show D.toSchPseudofunctor ⟶ Y.toSchPseudofunctor from f₀) ≅ f)
    (Ω : DifferentialStackModules Y)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y]))
      ((ihom Ω).obj (𝟙_ (DifferentialStackModules Y)))) :
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let S := DerivedCategory.singleFunctor (DifferentialStackModules Y) 0
    let T := DerivedCategory.singleFunctor (DifferentialStackModules D) 0
    let g := inducedEtaleRingedToposMorphism f hY hD
    let F := modulePullback (Ret[Y]) (Ret[D]) g
    let L := dmStackDerivedPullback f hY hD
    let W := F.obj TY
    let N := F.obj Ω
    let m : L.obj (S.obj Ω) ⟶ T.obj N := ringedToposSinglePullbackComparison g 0 Ω
    let v : L.obj (S.obj TY) ⟶ T.obj W := ringedToposSinglePullbackComparison g 0 TY
    letI := modulePullbackMonoidal (Ret[Y]) (Ret[D]) g
    letI : L.Braided := pullback_symmetric_monoidal _ _ g
    letI := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
    letI := L.mapExactPairing (S.obj TY) (S.obj Ω)
    let A := DifferentialStackModules D
    let R := DerivedCategory.singleFunctor A (-1)
    let e := (etaleModuleTwoIso κ hY hD).app Ω
    let a := (dmEtaleDerivedTwoMorphism hY hD κ).app (S.obj Ω)
    let g₀ := inducedEtaleRingedToposMorphism f₀ hY hD
    let N₀ := dmModulePullbackObj hY hD f₀ Ω
    let m₀ := ringedToposSinglePullbackComparison g₀ 0 Ω
    let sh := ((DerivedCategory.singleFunctors A).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
    ∀ (hW : _root_.Flat.{1} (Ret[D]) W) {I M B : A}
      (l : I ⟶ M) (q : M ⟶ N₀) (h₀ : l ≫ q = 0)
      (hE : (ShortComplex.mk l q h₀).ShortExact)
      (n : L.obj (S.obj Ω) ⟶ R.obj I)
      (c : B ⟶ W ⊗ I) {P Q : Der[D]} (x : 𝟙_ (Der[D]) ⟶ P)
      (y : P ⟶ Q) (z : Q ⟶ R.obj B),
      a.hom ≫ n = -(m₀ ≫ hE.singleδ ≫ sh.app I) →
      x ≫ y ≫ z ≫ R.map c = η_ (L.obj (S.obj TY)) (L.obj (S.obj Ω)) ≫
        (v ⊗ₘ n) ≫ (flatSingleTensorComparison (Ret[D]) W hW (-1)).choose_spec.choose.hom.app I →
      ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y)) ∧
      ∃ (h₁ : W ◁ l ≫ W ◁ q = 0)
        (hN : (ShortComplex.mk (W ◁ l) (W ◁ q) h₁).ShortExact),
      ((etaleDerivedTensorUnitIso D).inv ≫ x ≫ y ≫ z) ≫ R.map (-c) =
        (T.map (@ExactPairing.coevaluation _ _ _ W N₀
          (by letI := p; letI := F.mapExactPairing TY Ω; exact exactPairingCongrRight e)) ≫
          hN.singleδ) ≫ sh.app (W ⊗ I) := by
  intro TY S T g F L W N m v A R e a g₀ N₀ m₀ sh hW I M B l q h₀ hE n c P Q x y z hn hx
  have ht : a.hom ≫ m = m₀ ≫ T.map e.hom := dmTraceKernel_singleTwoAtDegree hY hD κ 0 Ω
  have transfer {A B Z : Der[D]} {I N : DifferentialStackModules D}
      (a : A ≅ B) (u : I ≅ N) (r : A ⟶ T.obj I) (s : B ⟶ T.obj N)
      (v : B ⟶ Z) (δ : T.obj I ⟶ Z)
      (he : a.hom ≫ s = r ≫ T.map u.hom) (hv : a.hom ≫ v = -(r ≫ δ)) :
      -v = s ≫ T.map u.inv ≫ δ := by
    apply (cancel_epi a.hom).mp
    erw [Preadditive.comp_neg, hv, neg_neg, ← Category.assoc _ s, he, Category.assoc,
      ← Category.assoc (T.map u.hom), ← T.map_comp, u.hom_inv_id, T.map_id, Category.id_comp]
  have hs := transfer a e m₀ m n (hE.singleδ ≫ sh.app I) ht hn
  letI : PreservesFiniteLimits (tensorLeft W) := hW.1
  letI : PreservesFiniteColimits (tensorLeft W) := hW.2
  have h₁ : W ◁ l ≫ W ◁ q = 0 := ((ShortComplex.mk l q h₀).map (tensorLeft W)).zero
  have hN : (ShortComplex.mk (W ◁ l) (W ◁ q) h₁).ShortExact := hE.map_of_exact (tensorLeft W)
  obtain ⟨p,hp,h⟩ := traceKernel_transported_coevaluation hY hD f Ω hΩ hTY
  refine ⟨p,hp,h₁,hN,?_⟩
  dsimp only at h
  have hb := h hW e l q h₀ hE h₁ hN
  letI : L.Braided := pullback_symmetric_monoidal _ _ g
  letI := (traceKernel_single_pairing (X := Y) Ω hΩ hTY).choose
  letI := L.mapExactPairing (S.obj TY) (S.obj Ω)
  let U := L.obj (S.obj TY)
  letI : HasRightDual U := { rightDual := L.obj (S.obj Ω), exact := L.mapExactPairing (S.obj TY) (S.obj Ω) }
  letI : (tensorLeft U).Additive := (tensorLeft U).additive_of_preserves_binary_products
  have htens : v ⊗ₘ (-n) = -(v ⊗ₘ n) := by
    have hh : U ◁ (-n) = -(U ◁ n) := (tensorLeft U).map_neg (f := n)
    erw [tensorHom_def', tensorHom_def', hh, Preadditive.neg_comp]
  erw [Category.assoc, Category.assoc, Category.assoc, R.map_neg, Preadditive.comp_neg,
    Preadditive.comp_neg, Preadditive.comp_neg, hx, ← Preadditive.comp_neg,
    ← Preadditive.neg_comp, ← htens, hs, hb, Iso.inv_hom_id_assoc]
  rfl

end HodgeAtoms.Stack
