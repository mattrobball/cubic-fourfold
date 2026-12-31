module
public import TauCeti.CategoryTheory.Monoidal.Rigid.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coevaluation_boundary
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.transported_boundary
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
/-- Contracting the connecting morphism of an extension of the pulled
cotangent bundle gives the boundary of the pulled coevaluation transported along the quotient isomorphism. -/
theorem traceKernel_transported_coevaluation
    {Y D : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (hD : IsDeligneMumford D)
    (f : StackInGroupoids.Hom D Y)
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
    ∃ p : ExactPairing TY Ω, @ExactPairing.evaluation _ _ _ TY Ω p =
        (ihom.ev Ω).app (𝟙_ (DifferentialStackModules Y)) ∧
      let A := DifferentialStackModules D
      let sh := ((DerivedCategory.singleFunctors A).shiftIso (1 : ℤ) (-1) 0 (by decide)).hom
      ∀ (hW : _root_.Flat.{1} (Ret[D]) W) {I M N' : A} (e : N' ≅ N)
        (l : I ⟶ M) (q : M ⟶ N') (h₀ : l ≫ q = 0)
        (hE : (ShortComplex.mk l q h₀).ShortExact) (h₁ : W ◁ l ≫ W ◁ q = 0)
        (hN : (ShortComplex.mk (W ◁ l) (W ◁ q) h₁).ShortExact),
        η_ (L.obj (S.obj TY)) (L.obj (S.obj Ω)) ≫
          (v ⊗ₘ (m ≫ T.map e.inv ≫ hE.singleδ ≫ sh.app I)) ≫
          (flatSingleTensorComparison (Ret[D]) W hW (-1)).choose_spec.choose.hom.app I =
        (etaleDerivedTensorUnitIso D).hom ≫
          (T.map (@ExactPairing.coevaluation _ _ _ W N'
            (by letI := p; letI := F.mapExactPairing TY Ω; exact exactPairingCongrRight e)) ≫
          hN.singleδ) ≫ sh.app (W ⊗ I) := by
  intro TY S T g F L W N m v
  obtain ⟨p,hp,h⟩ := traceKernel_coevaluation_boundary hY hD f Ω hΩ hTY
  refine ⟨p,hp,?_⟩
  intro A sh hW I M N' e l q h₀ hE h₁ hN
  letI := modulePullbackMonoidal (Ret[Y]) (Ret[D]) g
  letI := p
  letI := F.mapExactPairing TY Ω
  rw [TauCeti.exactPairingCongrRight_coevaluation (X := W) e,
    Functor.mapExactPairing_coevaluation (F := F) TY Ω, T.map_comp,
    Category.assoc (T.map _)]
  refine traceKernel_transported_boundary (A := DifferentialStackModules D) (W := W) e l q h₀ hE h₁ hN
    _ v m _ _ _ ?_
  dsimp only [W, N, L, m, v, S, T, sh, A, TY, F, g] at h ⊢
  with_reducible exact h hW l

end HodgeAtoms.Stack
