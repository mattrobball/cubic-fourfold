module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.eval_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.zero_contract

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] HasDerivedCategory.standard _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)



open TauCeti.SheafOfModules (ringCatSheaf)

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image


local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

/-- Factor evaluation of a degree-zero test through the transported dual tensor
and the ordinary map on the test curve. -/
theorem dmTraceKernel_zero_section
    {Y' U D X : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y') (hU : IsDeligneMumford U)
    (hD : IsDeligneMumford D) (hT : IsDeligneMumford X)
    (F : StackInGroupoids.Hom U Y') (r : StackInGroupoids.Hom D U)
    (t : StackInGroupoids.Hom D X)
    (Ω TY : DifferentialStackModules Y') (J : DifferentialStackModules X)
    (hΩ : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) Ω)
    (hTY : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[Y'])) TY)
    [pairY : ExactPairing ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj TY)
      ((DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω)] :
    let Lr := dmStackDerivedPullback r hU hD
    let Lt := dmStackDerivedPullback t hT hD
    let f := r.vcomp F
    let L := dmStackDerivedPullback f hY hD
    let W := dmModulePullbackObj hY hD f TY
    let N := dmModulePullbackObj hY hD f Ω
    let M := dmModulePullbackObj hT hD t J
    let A := (S₀[U]).obj (dmModulePullbackObj hY hU F Ω)
    let Z := (S₀[Y']).obj Ω
    let V := (S₀[Y']).obj TY
    let d : L.obj Z ⟶ Lr.obj A :=
      (dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose hY hU hD F r).hom.app Z ≫
        Lr.map (ringedToposSinglePullbackComparison
          (inducedEtaleRingedToposMorphism F hY hU) 0 Ω)
    let m : L.obj Z ⟶ (S₀[D]).obj N :=
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hD) 0 Ω
    let v : L.obj V ⟶ (S₀[D]).obj W :=
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hD) 0 TY
    let j : Lt.obj ((S₀[X]).obj J) ⟶ (S₀[D]).obj M :=
      ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism t hT hD) 0 J
    ∀ (β : Lr.obj A ⟶ Lt.obj ((S₀[X]).obj J))
      (hW : _root_.Flat.{1} (Ret[D]) W),
    let c : (S₀[D]) ⋙ tensorLeft ((S₀[D]).obj W) ≅ tensorLeft W ⋙ (S₀[D]) :=
      (flatSingleTensorComparison (Ret[D]) W hW 0).choose_spec.choose
    letI : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hD)
    letI := L.mapExactPairing V Z
    letI : ExactPairing ((S₀[D]).obj W) (Lr.obj A) :=
      (@traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY).choose
    ∃ φ : N ⟶ M, m ≫ (S₀[D]).map φ = d ≫ β ≫ j ∧
      tensorLeftHomEquiv (𝟙_ Der[D]) ((S₀[D]).obj W) (Lr.obj A) (Lt.obj ((S₀[X]).obj J))
        ((ρ_ (Lr.obj A)).hom ≫ β) ≫ (S₀[D]).obj W ◁ j ≫ c.hom.app M =
        η_ (L.obj V) (L.obj Z) ≫ L.obj V ◁ m ≫ v ▷ (S₀[D]).obj N ≫
          c.hom.app N ≫ (S₀[D]).map (W ◁ φ) := by
  intro Lr Lt f L W N M A Z V d m v j β hW c
  letI : L.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hD)
  letI := L.mapExactPairing V Z
  obtain ⟨φ, hφ, -⟩ := dmTraceKernel_zero_map hY hU hD hT F r t Ω J hΩ β
  refine ⟨φ, hφ, ?_⟩
  let a := @traceKernel_test_pairing Y' U D F r hY hU hD Ω TY hΩ hTY pairY
  letI : ExactPairing ((S₀[D]).obj W) (Lr.obj A) := a.choose
  exact traceKernel_zero_contract (S₀[D]) (η_ (L.obj V) (L.obj Z)) v d m j c β φ
    a.choose_spec hφ

end HodgeAtoms.Stack
