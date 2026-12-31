module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_contracted_class
public section
set_option linter.style.haveILetI false
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
attribute [local instance]
  instAdditiveSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingModulePullback
  instHasLeftDerivedFunctorHomotopyCategoryIntSheafOfModulesAlgebraicSpaceEtaleObjectToSchPseudofunctorEtaleRingCatSheafStructureSheafCommRingUpDerivedCategoryCompMapHomotopyCategoryModulePullbackQhQuasiIso
local notation "L(" f "," hX "," hY ")" => dmStackDerivedPullback f hX hY
local notation "M(" f "," hX "," hY ")" =>
  pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hX hY)
set_option synthInstance.maxSize 512
open Functor.LaxMonoidal Functor.OplaxMonoidal

/-- A trace class pulled to a further curve is determined by its second
factor after the single comparisons and the test coevaluation identity. -/
theorem traceKernel_pulled_trace_class
    {Y P X : StackInGroupoids.{0}} (f : StackInGroupoids.Hom P Y)
    (v : StackInGroupoids.Hom X P) (hY : IsDeligneMumford Y)
    (hP : IsDeligneMumford P) (hX : IsDeligneMumford X)
    (Ω TY : DifferentialStackModules Y) (N : DifferentialStackModules P)
    (J : DifferentialStackModules X) (i : ℤ)
    [ExactPairing ((S₀[Y]).obj TY) ((S₀[Y]).obj Ω)] :
    let F := L(f,hY,hP)
    let H := L(v,hP,hX)
    let G := L(v.vcomp f,hY,hX)
    letI : F.Braided := M(f,hY,hP)
    letI : H.Braided := M(v,hP,hX)
    letI : G.Braided := M(v.vcomp f,hY,hX)
    let φ := inducedEtaleRingedToposMorphism v hP hX
    let R := modulePullback (Ret[P]) (Ret[X]) φ
    letI := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[X]) φ
    letI := modulePullbackMonoidal (Ret[P]) (Ret[X]) φ
    let W := dmModulePullbackObj hY hP f TY
    let W' := dmModulePullbackObj hY hX (v.vcomp f) TY
    let U := (S₀[Y]).obj TY
    let D := (S₀[Y]).obj Ω
    let V := (S₀[P]).obj W
    let p := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 TY
    let a := (etaleModuleCompIso f v hY hP hX).inv.app TY
    let p' := ringedToposSinglePullbackComparison
      (inducedEtaleRingedToposMorphism (v.vcomp f) hY hX) 0 TY
    let S := DerivedCategory.singleFunctor (DifferentialStackModules X) i
    let T := DerivedCategory.singleFunctor (DifferentialStackModules P) i
    let σ := (dmDerivedPullbackCompIso f v hY hP hX).hom
    ∀ (A : DerivedCategory (DifferentialStackModules P)) [ExactPairing V A]
      (q : F.obj D ⟶ A) (b : A ⟶ T.obj N) (l : R.obj N ⟶ J)
      (hW : _root_.Flat.{1} (Ret[P]) W) (hW' : _root_.Flat.{1} (Ret[X]) W'),
    let c := (flatSingleTensorComparison (Ret[P]) W hW i).choose_spec.choose
    let c' := (flatSingleTensorComparison (Ret[X]) W' hW' i).choose_spec.choose
    letI := G.mapExactPairing U D
    ∀ (z : 𝟙_ (DerivedCategory (DifferentialStackModules P)) ⟶ T.obj (W ⊗ N))
      (m : G.obj D ⟶ S.obj J) (y : (S₀[X]).obj (𝟙_ (DifferentialStackModules X)) ⟶ S.obj (W' ⊗ J)),
    η_ V A = ε F ≫ F.map (η_ U D) ≫ δ F U D ≫ (p ⊗ₘ q) →
    z = η_ V A ≫ V ◁ b ≫ c.hom.app N →
    σ.app D ≫ H.map q ≫ H.map b ≫ ringedToposSinglePullbackComparison φ i N ≫ S.map l = m →
    η_ (G.obj U) (G.obj D) ≫ (p' ⊗ₘ m) ≫ c'.hom.app J = (etaleDerivedTensorUnitIso X).hom ≫ y →
    ((etaleDerivedTensorUnitIso X).inv ≫ ε H ≫ H.map z ≫
      ringedToposSinglePullbackComparison φ i (W ⊗ N)) ≫ S.map (δ R W N ≫ (a ⊗ₘ l)) = y := by
  intro F H G φ R W W' U D V p a p' S T σ A pair q b l hW hW' c c' z m y h hz hm hy
  subst z m
  have e := traceKernel_pull_contracted_class f v hY hP hX Ω TY N J i A q b l hW hW' h
  rw [Category.assoc, Category.assoc, Category.assoc, e, hy, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
