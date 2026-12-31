module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_composition_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.total_pullback_two_morphism_monoidal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pull_contract
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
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

@[blueprint "HodgeAtoms.Stack.traceKernel_pull_contracted_class"]
theorem traceKernel_pull_contracted_class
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
    η_ V A = ε F ≫ F.map (η_ U D) ≫ δ F U D ≫ (p ⊗ₘ q) →
    ε H ≫ H.map (η_ V A ≫ V ◁ b ≫ c.hom.app N) ≫
      ringedToposSinglePullbackComparison φ i (W ⊗ N) ≫ S.map (δ R W N ≫ (a ⊗ₘ l)) =
    η_ (G.obj U) (G.obj D) ≫ (p' ⊗ₘ (σ.app D ≫ H.map q ≫ H.map b ≫
      ringedToposSinglePullbackComparison φ i N ≫ S.map l)) ≫ c'.hom.app J := by
  intro F H G
  letI : F.Braided := M(f,hY,hP)
  letI : H.Braided := M(v,hP,hX)
  letI : G.Braided := M(v.vcomp f,hY,hX)
  intro φ R
  letI := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[X]) φ
  letI := modulePullbackMonoidal (Ret[P]) (Ret[X]) φ
  intro W W' U D V p a p' S T σ A pair q b l hW hW' c c'
  letI := G.mapExactPairing U D
  intro h
  haveI hσ : NatTrans.IsMonoidal σ := by
    dsimp only [σ]
    rw [← dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2 hY hP hX f v]
    obtain ⟨i, hi⟩ := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.1 hY hP hX f v
    rw [hi, Iso.trans_hom]
    let φ := inducedEtaleRingedToposMorphism f hY hP
    let ψ := inducedEtaleRingedToposMorphism v hP hX
    let ma : L(f,hY,hP).Braided := M(f,hY,hP)
    let mb : L(v,hP,hX).Braided := M(v,hP,hX)
    let mc : L(v.vcomp f,hY,hX).Braided := M(v.vcomp f,hY,hX)
    let md : (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp φ ψ)).Braided :=
      pullback_symmetric_monoidal _ _ (RingedToposMorphism.comp φ ψ)
    have h₁ := totalPullbackTwoMorphismComparison_monoidal_naturality i
    have h₂ := totalPullbackCompositionComparison_monoidal_naturality φ ψ
    exact @NatTrans.IsMonoidal.comp _ _ _ _ _ _ L(v.vcomp f,hY,hX)
      (ringedToposTotalLeftPullback _ _ (RingedToposMorphism.comp φ ψ))
      (L(f,hY,hP) ⋙ L(v,hP,hX)) _ mc.toLaxMonoidal md.toLaxMonoidal
      (inferInstanceAs (L(f,hY,hP) ⋙ L(v,hP,hX)).LaxMonoidal) _ h₁ h₂
  have hp : σ.app U ≫ H.map p ≫ ringedToposSinglePullbackComparison φ 0 W ≫
      (S₀[X]).map a = p' := by
    have he := dmTraceKernel_singleCompAtDegree f v hY hP hX 0 TY
    have hh := congrArg (fun u => u ≫ (S₀[X]).map a) he
    simp only [a, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app] at hh
    exact hh.trans ((congrArg (fun z => p' ≫ z) ((S₀[X]).map_id W')).trans
      (Category.comp_id p'))
  conv_rhs => rw [Functor.mapExactPairing_coevaluation, Category.assoc, Category.assoc]
  exact traceKernel_pull_contract F H G σ (V := V) (X := U) (Y := D) (A := A) p q b (c.hom.app N)
    (ringedToposSinglePullbackComparison φ 0 W ≫ (S₀[X]).map a)
    (ringedToposSinglePullbackComparison φ i N ≫ S.map l) _ p' _ (c'.hom.app J) h
    (dmTraceKernel_singleTensor_pullback (Ret[P]) (Ret[X]) φ hW hW' a l i) hp rfl

end HodgeAtoms.Stack
