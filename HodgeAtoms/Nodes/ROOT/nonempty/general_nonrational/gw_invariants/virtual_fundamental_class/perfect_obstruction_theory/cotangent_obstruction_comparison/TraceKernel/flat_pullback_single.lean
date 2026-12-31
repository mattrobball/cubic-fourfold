module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.flat_single_tensor
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.exact_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api

public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe w

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

/-- The natural comparison on a single pulled-back coefficient module,
followed by tensoring on the left by a flat module. -/
theorem flatPullbackSingleTensorComparison
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    (φ : Sheaf.RingedToposMorphism R S)
    [PreservesFiniteLimits (Sheaf.modulePullback R S φ)]
    [PreservesFiniteColimits (Sheaf.modulePullback R S φ)]
    (V : SheafOfModules.{w} (ringCatSheaf S)) (hV : _root_.Flat S V) (i : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    letI : MonoidalPreadditive B := TauCeti.SheafOfModules.monoidalPreadditive S
    letI : MonoidalCategory (DerivedCategory B) := derived_monoidal_structure S
    let F := Sheaf.modulePullback R S φ
    let L := Sheaf.ringedToposTotalLeftPullback R S φ
    let W := (DerivedCategory.singleFunctor B 0).obj V
    let c := (flatSingleTensorComparison S V hV i).choose_spec.choose
    ∃ e : (DerivedCategory.singleFunctor A i ⋙ L) ⋙ tensorLeft W ≅
        F ⋙ tensorLeft V ⋙ DerivedCategory.singleFunctor B i,
      ∀ M, e.hom.app M = (W ◁ ringedToposSinglePullbackComparison φ i M) ≫
        c.hom.app (F.obj M) := by
  intro A B
  let : MonoidalPreadditive B := TauCeti.SheafOfModules.monoidalPreadditive S
  let : MonoidalCategory (DerivedCategory B) := derived_monoidal_structure S
  intro F L W c
  let : ∀ M, IsIso (ringedToposSinglePullbackComparison φ i M) :=
    singlePullbackComparison_exact_degree φ i
  let b : DerivedCategory.singleFunctor A i ⋙ L ≅ F ⋙ DerivedCategory.singleFunctor B i :=
    NatIso.ofComponents (fun M => asIso (ringedToposSinglePullbackComparison φ i M))
      (fun v => ringedToposSinglePullbackComparison_naturality φ i v)
  exact ⟨Functor.isoWhiskerRight b (tensorLeft W) ≪≫ Functor.isoWhiskerLeft F c, fun _ => rfl⟩

end HodgeAtoms.Stack
