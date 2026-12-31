module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_tensor_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.tensor_attach
public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open TauCeti.SheafOfModules (ringCatSheaf)
universe w
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_singleTensor_attach"]
theorem dmTraceKernel_singleTensor_attach
    {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (g : RingedToposMorphism R S)
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
    {V N : SheafOfModules.{w} (ringCatSheaf R)}
    {V' N' : SheafOfModules.{w} (ringCatSheaf S)}
    (hV : _root_.Flat R V) (hV' : _root_.Flat S V')
    (a : (modulePullback R S g).obj V ⟶ V')
    (b : (modulePullback R S g).obj N ⟶ N') (n : ℤ) :
    let A := SheafOfModules.{w} (ringCatSheaf R)
    let B := SheafOfModules.{w} (ringCatSheaf S)
    letI := TauCeti.SheafOfModules.monoidalPreadditive R
    letI := TauCeti.SheafOfModules.monoidalPreadditive S
    letI := derived_monoidal_structure R
    letI := derived_monoidal_structure S
    letI := moduleDirectImageLaxMonoidal R S g
    letI := modulePullbackMonoidal R S g
    letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
      (pullback_symmetric_monoidal R S g).toMonoidal
    let L := ringedToposTotalLeftPullback R S g
    let F := modulePullback R S g
    let e := (flatSingleTensorComparison R V hV n).choose_spec.choose
    let f := (flatSingleTensorComparison S V' hV' n).choose_spec.choose
    let W := (DerivedCategory.singleFunctor A 0).obj V
    let W' := (DerivedCategory.singleFunctor B 0).obj V'
    ∀ {X : DerivedCategory A} {X' : DerivedCategory B}
      (p : X ⟶ (DerivedCategory.singleFunctor A n).obj N)
      (q : X' ⟶ (DerivedCategory.singleFunctor B n).obj N')
      (l : L.obj X ⟶ X') (t : F.obj (V ⊗ N) ⟶ V' ⊗ N'),
      t = δ F V N ≫ (a ⊗ₘ b) →
      L.map p ≫ ringedToposSinglePullbackComparison g n N ≫
        (DerivedCategory.singleFunctor B n).map b = l ≫ q →
      L.map ((W ◁ p) ≫ e.hom.app N) ≫ ringedToposSinglePullbackComparison g n (V ⊗ N) ≫
        (DerivedCategory.singleFunctor B n).map t =
      δ L W X ≫
        ((ringedToposSinglePullbackComparison g 0 V ≫ (DerivedCategory.singleFunctor B 0).map a) ⊗ₘ l) ≫
        (W' ◁ q) ≫ f.hom.app N' := by
  intro A B
  letI := TauCeti.SheafOfModules.monoidalPreadditive R
  letI := TauCeti.SheafOfModules.monoidalPreadditive S
  letI := derived_monoidal_structure R
  letI := derived_monoidal_structure S
  letI := moduleDirectImageLaxMonoidal R S g
  letI := modulePullbackMonoidal R S g
  letI : (ringedToposTotalLeftPullback R S g).Monoidal :=
    (pullback_symmetric_monoidal R S g).toMonoidal
  intro L F e f W W' X X' p q l t ht hl
  subst t
  exact dmTraceKernel_tensor_attach L p q _ _ l _ (e.hom.app N) (f.hom.app N')
    (dmTraceKernel_singleTensor_pullback R S g hV hV' a b n) hl

end HodgeAtoms.Stack
