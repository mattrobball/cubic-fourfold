module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.section_order_chart_data_pulled_module_compat.module_pullback_unit_underlying_map
public import HodgeAtoms.Nodes.«def».stack_layer.proper_space_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.algebraic_space_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.bf_square_zero_lift_naturality

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import TauCeti.AlgebraicGeometry.IdealSheaf.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.fixedSourceGlobalLiftTorsorActionLaw
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.SquareZeroLiftingTest
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.comparisonIdeal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmCohomClassInFixedSource
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceChartCoefficientModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.fixedSourceClassComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_change_ideal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.obstruction_compatible_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
public import TauCeti.AlgebraicGeometry.Modules.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

attribute [local instance] HasDerivedCategory.standard

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Der" X => DerivedCategory (Modules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- The canonical evaluation pairing on scheme charts between the pulled-back étale
differentials and the pulled-back tangent-tensor-ideal coefficient module. -/
def dmTensorCoefficientEvaluation
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P Y) (πP : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (Ω : DifferentialStackModules Y) (J : DifferentialStackModules T) :
    let hX := algebraicSpace_isDeligneMumford X
    let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y))
    let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
      ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
        (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
          (chartRealizationStructureRingPresheaf_isSheaf X)⟩
    let ΩX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hY hP fP Ω))
    let LX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      dmTensorCoefficientOnSchemeCharts hY hT hP fP πP X r TY J
    let JX : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
      (restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP hX r (dmModulePullbackObj hT hP πP J))
    ΩX ⊗ LX ⟶ JX := by
  intro hX TY RC ΩX LX JX
  let RY := structureSheafCommRing Y.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let RX := structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor
  let φf := inducedEtaleRingedToposMorphism fP hY hP
  let φr := inducedEtaleRingedToposMorphism r hP hX
  letI := Sheaf.modulePullbackMonoidal RY RP φf
  letI := Sheaf.modulePullbackMonoidal RP RX φr
  let fΩ := dmModulePullbackObj hY hP fP Ω
  let fTY := dmModulePullbackObj hY hP fP TY
  let πJ := dmModulePullbackObj hT hP πP J
  let evY : Ω ⊗ TY ⟶ 𝟙_ (DifferentialStackModules Y) := (ihom.ev Ω).app (𝟙_ _)
  let evP : fΩ ⊗ (fTY ⊗ πJ) ⟶ πJ :=
    (α_ fΩ fTY πJ).inv ≫
      ((Functor.LaxMonoidal.μ (Sheaf.modulePullback RY RP φf) Ω TY ≫
          (Sheaf.modulePullback RY RP φf).map evY ≫
          Functor.OplaxMonoidal.η (Sheaf.modulePullback RY RP φf)) ▷ πJ) ≫
      (λ_ πJ).hom
  let evX : dmModulePullbackObj hP hX r fΩ ⊗
      dmModulePullbackObj hP hX r (fTY ⊗ πJ) ⟶
      dmModulePullbackObj hP hX r πJ :=
    Functor.LaxMonoidal.μ (Sheaf.modulePullback RP RX φr) fΩ (fTY ⊗ πJ) ≫
      (Sheaf.modulePullback RP RX φr).map evP
  let SX := (ofAlgSpace X).toSchPseudofunctor
  let G := inducedFunctor (fun Q : SchemeChartEtaleObjectData SX => Q.object)
  letI := schemeChartsDense X
  let restrict :
      DifferentialStackModules (ofAlgSpace X) ⥤ SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    restrictModuleToSchemeCharts X
  letI : restrict.LaxMonoidal :=
    SheafOfModules.pushforwardLaxMonoidal (F := G) (R := RX) (S := RC) _
  exact Functor.LaxMonoidal.μ restrict _ _ ≫ restrict.map evX

/-- Canonical 2-isomorphism identifying the vertical composite of morphisms on discrete
algebraic-space stacks with the stack morphism of the composite algebraic-space map. -/
def algebraicSpaceStackMapCompIso {A B D : AlgSpace.{u}} (u : A ⟶ B) (v : B ⟶ D) :
    Cell(ofAlgSpace A, ofAlgSpace D;
      (algebraicSpaceStackMap u).vcomp (algebraicSpaceStackMap v),
      algebraicSpaceStackMap (u ≫ v)) :=
  (CategoryTheory.Pseudofunctor.ofPresheafMapComp u.hom v.hom).symm

/-- The 2-fibre-product coherence equation identifying the algebraic-space immersion `j`
composed with `r'` with the map `C_T ⟶ C_{T'}` induced by `γ` and `r`. -/
def isGammaCoherentLiftSquare
    {M N C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom M N) (q : StackInGroupoids.Hom C N)
    {T T' : Scheme.{u}} (i : T ⟶ T')
    (g : StackInGroupoids.Hom (schemeStack T) M)
    (h' : StackInGroupoids.Hom (schemeStack T') N)
    (γ : Cell(schemeStack T, N; g.vcomp p, (schemeStackMap i).vcomp h'))
    {X X' : AlgSpace.{u}}
    (j : X ⟶ X') (π : X ⟶ AlgSpace.ofScheme.obj T) (π' : X' ⟶ AlgSpace.ofScheme.obj T')
    (sq : IsPullback j π π' (AlgSpace.ofScheme.map i)) :
    let U := twoFibreProductStack p q
    let πU : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    let ρU : StackInGroupoids.Hom U C := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q
    let P := twoFibreProductStack πU g
    let rP : StackInGroupoids.Hom P U := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU g
    let πP : StackInGroupoids.Hom P (schemeStack T) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU g
    let Q := twoFibreProductStack q h'
    let q₁ : StackInGroupoids.Hom Q C := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q h'
    let q₂ : StackInGroupoids.Hom Q (schemeStack T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q h'
    ∀ (r : StackInGroupoids.Hom (ofAlgSpace X) P)
      (r' : StackInGroupoids.Hom (ofAlgSpace X') Q)
      (_eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π))
      (_eπ' : Cell(ofAlgSpace X', schemeStack T'; r'.vcomp q₂, algebraicSpaceStackMap π'))
      (_eC : Cell(ofAlgSpace X, C;
        ((algebraicSpaceStackMap j).vcomp r').vcomp q₁, r.vcomp (rP.vcomp ρU))), Prop := by
  intro U πU ρU P rP πP Q q₁ q₂ r r' eπ eπ' eC
  let jS := algebraicSpaceStackMap j
  let πS := algebraicSpaceStackMap π
  let π'S := algebraicSpaceStackMap π'
  let sqIso : Cell(ofAlgSpace X, schemeStack T';
      πS.vcomp (schemeStackMap i), jS.vcomp π'S) :=
    algebraicSpaceStackMapCompIso π (AlgSpace.ofScheme.map i) ≪≫
      eqToIso (congrArg algebraicSpaceStackMap sq.w.symm) ≪≫
      (algebraicSpaceStackMapCompIso j π').symm
  let lhs : Cell(ofAlgSpace X, N;
      ((jS.vcomp r').vcomp q₁).vcomp q, ((jS.vcomp r').vcomp q₂).vcomp h') :=
    Pseudofunctor.StrongTrans.associator (jS.vcomp r') q₁ q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (jS.vcomp r')
        (twoFibreProductComm.{u, u + 1} q h') ≪≫
      (Pseudofunctor.StrongTrans.associator (jS.vcomp r') q₂ h').symm
  let rhs : Cell(ofAlgSpace X, N;
      ((jS.vcomp r').vcomp q₁).vcomp q, ((jS.vcomp r').vcomp q₂).vcomp h') :=
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eC q ≪≫
      Pseudofunctor.StrongTrans.associator r (rP.vcomp ρU) q ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Pseudofunctor.StrongTrans.associator rP ρU q) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) rP
          (twoFibreProductComm.{u, u + 1} p q).symm) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Pseudofunctor.StrongTrans.associator rP πU p).symm ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
          (twoFibreProductComm.{u, u + 1} πU g) p) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Pseudofunctor.StrongTrans.associator πP g p) ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) πP γ) ≪≫
      (Pseudofunctor.StrongTrans.associator r πP ((schemeStackMap i).vcomp h')).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ
        ((schemeStackMap i).vcomp h') ≪≫
      (Pseudofunctor.StrongTrans.associator πS (schemeStackMap i) h').symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) sqIso h' ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) jS eπ'.symm) h' ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (Pseudofunctor.StrongTrans.associator jS r' q₂).symm h'
  exact lhs.hom = rhs.hom

/-- The 2-fibre-product pasting equation identifying a morphism `c : X₁ ⟶ X₂` of algebraic-space
models over `a : T₁ ⟶ T₂` with the map induced by functoriality of the 2-fibre product along
`α : (schemeStackMap a).vcomp g₂ ≅ g₁`. -/
def isTwoFibreProductBaseChangeMap
    {E Base : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom E Base)
    {T₁ T₂ : Scheme.{u}}
    (g₁ : StackInGroupoids.Hom (schemeStack T₁) Base)
    (g₂ : StackInGroupoids.Hom (schemeStack T₂) Base)
    (a : T₁ ⟶ T₂)
    (α : Cell(schemeStack T₁, Base; (schemeStackMap a).vcomp g₂, g₁))
    {X₁ X₂ : AlgSpace.{u}}
    (π₁ : X₁ ⟶ AlgSpace.ofScheme.obj T₁)
    (π₂ : X₂ ⟶ AlgSpace.ofScheme.obj T₂)
    (r₁ : StackInGroupoids.Hom (ofAlgSpace X₁) (twoFibreProductStack f g₁))
    (r₂ : StackInGroupoids.Hom (ofAlgSpace X₂) (twoFibreProductStack f g₂))
    (eπ₁ : Cell(ofAlgSpace X₁, schemeStack T₁;
      r₁.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁), algebraicSpaceStackMap π₁))
    (eπ₂ : Cell(ofAlgSpace X₂, schemeStack T₂;
      r₂.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂), algebraicSpaceStackMap π₂))
    (c : X₁ ⟶ X₂) (hcπ : c ≫ π₂ = π₁ ≫ AlgSpace.ofScheme.map a) : Prop :=
  let rP₁ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₁
  let πP₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₁
  let rP₂ := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f g₂
  let πP₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f g₂
  let cS := algebraicSpaceStackMap c
  let ecT : Cell(ofAlgSpace X₁, schemeStack T₂;
      cS.vcomp (r₂.vcomp πP₂), (r₁.vcomp πP₁).vcomp (schemeStackMap a)) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS eπ₂ ≪≫
      algebraicSpaceStackMapCompIso c π₂ ≪≫
      eqToIso (congrArg algebraicSpaceStackMap hcπ) ≪≫
      (algebraicSpaceStackMapCompIso π₁ (AlgSpace.ofScheme.map a)).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) eπ₁.symm (schemeStackMap a)
  ∃ ecE : Cell(ofAlgSpace X₁, E; cS.vcomp (r₂.vcomp rP₂), r₁.vcomp rP₁),
    let lhs : Cell(ofAlgSpace X₁, Base;
        (cS.vcomp (r₂.vcomp rP₂)).vcomp f, (r₁.vcomp πP₁).vcomp g₁) :=
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ecE f ≪≫
        Pseudofunctor.StrongTrans.associator r₁ rP₁ f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₁
          (twoFibreProductComm.{u, u + 1} f g₁) ≪≫
        (Pseudofunctor.StrongTrans.associator r₁ πP₁ g₁).symm
    let rhs : Cell(ofAlgSpace X₁, Base;
        (cS.vcomp (r₂.vcomp rP₂)).vcomp f, (r₁.vcomp πP₁).vcomp g₁) :=
      Pseudofunctor.StrongTrans.associator cS (r₂.vcomp rP₂) f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
          (Pseudofunctor.StrongTrans.associator r₂ rP₂ f) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
          (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r₂
            (twoFibreProductComm.{u, u + 1} f g₂)) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) cS
          (Pseudofunctor.StrongTrans.associator r₂ πP₂ g₂).symm ≪≫
        (Pseudofunctor.StrongTrans.associator cS (r₂.vcomp πP₂) g₂).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) ecT g₂ ≪≫
        Pseudofunctor.StrongTrans.associator (r₁.vcomp πP₁) (schemeStackMap a) g₂ ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (r₁.vcomp πP₁) α
    lhs.hom = rhs.hom

/-- The isomorphism in the categorical pullback of a square-zero lifting diagram induced by
compatible 2-isomorphisms on the closed and thickened base morphisms respecting `γ`. -/
def squareZeroLiftingDiagramTwoIso
    {M B : StackInGroupoids.{u}} {T T' : Scheme.{u}}
    (i : T ⟶ T') (p : StackInGroupoids.Hom M B)
    (g₁ g₂ : StackInGroupoids.Hom (schemeStack T) M)
    (h₁' h₂' : StackInGroupoids.Hom (schemeStack T') B)
    (γ₁ : Cell(schemeStack T, B; g₁.vcomp p, (schemeStackMap i).vcomp h₁'))
    (γ₂ : Cell(schemeStack T, B; g₂.vcomp p, (schemeStackMap i).vcomp h₂'))
    (αg : Cell(schemeStack T, M; g₁, g₂))
    (αh' : Cell(schemeStack T', B; h₁', h₂'))
    (hγ : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ γ₂.hom =
      γ₁.hom ≫ Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap i) αh'.hom) :
    (⟨(g₁.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))),
      (h₁'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))),
      squareZeroFibreComparison i p g₁ h₁' γ₁⟩ :
      CategoricalPullback (p.app ⟨op T⟩).toFunctor
        (B.toSchPseudofunctor.map i.op.toLoc).toFunctor) ≅
    ⟨(g₂.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))),
      (h₂'.app ⟨op T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T'))),
      squareZeroFibreComparison i p g₂ h₂' γ₂⟩ := by
  let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ULift.up (Discrete.mk (𝟙 T))
  let idT' : (schemeStack T').toSchPseudofunctor.obj ⟨op T'⟩ := ULift.up (Discrete.mk (𝟙 T'))
  let fstIso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αg ⟨op T⟩)).app idT
  let sndIso := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp αh' ⟨op T'⟩)).app idT'
  refine CategoricalPullback.mkIso fstIso sndIso ?_
  dsimp [fstIso, sndIso, squareZeroFibreComparison]
  have hγApp := congrArg (fun φ => (φ.as.app ⟨op T⟩).toNatTrans.app idT) hγ
  simp only [Pseudofunctor.StrongTrans.homCategory_comp_as_app,
    Pseudofunctor.StrongTrans.whiskerRight_as_app,
    Pseudofunctor.StrongTrans.whiskerLeft_as_app,
    Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app] at hγApp
  have hNat := congrArg (fun φ => φ.toNatTrans.app idT') (αh'.hom.as.naturality i.op.toLoc)
  simp only [Cat.Hom₂.comp_app, Cat.whiskerRight_app, Cat.whiskerLeft_app] at hNat
  simp only [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  erw [CategoryTheory.Functor.map_id ((h₂'.app ⟨op T⟩).toFunctor),
    CategoryTheory.Functor.map_id ((h₁'.app ⟨op T⟩).toFunctor),
    Category.id_comp, Category.id_comp]
  rw [← Category.assoc, hγApp, Category.assoc]
  erw [hNat]
  simp only [Category.assoc]
  rfl

/-- Identity isomorphism for ordinary module pullback on a Deligne–Mumford stack. -/
def dmModulePullbackIdIso {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (M : DifferentialStackModules X) :
    M ≅ dmModulePullbackObj hX hX (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) M :=
  (HodgeAtoms.etaleModuleIdIso X hX).symm.app M

/-- Composition isomorphism for ordinary module pullback on Deligne–Mumford stacks. -/
def dmModulePullbackCompIso {X₁ X₂ X₃ : StackInGroupoids.{u}}
    (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂) (h₃ : IsDeligneMumford X₃)
    (a : StackInGroupoids.Hom X₂ X₁) (b : StackInGroupoids.Hom X₃ X₂)
    (M : DifferentialStackModules X₁) :
    dmModulePullbackObj h₁ h₃ (b.vcomp a) M ≅
      dmModulePullbackObj h₂ h₃ b (dmModulePullbackObj h₁ h₂ a M) :=
  (HodgeAtoms.etaleModuleCompIso a b h₁ h₂ h₃).app M

/-- Two-morphism isomorphism for ordinary module pullback on Deligne–Mumford stacks. -/
def dmModulePullbackTwoIso {X₁ X₂ : StackInGroupoids.{u}}
    (h₁ : IsDeligneMumford X₁) (h₂ : IsDeligneMumford X₂)
    {a b : StackInGroupoids.Hom X₂ X₁} (α : Cell(X₂, X₁; a, b))
    (M : DifferentialStackModules X₁) :
    dmModulePullbackObj h₁ h₂ a M ≅ dmModulePullbackObj h₁ h₂ b M :=
  (HodgeAtoms.etaleModuleTwoIso α h₁ h₂).app M

set_option backward.isDefEq.respectTransparency true in
/-- Canonical pullback comparison from a scheme target `Z` to a scheme `U` mapping to `X`
through a Deligne–Mumford stack `P`. -/
def chartPullbackComparisonHom
    {Z U : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (A : DifferentialStackModules (schemeStack Z))
    (uMap : StackInGroupoids.Hom (schemeStack U) (ofAlgSpace X))
    (gU : U ⟶ Z)
    (eComp : Cell(schemeStack U, schemeStack Z;
      uMap.vcomp (algebraicSpaceStackMap g), schemeStackMap gU)) :
    dmModulePullbackObj (SDM Z) (SDM U) (schemeStackMap gU) A ⟶
      dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U) uMap
        (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
          (dmModulePullbackObj (SDM Z) hP fP A)) := by
  let hX := algebraicSpace_isDeligneMumford X
  let hU := SDM U
  let totalCell : Cell(schemeStack U, schemeStack Z;
      schemeStackMap gU, uMap.vcomp (r.vcomp fP)) :=
    eComp.symm ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) uMap eg.symm
  let step1 : dmModulePullbackObj (SDM Z) hU (schemeStackMap gU) A ⟶
      dmModulePullbackObj (SDM Z) hU (uMap.vcomp (r.vcomp fP)) A :=
    (dmModulePullbackTwoIso (SDM Z) hU totalCell A).hom
  let step2 : dmModulePullbackObj (SDM Z) hU (uMap.vcomp (r.vcomp fP)) A ⟶
      dmModulePullbackObj hX hU uMap (dmModulePullbackObj (SDM Z) hX (r.vcomp fP) A) :=
    (dmModulePullbackCompIso (SDM Z) hX hU (r.vcomp fP) uMap A).hom
  let step3 : dmModulePullbackObj hX hU uMap (dmModulePullbackObj (SDM Z) hX (r.vcomp fP) A) ⟶
      dmModulePullbackObj hX hU uMap
        (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Z) hP fP A)) :=
    (Sheaf.modulePullback (structureSheafCommRing (ofAlgSpace X).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack U).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism uMap hX hU)).map
      (dmModulePullbackCompIso (SDM Z) hP hX fP r A).hom
  exact step1 ≫ step2 ≫ step3

set_option backward.isDefEq.respectTransparency true in
/-- Transport a section of an étale module on an algebraic space `X` over a stored chart `U`
to an étale object `W` of the pulled-back module on `U.U`. -/
def chartEtaleSectionTransport
    (X : AlgSpace.{u}) (M : DifferentialStackModules (ofAlgSpace X))
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (W : AlgebraicSpaceEtaleObject (schemeStack U.U).toSchPseudofunctor)
    (s : M.val.obj (op U.object))
    (p : ((sectionPairFunctor U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U)).obj
      U.object).obj.obj (op W)) :
    (dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M).val.obj (op W) :=
  ((Sheaf.modulePullbackUnitOnTypes
    (inducedEtaleRingedToposMorphism U.toX (algebraicSpace_isDeligneMumford X) (SDM U.U))
    M).hom.app (op U.object) s).hom.app (op W) p

/-- Extract the underlying global section on a stored chart `U` from a section of
`quasiCoherentPullback`. -/
def quasiCoherentPullbackSectionAtChart
    (X : AlgSpace.{u}) (Z : Scheme.{u})
    (g : X ⟶ AlgSpace.ofScheme.obj Z) (N : Z.Modules) (hN : N.IsQuasicoherent)
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (x : (quasiCoherentPullback X Z g N hN).val.obj (op U)) :
    (uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
      ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val).obj
      (op ⊤) :=
  ULift.up x.down

set_option backward.isDefEq.respectTransparency true in
/-- Sectionwise agreement on a single stored scheme chart `U` between an isomorphism
`e : (restrictModuleToSchemeCharts X).obj M ≅ quasiCoherentPullback X Z g N hN` and the
Zariski–étale realization `rU` of `M` pulled back to `U.U`. -/
def isChartPullbackSectionAgreement
    {Z : Scheme.{u}} (X : AlgSpace.{u}) (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (M : DifferentialStackModules (ofAlgSpace X))
    (e : ((restrictModuleToSchemeCharts X).obj M : SheafOfModules.{u + 1} (O X)) ≅
      quasiCoherentPullback X Z g N hN)
    (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object))
    (rU : uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
        ((Scheme.Modules.pullback (schemeChartToBase U (algebraicSpaceStackMap g))).obj N).val ≅
      schemeEtaleZariskiModulePresheaf U.U
        (dmModulePullbackObj (algebraicSpace_isDeligneMumford X) (SDM U.U) U.toX M)) : Prop :=
  let hX := algebraicSpace_isDeligneMumford X
  let hU := SDM U.U
  let MU := dmModulePullbackObj hX hU U.toX M
  let chartU := ((schemeEtaleComparisonFunctor U.U).obj (Scheme.Etale.mk (𝟙 U.U))).object
  let GU : U.U.Opens ⥤ AlgebraicSpaceEtaleObject
      ((schemeStack U.U).toSchPseudofunctor) :=
    zariskiRestrictionSiteFunctor (schemeStack U.U).toSchPseudofunctor U.U
      chartU.v chartU.isEtale
  let εU := SchemeEtaleZariski.etaleZariskiRingedToposMorphism U.U
  let uDU := eqToIso (Sheaf.moduleDirectImage_comp_underlying εU)
  let opensU : U.U.Opens ≌ AsSmall.{u + 1} U.U.Opens := AsSmall.equiv
  ∃ pTop : ((sectionPairFunctor U.toX hX hU).obj U.object).obj.obj (op (GU.obj ⊤)),
    HEq pTop.1 (AlgSpace.ofScheme.map (U.U.restrictFunctor.obj ⊤).hom ≫ U.chart.inv) ∧
    ∀ (s : M.val.obj (op U.object))
      (s' : ((restrictModuleToSchemeCharts X).obj M).val.obj (op U)),
      HEq s s' →
      HEq ((uDU.hom.app MU).hom.app (op (opensU.functor.obj ⊤))
            (rU.hom.app (op ⊤) (quasiCoherentPullbackSectionAtChart X Z g N hN U
              (e.hom.val.app (op U) s'))))
        (chartEtaleSectionTransport X M U (GU.obj ⊤) s pTop)

/-- Characterize an isomorphism between the scheme-chart restriction of an étale module pullback
and `quasiCoherentPullback` by requiring agreement on every scheme chart with the canonical
Zariski–étale pullback realization. -/
def isChartPullbackRealizationIso
    {Z : Scheme.{u}} {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Z))
    (X : AlgSpace.{u}) (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (g : X ⟶ AlgSpace.ofScheme.obj Z)
    (eg : Cell(ofAlgSpace X, schemeStack Z; r.vcomp fP, algebraicSpaceStackMap g))
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    (A : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)))
    (modelZ : @Iso (PresheafOfModules.{u + 1} Z.ringCatSheaf.obj) _
      (uliftModulePresheaf.{u + 1} Z.ringCatSheaf.obj N.val)
      (schemeEtaleZariskiModulePresheaf Z A))
    (e : ((restrictModuleToSchemeCharts X).obj
        (dmModulePullbackObj hP (algebraicSpace_isDeligneMumford X) r
          (dmModulePullbackObj (SDM Z) hP fP A)) : SheafOfModules.{u + 1} (O X)) ≅
      quasiCoherentPullback X Z g N hN) : Prop :=
  let hX := algebraicSpace_isDeligneMumford X
  let M : DifferentialStackModules (ofAlgSpace X) :=
    dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Z) hP fP A)
  ∀ (U : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)),
    let gU := schemeChartToBase U (algebraicSpaceStackMap g)
    let MU := dmModulePullbackObj hX (SDM U.U) U.toX M
    ∃ (eComp : Cell(schemeStack U.U, schemeStack Z;
        U.toX.vcomp (algebraicSpaceStackMap g), schemeStackMap gU))
      (rU : @Iso (PresheafOfModules.{u + 1} U.U.ringCatSheaf.obj) _
        (uliftModulePresheaf.{u + 1} U.U.ringCatSheaf.obj
          ((Scheme.Modules.pullback gU).obj N).val)
        (schemeEtaleZariskiModulePresheaf U.U MU)),
      (∃ pullU : (Sheaf.modulePullback.{u + 1}
          (structureSheafCommRing (schemeStack Z).toSchPseudofunctor)
          (structureSheafCommRing (schemeStack U.U).toSchPseudofunctor)
          (inducedEtaleRingedToposMorphism (schemeStackMap gU) (SDM Z) (SDM U.U))).obj A ⟶ MU,
        HEq pullU (chartPullbackComparisonHom hP fP X r g eg A U.toX gU eComp) ∧
        isChartModulePullbackMap gU N A MU modelZ rU pullU) ∧
      isChartPullbackSectionAgreement X g N hN M e U rU

/-- Characterize the coefficient-module isomorphism on scheme charts as the evaluation
identification induced by the universal differentials on `Y` and the conormal kernel on `T`. -/
def isEvaluationCoefficientIso
    {S Y T T' : Scheme.{u}} (y : Y ⟶ S) [Smooth y]
    (i : T ⟶ T') (b' : T' ⟶ S)
    {P : StackInGroupoids.{u}} (hP : IsDeligneMumford P)
    (fP : StackInGroupoids.Hom P (schemeStack Y))
    (πP : StackInGroupoids.Hom P (schemeStack T))
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj T)
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map (i ≫ b'))
    (r : StackInGroupoids.Hom (ofAlgSpace X) P)
    (ef : Cell(ofAlgSpace X, schemeStack Y; r.vcomp fP, algebraicSpaceStackMap f))
    (eπ : Cell(ofAlgSpace X, schemeStack T; r.vcomp πP, algebraicSpaceStackMap π)) :
    let Ω_et := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let TY := (ihom Ω_et).obj (𝟙_ (Modules (schemeStack Y)))
    let J := comparisonIdeal i
    let FModule := fixedSourceChartCoefficientModule i b' y X π f hf
    (dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J ≅ FModule) → Prop := by
  intro Ω_et TY J FModule coeffModule
  let hX := algebraicSpace_isDeligneMumford X
  let RC : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let Ω_sch := (HodgeAtoms.schemeDifferentialPair y).1
  let hΩ_sch := HodgeAtoms.schemeDifferentialPair_isQuasicoherent y
  let J_sch := (Scheme.Modules.pullback i).obj i.ker.sheaf
  let hJ_sch := Scheme.Modules.isQuasicoherent_pullback i i.ker.sheaf
  let Ω_fixed : SheafOfModules.{u + 1} (ringCatSheaf RC) := quasiCoherentPullback X Y f Ω_sch hΩ_sch
  let J_fixed : SheafOfModules.{u + 1} (ringCatSheaf RC) := quasiCoherentPullback X T π J_sch hJ_sch
  let Ω_X_et : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM Y) hP fP Ω_et))
  let J_X_et : SheafOfModules.{u + 1} (ringCatSheaf RC) :=
    (restrictModuleToSchemeCharts X).obj
      (dmModulePullbackObj hP hX r (dmModulePullbackObj (SDM T) hP πP J))
  let coeff' : (dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM T) hP fP πP X r TY J :
      SheafOfModules.{u + 1} (ringCatSheaf RC)) ≅ (ihom Ω_fixed).obj J_fixed := coeffModule
  let εY := SchemeEtaleZariski.etaleZariskiRingedToposMorphism Y
  let ringMapY :=
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction εY.geometric).homEquiv
      _ _ εY.structureMap
  let opensY : Y.Opens ≌ AsSmall.{u + 1} Y.Opens := AsSmall.equiv
  let gI := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM T') (SDM T)
  let A_i := (Sheaf.ringedInverseImage gI.geometric).obj
    (structureSheafCommRing (schemeStack T').toSchPseudofunctor)
  let invImg : Sheaf.RingedToposMorphism
      (structureSheafCommRing (schemeStack T').toSchPseudofunctor) A_i :=
    ⟨gI.geometric, 𝟙 A_i⟩
  let F_i := Sheaf.modulePullback.{u + 1} _ _ invImg
  let G_i := Sheaf.modulePullback.{u + 1} _ _ gI
  let IE := (normalChartEtaleModule T').obj i.ker.sheaf
  exact ∃ (eΩ : Ω_X_et ≅ Ω_fixed) (eJ : J_X_et ≅ J_fixed),
    (eΩ.hom ⊗ₘ coeff'.hom) ≫ (ihom.ev Ω_fixed).app J_fixed =
      dmTensorCoefficientEvaluation (SDM Y) (SDM T) hP fP πP X r Ω_et J ≫ eJ.hom ∧
    (∃ modelΩ : uliftModulePresheaf.{u + 1} Y.ringCatSheaf.obj Ω_sch.val ≅
        schemeEtaleZariskiModulePresheaf Y Ω_et,
      (∀ (W : Y.Opens) (x : Y.ringCatSheaf.obj.obj (op W)),
        modelΩ.hom.app (op W) (ULift.up ((HodgeAtoms.schemeDifferentialPair y).2.d x)) =
          (sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackMap y)
            (SDM S) (SDM Y)).structureMap).2.d
            (ringMapY.hom.app (op (opensY.functor.obj W)) (ULift.up x))) ∧
      isChartPullbackRealizationIso hP fP X r f ef Ω_sch hΩ_sch Ω_et modelΩ eΩ) ∧
    (∃ (modelJ : uliftModulePresheaf.{u + 1} T.ringCatSheaf.obj J_sch.val ≅
          schemeEtaleZariskiModulePresheaf T J)
        (rT' : uliftModulePresheaf.{u + 1} T'.ringCatSheaf.obj i.ker.sheaf.val ≅
          schemeEtaleZariskiModulePresheaf T' IE)
        (k : F_i.obj IE ≅ cotangentKernelInSourceRing.{u + 1} gI.structureMap)
        (m : G_i.obj IE ⟶ J),
      isChartEtaleModuleComparison T' i.ker.sheaf IE rT' (𝟙 _) ∧
      isChartCotangentKernelComparison i k ∧
      isChartConormalModuleMap i k m ∧
      isChartModulePullbackMap i i.ker.sheaf IE J rT' modelJ m ∧
      isChartPullbackRealizationIso hP πP X r π eπ J_sch hJ_sch J modelJ eJ)



/-- An algebraic-space realization of the closed-fibre curve `C_T = U ×_M T` for an affine
test `(T, g)`. -/
structure StableMapCurveModel
    {S Y : Scheme.{u}} (y : Y ⟶ S) {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (T : Over S) (g : StackOver.Hom (schemeOverStack T) moduli) where
  R : SpaceRep (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left
  X : AlgSpace.{u}
  hX : X = ⟨R.space, R.isAlgebraicSpace⟩
  π : X ⟶ AlgSpace.ofScheme.obj T.left
  hπ : (hX ▸ π).hom = R.toBase
  proper : IsProperHom π.hom
  f : X ⟶ AlgSpace.ofScheme.obj Y
  hf : f ≫ AlgSpace.ofScheme.map y = π ≫ AlgSpace.ofScheme.map T.hom
  r : StackInGroupoids.Hom (ofAlgSpace X)
    (twoFibreProductStack (X := twoFibreProductStack p q) (Y := moduli.X) (Z := schemeStack T.left)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left)
  hr : r = (by
    have h : (ofAlgSpace X).toSchPseudofunctor = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space := by
      cases hX
      rfl
    exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
      Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) g.left))
      R.bicategoricalEquivalence.hom h.symm)
  eπ : Cell(ofAlgSpace X, schemeStack T.left;
    r.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u}
      (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
      (β := g.left)), algebraicSpaceStackMap π)
  ef : Cell(ofAlgSpace X, schemeStack Y;
    r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
      (β := g.left)).vcomp F),
    algebraicSpaceStackMap f)

/-- Thickening-level comparison witnesses for a square-zero lifting test over a chosen
closed-fibre curve model. The coefficient isomorphism uses the Deligne–Mumford fibre product
of `twoFibreProductStack p q` and `schemeStack t.T.left` over `moduli.X`, with maps
`TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q` and `t.g.left`; its projections are composed with `F` and used as the
coefficient map and test-scheme map, respectively. Its fixed-source module is indexed by the
compatibility equality obtained from `model.hf` and `t.hbT`. The lift-class bijection uses the
identity evaluations of `t.g.left` and `t.h'`, compared by `t.γ`. -/
structure StableMapLiftWitness
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g) where
  hJ : SheafOfModules.isQuasicoherent
    (ringCatSheaf (structureSheafCommRing (schemeStack t.T.left).toSchPseudofunctor))
    (comparisonIdeal t.i)
  R' : SpaceRep q t.h'
  X' : AlgSpace.{u}
  hX' : X' = ⟨R'.space, R'.isAlgebraicSpace⟩
  j : model.X ⟶ X'
  π' : X' ⟶ AlgSpace.ofScheme.obj t.T'
  hπ' : (hX' ▸ π').hom = R'.toBase
  sq : IsPullback j model.π π' (AlgSpace.ofScheme.map t.i)
  flat : HoldsViaSome @Flat π'.hom
  r' : StackInGroupoids.Hom (ofAlgSpace X') (twoFibreProductStack q t.h')
  hr' : r' = (by
    have h : (ofAlgSpace X').toSchPseudofunctor = CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R'.space := by
      cases hX'
      rfl
    exact Eq.ndrec (motive := fun F₀ : SchPseudofunctor.{u} =>
      Pseudofunctor.StrongTrans F₀ (TauCeti.Stack.twoFiberProduct q t.h'))
      R'.bicategoricalEquivalence.hom h.symm)
  eπ' : Cell(ofAlgSpace X', schemeStack t.T'; r'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q t.h'), algebraicSpaceStackMap π')
  eC : Cell(ofAlgSpace model.X, C;
    ((algebraicSpaceStackMap j).vcomp r').vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q t.h'),
    model.r.vcomp ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
      (α := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X))
      (β := t.g.left)).vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p q)))
  coeffModule :
    let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
    dmTensorCoefficientOnSchemeCharts (SDM Y) (SDM t.T.left)
      (dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left))
      ((TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left) model.X model.r TY (comparisonIdeal t.i) ≅
    fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f
      (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm))
  evaluate :
    isomorphismClasses.obj (squareZeroLiftCategory t.i p
      ((t.g.left.app ⟨op t.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T.left))))
      ((t.h'.app ⟨op t.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T'))))
      (squareZeroFibreComparison t.i p t.g.left t.h' t.γ)) ≃
    {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map t.b'}
  liftTorsor :
    let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map t.b'}
    ∀ hne : Nonempty Lift,
      letI := hne
      AddTorsor (Sheaf.H ((SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f
          (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)))) 0) Lift
  liftTorsorAction :
    let Lift := {k : X' ⟶ AlgSpace.ofScheme.obj Y //
      j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = π' ≫ AlgSpace.ofScheme.map t.b'}
    ∀ hne : Nonempty Lift,
      fixedSourceGlobalLiftTorsorActionLaw t.i t.hi t.b' y j model.π π' sq model.f
        (model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm))
        (liftTorsor hne)

/-- Pull back a square-zero lifting test along a morphism of affine square-zero thickenings. -/
def pullSquareZeroLiftingTest.{u}
    {S : Scheme.{u}} {moduli : StackOver S} {B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom moduli.X B} {b : StackInGroupoids.Hom B (schemeStack S)}
    (t₂ : SquareZeroLiftingTest p b)
    {T₁ T₁' : Scheme.{u}} [IsAffine T₁] [IsAffine T₁']
    (i₁ : T₁ ⟶ T₁') (hi₁ : Thickening i₁)
    (a : T₁ ⟶ t₂.T.left) (a' : T₁' ⟶ t₂.T') (ha : a ≫ t₂.i = i₁ ≫ a') :
    SquareZeroLiftingTest p b where
  T := Over.mk (a ≫ t₂.T.hom)
  affineT := ‹IsAffine T₁›
  g :=
    { left := (schemeStackMap a).vcomp t₂.g.left
      right := 𝟙 _
      w := by
        change ((schemeStackMap a).vcomp t₂.g.left).vcomp moduli.toBase =
          (schemeStackMap (a ≫ t₂.T.hom)).vcomp
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor)
        have h0 : (schemeStackMap (a ≫ t₂.T.hom)).vcomp
            (Pseudofunctor.StrongTrans.id (schemeStack S).toSchPseudofunctor) =
            schemeStackMap (a ≫ t₂.T.hom) :=
          stackInGroupoidsCategory.comp_id _
        have h1 : ((schemeStackMap a).vcomp t₂.g.left).vcomp moduli.toBase =
            (schemeStackMap a).vcomp (t₂.g.left.vcomp moduli.toBase) :=
          stackInGroupoidsCategory.assoc _ _ _
        have h2 : t₂.g.left.vcomp moduli.toBase = schemeStackMap t₂.T.hom := Over.w t₂.g
        rw [h0, h1, h2, ← schemeStackMap_comp_eq] }
  T' := T₁'
  affineT' := ‹IsAffine T₁'›
  i := i₁
  hi := hi₁
  b' := a' ≫ t₂.b'
  hbT := by rw [← Category.assoc, ← ha, Category.assoc, t₂.hbT]; rfl
  h' := (schemeStackMap a').vcomp t₂.h'
  hb' :=
    Pseudofunctor.StrongTrans.associator (schemeStackMap a') t₂.h' b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a') t₂.hb' ≪≫
      algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map a') (AlgSpace.ofScheme.map t₂.b') ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (Functor.map_comp AlgSpace.ofScheme a' t₂.b').symm)
  γ := squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ

/-- Push out a square-zero lifting test along a morphism of affine thickenings fixing the
closed affine scheme `T` and the map `g : T ⟶ M`. -/
def pushoutSquareZeroLiftingTest.{u}
    {S : Scheme.{u}} {moduli : StackOver S} {B : StackInGroupoids.{u}}
    {p : StackInGroupoids.Hom moduli.X B} {b : StackInGroupoids.Hom B (schemeStack S)}
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁') :
    SquareZeroLiftingTest p b where
  T := t₂.T
  affineT := t₂.affineT
  g := t₂.g
  T' := T₁'
  affineT' := ‹IsAffine T₁'›
  i := i₁
  hi := hi₁
  b' := b₁'
  hbT := hb₁
  h' := (schemeStackMap a').vcomp t₂.h'
  hb' :=
    Pseudofunctor.StrongTrans.associator (schemeStackMap a') t₂.h' b ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) (schemeStackMap a') t₂.hb' ≪≫
      algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map a') (AlgSpace.ofScheme.map t₂.b') ≪≫
      eqToIso (congrArg algebraicSpaceStackMap
        ((Functor.map_comp AlgSpace.ofScheme a' t₂.b').symm.trans
          (congrArg AlgSpace.ofScheme.map ha'b)))
  γ :=
    t₂.γ ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u})
        (eqToIso (congrArg schemeStackMap ha'.symm) ≪≫
          eqToIso (congrArg algebraicSpaceStackMap (Functor.map_comp AlgSpace.ofScheme i₁ a')) ≪≫
          (algebraicSpaceStackMapCompIso (AlgSpace.ofScheme.map i₁)
            (AlgSpace.ofScheme.map a')).symm)
        t₂.h' ≪≫
      Pseudofunctor.StrongTrans.associator (schemeStackMap i₁) (schemeStackMap a') t₂.h'

/-- Point-evaluation formula characterizing the lift bijection `evaluate` via the universal
target morphism `F` on every `V`-valued point of the lifted curve `X'`. -/
def stableMapEvaluateFormula
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model) : Prop :=
  let liftCat := squareZeroLiftCategory t.i p
    ((t.g.left.app ⟨op t.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T.left))))
    ((t.h'.app ⟨op t.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t.T'))))
    (squareZeroFibreComparison t.i p t.g.left t.h' t.γ)
  ∀ (a : liftCat.α) (V : Scheme.{u}) (x : w.X'.obj.obj (op V)),
    let tv := (⟨op V⟩ : LocallyDiscrete Scheme.{u}ᵒᵖ)
    let wx := (w.r'.app tv).toFunctor.obj (ULift.up (Discrete.mk x))
    let v : V ⟶ t.T' := wx.snd.down.as
    let restrictM := (moduli.X.toSchPseudofunctor.map v.op.toLoc).toFunctor
    let restrictB := (B.toSchPseudofunctor.map v.op.toLoc).toFunctor
    let idT' : (schemeStack t.T').toSchPseudofunctor.obj ⟨op t.T'⟩ :=
      ULift.up (Discrete.mk (𝟙 t.T'))
    let η : (p.app ⟨op t.T'⟩).toFunctor.obj a.fst ≅ (t.h'.app ⟨op t.T'⟩).toFunctor.obj idT' :=
      Functor.mapIso
        (CategoricalPullback.π₂ (F := (p.app ⟨op t.T.left⟩).toFunctor)
          (G := (B.toSchPseudofunctor.map t.i.op.toLoc).toFunctor)) a.iso
    let ept : ((schemeStack t.T').toSchPseudofunctor.map v.op.toLoc).toFunctor.obj idT' ≅ wx.snd :=
      eqToIso (congrArg (fun u : V ⟶ t.T' => ULift.up (Discrete.mk u)) (Category.comp_id v))
    let cell := (Cat.Hom.toNatIso (p.naturality v.op.toLoc)).app a.fst ≪≫
      restrictB.mapIso η ≪≫
      ((Cat.Hom.toNatIso (t.h'.naturality v.op.toLoc)).app idT').symm ≪≫
      (t.h'.app tv).toFunctor.mapIso ept ≪≫ wx.iso.symm
    let point : (TauCeti.Stack.twoFiberProduct.{u + 1, u} p q).obj tv := ⟨restrictM.obj a.fst, wx.fst, cell⟩
    (F.app tv).toFunctor.obj point =
      ULift.up (Discrete.mk
        ((w.evaluate (Quotient.mk (isIsomorphicSetoid liftCat.α) a)).val.hom.app (op V) x))

/-- Obstruction-class and lift-difference comparison across all relative cotangent
presentations for a single square-zero lifting test. -/
def stableMapCotangentComparisonClasses
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hB : IsAlgebraicStack B)
    (hU : IsDeligneMumford (twoFibreProductStack p q))
    (hp : HasSeparatedUnramifiedDiagonal p)
    (A : RelativeDmCotangentPresentation p)
    (E : Der moduli.X) (φ : E ⟶ A.cotangentObject hM hB)
    (TY : Modules (schemeStack Y))
    (t : SquareZeroLiftingTest p b)
    (model : StableMapCurveModel y p q F t.T t.g)
    (w : StableMapLiftWitness y p q b F hM hU TY t model)
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop := by
  let U := twoFibreProductStack p q
  let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let P := twoFibreProductStack πU t.g.left
  let πP : StackInGroupoids.Hom P (schemeStack t.T.left) := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t.g.left
  let fP : StackInGroupoids.Hom P (schemeStack Y) := (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t.g.left).vcomp F
  let hP := dmStackFibreProduct_isDeligneMumford πU t.g.left hU hM (SDM t.T.left)
  let Z := twoFibreProductStack p t.h'
  let z : StackInGroupoids.Hom Z (schemeStack t.T') := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p t.h'
  let D := twoFibreProductStack z z
  let J := comparisonIdeal t.i
  let hf := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t.hbT.symm)
  letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let FModule := fixedSourceChartCoefficientModule t.i t.b' y model.X model.π model.f hf
  let FJ := (SheafOfModules.toSheaf (O model.X)).obj FModule
  let Lift := {k : w.X' ⟶ AlgSpace.ofScheme.obj Y //
    w.j ≫ k = model.f ∧ k ≫ AlgSpace.ofScheme.map y = w.π' ≫ AlgSpace.ofScheme.map t.b'}
  let coeff := (SheafOfModules.toSheaf (O model.X)).mapIso w.coeffModule
  let toH₀ (x : dmExtGroup hM (SDM t.T.left) t.g.left E J 0) :=
    dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff 0
      (e.equivAt t.T t.g J w.hJ 0 x)
  let toH₁ (x : dmExtGroup hM (SDM t.T.left) t.g.left E J 1) :=
    dmCohomClassInFixedSource (SDM Y) (SDM t.T.left) hP fP πP model.X model.r TY J coeff 1
      (e.equivAt t.T t.g J w.hJ 1 x)
  let ob := fixedSourceObstructionClass t.i t.hi t.b' y w.j model.π w.π' w.sq w.flat model.f hf
  let globalLifts := fixedSourceObstructionClass_eq_zero_iff_exists_global_lift
    t.i t.hi t.b' y w.j model.π w.π' w.sq model.proper w.flat model.f hf
  let torsor (hne : Nonempty Lift) : AddTorsor (Sheaf.H FJ 0) Lift := w.liftTorsor hne
  exact
    Function.Bijective toH₀ ∧ Function.Bijective toH₁ ∧
    (∀ hne : Nonempty Lift,
      fixedSourceGlobalLiftTorsorActionLaw t.i t.hi t.b' y w.j model.π w.π' w.sq
        model.f hf (w.liftTorsor hne)) ∧
    ∀ (A' : RelativeDmCotangentPresentation (X := Z) (S := schemeStack t.T') z)
      (Bpres : RelativeDmCotangentPresentation (schemeStackMap t.i))
      (AΔ : RelativeDmCotangentPresentation (X := Z) (S := D)
        (relativeStackDiagonal.{u, u + 1} (C := Scheme.{u}) z)),
      let P₀ := squareZeroObstructionAndExtensions hM.isAlgebraicStack hB t.i t.hi p hp
        t.g.left t.h' t.γ A A' Bpres AΔ
      let ops := bfSquareZeroPulledClasses hM hB t.i t.hi p hp t.g.left t.h' t.γ A A' Bpres AΔ φ
      (P₀.2.2.1 = 0 ↔ Nonempty P₀.2.1) ∧
      (∀ (hne : Nonempty P₀.2.1) (x y : P₀.2.1),
        let action := (P₀.2.2.2.2.1 hne).toAddAction.toAddSemigroupAction.toVAdd
        action.vadd (P₀.2.2.2.1 x y) y = x) ∧
      fixedSourceClassComparison ops.1 ops.2 toH₀ toH₁ ob w.evaluate torsor

/-- Naturality of the packaged stable-map comparison under morphisms of affine square-zero
lifting data: the degree-0 and degree-1 comparison squares commute with the induced restriction
maps on `Ext` and étale cohomology, and `evaluate` intertwines restriction of BF lift classes
with precomposition on fixed-source lifts. -/
def stableMapCotangentComparisonBaseChangeNaturality
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop := by
  let U := twoFibreProductStack p q
  let πU : StackInGroupoids.Hom U moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  exact ∀ (t₁ t₂ : SquareZeroLiftingTest p b)
      (a : t₁.T.left ⟶ t₂.T.left) (a' : t₁.T' ⟶ t₂.T')
      (ha : a ≫ t₂.i = t₁.i ≫ a')
      (αg : Cell(schemeStack t₁.T.left, moduli.X; (schemeStackMap a).vcomp t₂.g.left, t₁.g.left))
      (αh' : Cell(schemeStack t₁.T', B; (schemeStackMap a').vcomp t₂.h', t₁.h'))
      (hγ : Bicategory.whiskerRight (B := SchPseudofunctor.{u}) αg.hom p ≫ t₁.γ.hom =
        (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ).hom ≫
          Bicategory.whiskerLeft (B := SchPseudofunctor.{u}) (schemeStackMap t₁.i) αh'.hom),
    let m₁ := models t₁.T t₁.g
    let w₁ := witnesses t₁
    let m₂ := models t₂.T t₂.g
    let w₂ := witnesses t₂
    let hf₁ := m₁.hf.trans (congrArg (fun u => m₁.π ≫ AlgSpace.ofScheme.map u) t₁.hbT.symm)
    let hf₂ := m₂.hf.trans (congrArg (fun u => m₂.π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm)
    ∃ (c : m₁.X ⟶ m₂.X) (c' : w₁.X' ⟶ w₂.X')
      (hc : w₁.j ≫ c' = c ≫ w₂.j)
      (hcπ : c ≫ m₂.π = m₁.π ≫ AlgSpace.ofScheme.map a)
      (hcπ' : c' ≫ w₂.π' = w₁.π' ≫ AlgSpace.ofScheme.map a')
      (hcf : c ≫ m₂.f = m₁.f),
      isTwoFibreProductBaseChangeMap πU t₁.g.left t₂.g.left a αg
        m₁.π m₂.π m₁.r m₂.r m₁.eπ m₂.eπ c hcπ ∧
      isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a' αh'
        w₁.π' w₂.π' w₁.r' w₂.r' w₁.eπ' w₂.eπ' c' hcπ' ∧
      letI : HasExt.{u + 1} (Sheaf (Et m₁.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
      letI : HasExt.{u + 1} (Sheaf (Et m₂.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
      letI : IsClosedImmersion t₁.i := t₁.hi.1
      letI : IsClosedImmersion t₂.i := t₂.hi.1
      let J₁ : Scheme.Modules _ := (Scheme.Modules.pullback t₁.i).obj t₁.i.ker.sheaf
      let J₂ : Scheme.Modules _ := (Scheme.Modules.pullback t₂.i).obj t₂.i.ker.sheaf
      let hJ₁ := Scheme.Modules.isQuasicoherent_pullback t₁.i t₁.i.ker.sheaf
      let hJ₂ := Scheme.Modules.isQuasicoherent_pullback t₂.i t₂.i.ker.sheaf
      let Ω := (HodgeAtoms.schemeDifferentialPair y).1
      let hΩ := HodgeAtoms.schemeDifferentialPair_isQuasicoherent y
      let OS₁ : Sheaf (Et m₁.X) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace m₁.X).toSchPseudofunctor,
          (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf m₁.X)⟩
      let Ω₁ : SheafOfModules.{u + 1} (ringCatSheaf OS₁) := quasiCoherentPullback m₁.X Y m₁.f Ω hΩ
      let M₁ : SheafOfModules.{u + 1} (ringCatSheaf OS₁) :=
        quasiCoherentPullback m₁.X t₁.T.left m₁.π J₁ hJ₁
      let F₁ := (SheafOfModules.toSheaf (O m₁.X)).obj
        (fixedSourceChartCoefficientModule t₁.i t₁.b' y m₁.X m₁.π m₁.f hf₁)
      let OS₂ : Sheaf (Et m₂.X) CommRingCat.{u + 1} :=
        ⟨chartRealizationStructureRingPresheaf (ofAlgSpace m₂.X).toSchPseudofunctor,
          (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
            (chartRealizationStructureRingPresheaf_isSheaf m₂.X)⟩
      let Ω₂ : SheafOfModules.{u + 1} (ringCatSheaf OS₂) := quasiCoherentPullback m₂.X Y m₂.f Ω hΩ
      let M₂ : SheafOfModules.{u + 1} (ringCatSheaf OS₂) :=
        quasiCoherentPullback m₂.X t₂.T.left m₂.π J₂ hJ₂
      let F₂ := (SheafOfModules.toSheaf (O m₂.X)).obj
        (fixedSourceChartCoefficientModule t₂.i t₂.b' y m₂.X m₂.π m₂.f hf₂)
      let Bsq := inverseImageSquareCategory m₁.X m₂.X c
      let p₁ := Bsq.2.1
      let p₂ := Bsq.2.2
      let Charts₂ := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace m₂.X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace m₂.X).toSchPseudofunctor => Q.object)
      let Charts₁ := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace m₁.X).toSchPseudofunctor)
        (fun Q : SchemeChartEtaleObjectData (ofAlgSpace m₁.X).toSchPseudofunctor => Q.object)
      let chartPullbackData := etaleChartAbelianPullbackData m₁.X m₂.X c
      let cInv := chartPullbackData.inverseImage
      let Z₁ := (constantSheaf (Et m₁.X) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
      let Z₂ := (constantSheaf (Et m₂.X) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))
      let ι := chartPullbackData.chartUnit
      let unit₁ := etaleChartIntegerUnitSource m₁.X m₂.X c
      let unit₂ := etaleChartIntegerUnitTarget m₁.X m₂.X c
      ∃ (κ : cInv.obj Z₂ ≅ Z₁),
        unit₂ ≫ ι Z₂ ≫ Functor.whiskerLeft p₁.op κ.hom.hom = unit₁ ∧
      ∃ (hAdd : cInv.Additive) (hLim : PreservesFiniteLimits cInv)
        (hColim : PreservesFiniteColimits cInv),
        letI := hAdd
        letI := hLim
        letI := hColim
        ∃ (k : (Scheme.Modules.pullback a').obj t₂.i.ker.sheaf ⟶ t₁.i.ker.sheaf)
          (φ : cInv.obj F₂ ⟶ F₁),
          k ≫ t₁.i.ker.sheafι = t₂.i.ker.pullbackSheafHom a' ≫ (t₂.i.ker.comap a').sheafι ∧
          (let m : (Scheme.Modules.pullback a).obj J₂ ⟶ J₁ :=
            (Scheme.Modules.pullback a).map t₂.i.conormalObjIsoPullbackKer.inv ≫
              HodgeAtoms.Stack.conormalSquareMap ha.symm ≫ t₁.i.conormalObjIsoPullbackKer.hom
           (etaleChartCoefficientEvaluationCompatibility y a (t₁.i ≫ t₁.b')
             (t₂.i ≫ t₂.b') c m₁.π m₁.f hf₁ m₂.π m₂.f hf₂ J₁ hJ₁ J₂ hJ₂ m φ)) ∧
          let transfer (n : ℕ) (z : Sheaf.H F₂ n) : Sheaf.H F₁ n :=
            Sheaf.H.map φ n (Sheaf.H.pullback cInv κ.inv F₂ n z)
          let hP₁ := dmStackFibreProduct_isDeligneMumford πU t₁.g.left hU hM (SDM t₁.T.left)
          let hP₂ := dmStackFibreProduct_isDeligneMumford πU t₂.g.left hU hM (SDM t₂.T.left)
          let fP₁ : StackInGroupoids.Hom (twoFibreProductStack πU t₁.g.left) (schemeStack Y) :=
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t₁.g.left).vcomp F
          let fP₂ : StackInGroupoids.Hom (twoFibreProductStack πU t₂.g.left) (schemeStack Y) :=
            (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t₂.g.left).vcomp F
          let πP₁ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t₁.g.left
          let πP₂ := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t₂.g.left
          let coeff₁ := (SheafOfModules.toSheaf (O m₁.X)).mapIso w₁.coeffModule
          let coeff₂ := (SheafOfModules.toSheaf (O m₂.X)).mapIso w₂.coeffModule
          let toH₁_0 (x : dmExtGroup hM (SDM t₁.T.left) t₁.g.left E (comparisonIdeal t₁.i) 0) :=
            dmCohomClassInFixedSource (SDM Y) (SDM t₁.T.left) hP₁ fP₁ πP₁ m₁.X m₁.r TY
              (comparisonIdeal t₁.i) coeff₁ 0
                (e.equivAt t₁.T t₁.g (comparisonIdeal t₁.i) w₁.hJ 0 x)
          let toH₁_1 (x : dmExtGroup hM (SDM t₁.T.left) t₁.g.left E (comparisonIdeal t₁.i) 1) :=
            dmCohomClassInFixedSource (SDM Y) (SDM t₁.T.left) hP₁ fP₁ πP₁ m₁.X m₁.r TY
              (comparisonIdeal t₁.i) coeff₁ 1
                (e.equivAt t₁.T t₁.g (comparisonIdeal t₁.i) w₁.hJ 1 x)
          let toH₂_0 (x : dmExtGroup hM (SDM t₂.T.left) t₂.g.left E (comparisonIdeal t₂.i) 0) :=
            dmCohomClassInFixedSource (SDM Y) (SDM t₂.T.left) hP₂ fP₂ πP₂ m₂.X m₂.r TY
              (comparisonIdeal t₂.i) coeff₂ 0
                (e.equivAt t₂.T t₂.g (comparisonIdeal t₂.i) w₂.hJ 0 x)
          let toH₂_1 (x : dmExtGroup hM (SDM t₂.T.left) t₂.g.left E (comparisonIdeal t₂.i) 1) :=
            dmCohomClassInFixedSource (SDM Y) (SDM t₂.T.left) hP₂ fP₂ πP₂ m₂.X m₂.r TY
              (comparisonIdeal t₂.i) coeff₂ 1
                (e.equivAt t₂.T t₂.g (comparisonIdeal t₂.i) w₂.hJ 1 x)
          let compIso := (dmDerivedPullbackCompIso t₂.g.left (schemeStackMap a)
            hM (SDM t₂.T.left) (SDM t₁.T.left)).symm.app E ≪≫
            (dmEtaleDerivedTwoMorphism hM (SDM t₁.T.left) αg).app E
          let restrict := squareZeroEtaleHomRestriction t₂.hi t₁.hi ha compIso
          let ρ₀ := squareZeroLiftClassesPullback ha p t₂.g.left t₂.h' t₂.γ
          let eDiag := squareZeroLiftingDiagramTwoIso t₁.i p
            ((schemeStackMap a).vcomp t₂.g.left) t₁.g.left
            ((schemeStackMap a').vcomp t₂.h') t₁.h'
            (squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ) t₁.γ
            αg αh' hγ
          let ρ := fun ℓ => liftClassesChangeDiagram
            ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
              (squareZeroLiftComparisonSquare t₁.i p)) eDiag (ρ₀ ℓ)
          (∀ x : dmExtGroup hM (SDM t₂.T.left) t₂.g.left E (comparisonIdeal t₂.i) 1,
            toH₁_1 (restrict (-1) x) = transfer 1 (toH₂_1 x)) ∧
          (∀ x : dmExtGroup hM (SDM t₂.T.left) t₂.g.left E (comparisonIdeal t₂.i) 0,
            toH₁_0 (restrict 0 x) = transfer 0 (toH₂_0 x)) ∧
          (∀ ℓ : isomorphismClasses.obj (squareZeroLiftCategory t₂.i p
              ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
              ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
              (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ)),
            (w₁.evaluate (ρ ℓ)).val = c' ≫ (w₂.evaluate ℓ).val)

/-- The étale ideal-change morphism for a square of square-zero thickenings
with identity on the closed scheme, using `squareZeroEtaleCoefficientMap`. -/
def squareZeroIdealChangeMap
    {T T₁' T₂' : Scheme.{u}}
    {i₁ : T ⟶ T₁'} {i₂ : T ⟶ T₂'} (hi₁ : Thickening i₁) (hi₂ : Thickening i₂)
    {a' : T₁' ⟶ T₂'} (ha' : i₁ ≫ a' = i₂) :
    comparisonIdeal i₂ ⟶ comparisonIdeal i₁ :=
  let ha : 𝟙 T ≫ i₂ = i₁ ≫ a' := (Category.id_comp i₂).trans ha'.symm
  let hT := SDM T
  let idCell : Cell(schemeStack T, schemeStack T;
      Pseudofunctor.StrongTrans.id (schemeStack T).toSchPseudofunctor,
      schemeStackMap (𝟙 T)) :=
    (CategoryTheory.Pseudofunctor.ofPresheafMapId
      (AlgSpace.toPresheaf.obj (AlgSpace.ofScheme.obj T))).symm ≪≫
      eqToIso (congrArg algebraicSpaceStackMap (CategoryTheory.Functor.map_id AlgSpace.ofScheme T).symm)
  (dmModulePullbackIdIso hT (comparisonIdeal i₂)).hom ≫
    (dmModulePullbackTwoIso hT hT idCell (comparisonIdeal i₂)).hom ≫
    squareZeroEtaleCoefficientMap hi₂ hi₁ (a := 𝟙 T) (b := a') ha

/-- Characterization of a map of fixed-source coefficient sheaves for a change of square-zero
extension. On `Spec R` let `J₂ = i₂^*(i₂.ker.sheaf)` and `J₁ = i₁^*(i₁.ker.sheaf)`.
The chartwise pullbacks of `J₂` and `J₁` along `π` are `K₂` and `K₁`.
The differential sheaf `ΩX` is the chartwise pullback along `f` of the relative differentials
of `y`. The witnesses identify the global sections of the kernel modules with the extension
ideals, and `k` respects the ideal inclusions. The induced map `v : J₂ ⟶ J₁` corresponds to
`m` under the witness isomorphisms. Evaluating `φ(D)` in `K₁` agrees on each chart with
evaluating `D` in `K₂` and applying the chartwise pullback of `v`. -/
def isChangeIdealCoefficientMap
    {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    (X : AlgSpace.{u}) (π : X ⟶ AlgSpace.ofScheme.obj (Spec (CommRingCat.of R)))
    (f : X ⟶ AlgSpace.ofScheme.obj Y)
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hf₂ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))))
    (hf₁ : f ≫ AlgSpace.ofScheme.map y =
      π ≫ AlgSpace.ofScheme.map (Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))))
    (φ : (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))) y X π f hf₂) ⟶
      (SheafOfModules.toSheaf (O X)).obj
        (fixedSourceChartCoefficientModule
          (Spec.map (CommRingCat.ofHom extE'.π.toRingHom))
          (Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))) y X π f hf₁)) : Prop :=
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let F₂ := (SheafOfModules.toSheaf (O X)).obj
    (fixedSourceChartCoefficientModule i₂ b₂' y X π f hf₂)
  let T_sch := Spec (CommRingCat.of R)
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let J₂ := (Scheme.Modules.pullback i₂).obj i₂.ker.sheaf
  let J₁ := (Scheme.Modules.pullback i₁).obj i₁.ker.sheaf
  let hJ₂ := Scheme.Modules.isQuasicoherent_pullback i₂ i₂.ker.sheaf
  let hJ₁ := Scheme.Modules.isQuasicoherent_pullback i₁ i₁.ker.sheaf
  let M₀ := tilde (ModuleCat.of (CommRingCat.of R) M_mod)
  let N₀ := tilde (ModuleCat.of (CommRingCat.of R) N_mod)
  let Ω := (HodgeAtoms.schemeDifferentialPair y).1
  let OS : Sheaf (Et X) CommRingCat.{u + 1} :=
    ⟨chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor,
      (Presheaf.isSheaf_iff_isSheaf_comp _ _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).2
        (chartRealizationStructureRingPresheaf_isSheaf X)⟩
  let ΩX : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X Y f Ω (HodgeAtoms.schemeDifferentialPair_isQuasicoherent y)
  let K₂ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₂ hJ₂
  let K₁ : SheafOfModules.{u + 1} (ringCatSheaf OS) :=
    quasiCoherentPullback X T_sch π J₁ hJ₁
  let ChartsX := InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
    (fun Q : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => Q.object)
  ∃ (eM : J₂ ≅ M₀) (eN : J₁ ≅ N₀)
      (k : (Scheme.Modules.pullback a').obj i₂.ker.sheaf ⟶ i₁.ker.sheaf),
    (∀ x : M_mod, ∃ s : Γ(i₂.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE.Ring)).hom (i₂.ker.sheafι.app ⊤ s) = extE.ι x ∧
      eM.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₂).unit.app i₂.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) M_mod) ⊤ x) ∧
    (∀ x : N_mod, ∃ s : Γ(i₁.ker.sheaf, ⊤),
      (Scheme.ΓSpecIso (CommRingCat.of extE'.Ring)).hom (i₁.ker.sheafι.app ⊤ s) =
        extE'.ι x ∧
      eN.hom.app ⊤
        (((Scheme.Modules.pullbackPushforwardAdjunction i₁).unit.app i₁.ker.sheaf).app ⊤ s) =
        tilde.toOpen (R := CommRingCat.of R) (ModuleCat.of (CommRingCat.of R) N_mod) ⊤ x) ∧
    k ≫ i₁.ker.sheafι = i₂.ker.pullbackSheafHom a' ≫ (i₂.ker.comap a').sheafι ∧
    let v : J₂ ⟶ J₁ :=
      (Scheme.Modules.pullbackCongr ha'.symm).hom.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullbackComp i₁ a').inv.app i₂.ker.sheaf ≫
        (Scheme.Modules.pullback i₁).map k
    v ≫ eN.hom = eM.hom ≫ tilde.map (ModuleCat.ofHom m) ∧
    ∀ (V : ChartsX) (D : F₂.obj.obj (op V)) (x : ΩX.val.obj (op V)),
      let tv := schemeChartToBase V (algebraicSpaceStackMap π)
      let eval := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₂ V D).val.app
        (op (Over.mk (𝟙 V)))
      let evalNew := (SheafOfModules.ihomObjEquiv (R := OS) ΩX K₁ V
        (φ.hom.app (op V) D)).val.app (op (Over.mk (𝟙 V)))
      evalNew x = ULift.up (((Scheme.Modules.pullback tv).map v).app ⊤ (eval x).down)

/-- Degree-0 and degree-1 cohomology comparison squares for a change of square-zero ideal
on a fixed closed-fibre curve model. -/
def stableMapChangeIdealCohomComm
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁')
    (φ : (SheafOfModules.toSheaf (O (models t₂.T t₂.g).X)).obj
        (fixedSourceChartCoefficientModule t₂.i t₂.b' y (models t₂.T t₂.g).X
          (models t₂.T t₂.g).π (models t₂.T t₂.g).f
          ((models t₂.T t₂.g).hf.trans
            (congrArg (fun u => (models t₂.T t₂.g).π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm))) ⟶
      (SheafOfModules.toSheaf (O (models t₂.T t₂.g).X)).obj
        (fixedSourceChartCoefficientModule i₁ b₁' y (models t₂.T t₂.g).X
          (models t₂.T t₂.g).π (models t₂.T t₂.g).f
          ((models t₂.T t₂.g).hf.trans
            (congrArg (fun u => (models t₂.T t₂.g).π ≫ AlgSpace.ofScheme.map u) hb₁.symm)))) :
    Prop := by
  let t₁ := pushoutSquareZeroLiftingTest t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b
  let model := models t₂.T t₂.g
  let w₂ := witnesses t₂
  let w₁ := witnesses t₁
  letI : HasExt.{u + 1} (Sheaf (Et model.X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  let πU : StackInGroupoids.Hom (twoFibreProductStack p q) moduli.X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q
  let hT := SDM t₂.T.left
  let α : comparisonIdeal t₂.i ⟶ comparisonIdeal i₁ := squareZeroIdealChangeMap hi₁ t₂.hi ha'
  let hP := dmStackFibreProduct_isDeligneMumford πU t₂.g.left hU hM hT
  let fP : StackInGroupoids.Hom (twoFibreProductStack πU t₂.g.left) (schemeStack Y) :=
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} πU t₂.g.left).vcomp F
  let πP := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} πU t₂.g.left
  let coeff₂ := (SheafOfModules.toSheaf (O model.X)).mapIso w₂.coeffModule
  let coeff₁ := (SheafOfModules.toSheaf (O model.X)).mapIso w₁.coeffModule
  let toH₂_0 (x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal t₂.i) 0) :=
    dmCohomClassInFixedSource (SDM Y) hT hP fP πP model.X model.r TY
      (comparisonIdeal t₂.i) coeff₂ 0 (e.equivAt t₂.T t₂.g (comparisonIdeal t₂.i) w₂.hJ 0 x)
  let toH₂_1 (x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal t₂.i) 1) :=
    dmCohomClassInFixedSource (SDM Y) hT hP fP πP model.X model.r TY
      (comparisonIdeal t₂.i) coeff₂ 1 (e.equivAt t₂.T t₂.g (comparisonIdeal t₂.i) w₂.hJ 1 x)
  let toH₁_0 (x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal i₁) 0) :=
    dmCohomClassInFixedSource (SDM Y) hT hP fP πP model.X model.r TY
      (comparisonIdeal i₁) coeff₁ 0 (e.equivAt t₂.T t₂.g (comparisonIdeal i₁) w₁.hJ 0 x)
  let toH₁_1 (x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal i₁) 1) :=
    dmCohomClassInFixedSource (SDM Y) hT hP fP πP model.X model.r TY
      (comparisonIdeal i₁) coeff₁ 1 (e.equivAt t₂.T t₂.g (comparisonIdeal i₁) w₁.hJ 1 x)
  exact
    (∀ x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal t₂.i) 1,
      toH₁_1 (x ≫ (DerivedCategory.singleFunctor (Modules (schemeStack t₂.T.left)) (-1)).map α) =
        Sheaf.H.map φ 1 (toH₂_1 x)) ∧
    (∀ x : dmExtGroup hM hT t₂.g.left E (comparisonIdeal t₂.i) 0,
      toH₁_0 (x ≫ (DerivedCategory.singleFunctor (Modules (schemeStack t₂.T.left)) 0).map α) =
        Sheaf.H.map φ 0 (toH₂_0 x))

/-- Compatibility of `evaluate` with pushforward of BF lift classes and precomposition by `c'`
for a change of square-zero ideal fixing the closed affine scheme `T`. The final clause compares
lift classes by pulling them back along the identity square `ha`, then changing the categorical
pullback diagram along `eDiag`. -/
def stableMapChangeIdealLiftCompat
    {S Y : Scheme.{u}} (y : Y ⟶ S) [Smooth y] {moduli : StackOver S}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack S))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over S) [IsAffine T.left] (g : StackOver.Hom (schemeOverStack T) moduli),
      StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (t₂ : SquareZeroLiftingTest p b)
    {T₁' : Scheme.{u}} [IsAffine T₁']
    (i₁ : t₂.T.left ⟶ T₁') (hi₁ : Thickening i₁)
    (b₁' : T₁' ⟶ S) (hb₁ : i₁ ≫ b₁' = t₂.T.hom)
    (a' : T₁' ⟶ t₂.T') (ha' : i₁ ≫ a' = t₂.i) (ha'b : a' ≫ t₂.b' = b₁')
    (c' : (witnesses (pushoutSquareZeroLiftingTest t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b)).X' ⟶
      (witnesses t₂).X') : Prop :=
  let t₁ := pushoutSquareZeroLiftingTest t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b
  let w₂ := witnesses t₂
  let w₁ := witnesses t₁
  let ha : 𝟙 t₂.T.left ≫ t₂.i = i₁ ≫ a' := (Category.id_comp t₂.i).trans ha'.symm
  let ρ₀ := squareZeroLiftClassesPullback ha p t₂.g.left t₂.h' t₂.γ
  let gu := (schemeStackMap (𝟙 t₂.T.left)).vcomp t₂.g.left
  let γu := squareZeroLiftingCellPullback ha p t₂.g.left t₂.h' t₂.γ
  let ptId : (gu.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))) ≅
      (t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))) :=
    (t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.mapIso
      (eqToIso (congrArg (fun u : t₂.T.left ⟶ t₂.T.left => ULift.up (Discrete.mk u))
        (Category.comp_id (𝟙 t₂.T.left))))
  ∃ sq' : IsPullback c' w₁.π' w₂.π' (AlgSpace.ofScheme.map a'),
    w₁.j ≫ c' = w₂.j ∧
    isTwoFibreProductBaseChangeMap q t₁.h' t₂.h' a'
      (@Iso.refl _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack t₁.T').toSchPseudofunctor) (G := B.toSchPseudofunctor)) t₁.h')
      w₁.π' w₂.π' w₁.r' w₂.r' w₁.eπ' w₂.eπ' c' sq'.w ∧
    ∃ eDiag :
      (⟨(gu.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))),
        (t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))),
        squareZeroFibreComparison i₁ p gu t₁.h' γu⟩ :
        CategoricalPullback (p.app ⟨op t₂.T.left⟩).toFunctor
          (B.toSchPseudofunctor.map i₁.op.toLoc).toFunctor) ≅
      ⟨(t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))),
        (t₁.h'.app ⟨op t₁.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₁.T'))),
        squareZeroFibreComparison i₁ p t₂.g.left t₁.h' t₁.γ⟩,
    eDiag.hom.fst = ptId.hom ∧ eDiag.hom.snd = 𝟙 _ ∧
    ∀ ℓ : isomorphismClasses.obj (squareZeroLiftCategory t₂.i p
        ((t₂.g.left.app ⟨op t₂.T.left⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T.left))))
        ((t₂.h'.app ⟨op t₂.T'⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 t₂.T'))))
        (squareZeroFibreComparison t₂.i p t₂.g.left t₂.h' t₂.γ)),
      let ρℓ := liftClassesChangeDiagram
        ((CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback _ _ _).obj
          (squareZeroLiftComparisonSquare i₁ p)) eDiag (ρ₀ ℓ)
      (w₁.evaluate ρℓ).val = c' ≫ (w₂.evaluate ℓ).val

/-- Change-of-ideal naturality condition for a morphism of affine square-zero extensions
`extE → extE'` covering a module homomorphism `m : M_mod →ₗ[R] N_mod`. -/
def stableMapChangeIdealNaturalityAt
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY)
    {R : Type u} [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod)
    (extE' : TauCeti.SquareZeroExtension.{u} A R N_mod)
    (toPush : extE.Ring →ₐ[A] extE'.Ring)
    (m : M_mod →ₗ[R] N_mod)
    (hi₂ : Thickening (Spec.map (CommRingCat.ofHom extE.π.toRingHom)))
    (hi₁ : Thickening (Spec.map (CommRingCat.ofHom extE'.π.toRingHom)))
    (ha' : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom toPush.toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hb₂ : Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (hb₁ : Spec.map (CommRingCat.ofHom extE'.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (ha'b : Spec.map (CommRingCat.ofHom toPush.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring)))
    (g : StackOver.Hom
      (schemeOverStack (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))) moduli)
    (h₂' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of extE.Ring))) B)
    (hb₂' : Cell(schemeStack (Spec (CommRingCat.of extE.Ring)), schemeStack (Spec (CommRingCat.of A));
      h₂'.vcomp b, schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)))))
    (γ₂ : Cell(schemeStack (Spec (CommRingCat.of R)), B;
      g.left.vcomp p, (schemeStackMap (Spec.map (CommRingCat.ofHom extE.π.toRingHom))).vcomp h₂')) :
    Prop :=
  let S : Scheme.{u} := Spec (CommRingCat.of A)
  let T_over : Over S := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R)))
  letI : IsAffine T_over.left := inferInstanceAs (IsAffine (Spec (CommRingCat.of R)))
  let i₂ := Spec.map (CommRingCat.ofHom extE.π.toRingHom)
  let b₂' := Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring))
  let i₁ := Spec.map (CommRingCat.ofHom extE'.π.toRingHom)
  let b₁' := Spec.map (CommRingCat.ofHom (algebraMap A extE'.Ring))
  let a' := Spec.map (CommRingCat.ofHom toPush.toRingHom)
  let t₂ : SquareZeroLiftingTest p b :=
    { T := T_over, affineT := inferInstance, g := g,
      T' := Spec (CommRingCat.of extE.Ring), affineT' := inferInstance,
      i := i₂, hi := hi₂, b' := b₂', hbT := hb₂, h' := h₂', hb' := hb₂', γ := γ₂ }
  let model := models t₂.T t₂.g
  let hf₂ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) t₂.hbT.symm)
  let hf₁ := model.hf.trans (congrArg (fun u => model.π ≫ AlgSpace.ofScheme.map u) hb₁.symm)
  let hf₂' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₂ ≫ b₂') := hf₂
  let hf₁' : model.f ≫ AlgSpace.ofScheme.map y =
      model.π ≫ AlgSpace.ofScheme.map (i₁ ≫ b₁') := hf₁
  (∃ c', stableMapChangeIdealLiftCompat y p q b F hM hU TY models witnesses
      t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b c') ∧
  ∃ (φ : (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule t₂.i t₂.b' y model.X model.π model.f hf₂) ⟶
      (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule i₁ b₁' y model.X model.π model.f hf₁))
    (φ' : (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule i₂ b₂' y model.X model.π model.f hf₂') ⟶
      (SheafOfModules.toSheaf (O model.X)).obj
        (fixedSourceChartCoefficientModule i₁ b₁' y model.X model.π model.f hf₁')),
    HEq φ φ' ∧
    isChangeIdealCoefficientMap extE extE' toPush m y model.X model.π model.f ha' hf₂' hf₁' φ' ∧
    stableMapChangeIdealCohomComm y p q b F hM hU E TY models witnesses e
      t₂ i₁ hi₁ b₁' hb₁ a' ha' ha'b φ

/-- Naturality of the packaged stable-map comparison under change of square-zero ideal `J`
along a module map `m : M →ₗ[R] N` (pushout of an affine square-zero extension): on the same
closed-fibre curve `X`, the degree-0 and degree-1 comparison squares commute with the induced
ideal map on `Ext` and coefficient-sheaf map on étale cohomology, and `evaluate` intertwines
pushforward of BF lift classes with precomposition along the base-changed thickening. -/
def stableMapCotangentComparisonChangeIdealNaturality
    {A : Type u} [CommRing A]
    {Y : Scheme.{u}} (y : Y ⟶ Spec (CommRingCat.of A)) [Smooth y]
    {moduli : StackOver (Spec (CommRingCat.of A))}
    {B C : StackInGroupoids.{u}}
    (p : StackInGroupoids.Hom moduli.X B) (q : StackInGroupoids.Hom C B)
    (b : StackInGroupoids.Hom B (schemeStack (Spec (CommRingCat.of A))))
    (F : StackInGroupoids.Hom (twoFibreProductStack p q) (schemeStack Y))
    (hM : IsDeligneMumford moduli.X) (hU : IsDeligneMumford (twoFibreProductStack p q))
    (E : Der moduli.X) (TY : Modules (schemeStack Y))
    (models : ∀ (T : Over (Spec (CommRingCat.of A))) [IsAffine T.left]
      (g : StackOver.Hom (schemeOverStack T) moduli), StableMapCurveModel y p q F T g)
    (witnesses : ∀ t : SquareZeroLiftingTest p b,
      StableMapLiftWitness y p q b F hM hU TY t (models t.T t.g))
    (e : DmObstructionGroupEquivalences (moduli := moduli)
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p q) F hM hU (SDM Y) E TY) : Prop :=
  ∀ {R : Type u} [CommRing R] [Algebra A R]
    {M_mod N_mod : Type u} [AddCommGroup M_mod] [Module R M_mod]
    [AddCommGroup N_mod] [Module R N_mod]
    (extE : TauCeti.SquareZeroExtension.{u} A R M_mod) (m : M_mod →ₗ[R] N_mod)
    (hi₂ : Thickening (Spec.map (CommRingCat.ofHom extE.π.toRingHom)))
    (hi₁ : Thickening (Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom)))
    (ha' : Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (extE.toPushout m).toRingHom) =
      Spec.map (CommRingCat.ofHom extE.π.toRingHom))
    (hb₂ : Spec.map (CommRingCat.ofHom extE.π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (hb₁ : Spec.map (CommRingCat.ofHom (extE.pushout m).π.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A (extE.pushout m).Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A R)))
    (ha'b : Spec.map (CommRingCat.ofHom (extE.toPushout m).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)) =
      Spec.map (CommRingCat.ofHom (algebraMap A (extE.pushout m).Ring)))
    (g : StackOver.Hom
      (schemeOverStack (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap A R))))) moduli)
    (h₂' : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of extE.Ring))) B)
    (hb₂' : Cell(schemeStack (Spec (CommRingCat.of extE.Ring)), schemeStack (Spec (CommRingCat.of A));
      h₂'.vcomp b, schemeStackMap (Spec.map (CommRingCat.ofHom (algebraMap A extE.Ring)))))
    (γ₂ : Cell(schemeStack (Spec (CommRingCat.of R)), B;
      g.left.vcomp p, (schemeStackMap (Spec.map (CommRingCat.ofHom extE.π.toRingHom))).vcomp h₂')),
    stableMapChangeIdealNaturalityAt y p q b F hM hU E TY models witnesses e
      extE (extE.pushout m) (extE.toPushout m) m hi₂ hi₁ ha' hb₂ hb₁ ha'b g h₂' hb₂' γ₂

end HodgeAtoms.Stack
