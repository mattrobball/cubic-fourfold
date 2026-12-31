module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.test_pairing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.single_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.pairing_left
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.coevaluation_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_monoidal_triangle
public section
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

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
open Functor.LaxMonoidal Functor.OplaxMonoidal
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_pairing_naturality"]
theorem dmTraceKernel_pairing_naturality
    {Y P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y) (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (v : StackInGroupoids.Hom P₁ P) (ef : Cell(P₁, Y; v.vcomp f, f₁))
    (TY : DifferentialStackModules Y) (B : Der[Y]) [pair : ExactPairing ((S₀[Y]).obj TY) B] :
    let T := (S₀[Y]).obj TY
    let V := (S₀[P]).obj (dmModulePullbackObj hY hP f TY)
    let V₁ := (S₀[P₁]).obj (dmModulePullbackObj hY hP₁ f₁ TY)
    let G := dmStackDerivedPullback f hY hP
    let G₁ := dmStackDerivedPullback f₁ hY hP₁
    let L := dmStackDerivedPullback v hP hP₁
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    letI : L.Braided := pullback_symmetric_monoidal _ _ φ
    letI : G.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hP)
    letI : G₁.Braided := pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f₁ hY hP₁)
    let α := (etaleModuleCompIso f v hY hP hP₁).inv.app TY ≫
      (etaleModuleTwoIso ef hY hP₁).hom.app TY
    let m := ringedToposSinglePullbackComparison φ 0 (dmModulePullbackObj hY hP f TY) ≫
      (S₀[P₁]).map α
    let p := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f hY hP) 0 TY
    let p₁ := ringedToposSinglePullbackComparison (inducedEtaleRingedToposMorphism f₁ hY hP₁) 0 TY
    let σ := (dmDerivedPullbackCompIso f v hY hP hP₁).symm ≪≫ dmEtaleDerivedTwoMorphism hY hP₁ ef
    ∀ {D : Der[P]} {D₁ : Der[P₁]} [e : ExactPairing V D] [e₁ : ExactPairing V₁ D₁]
      (q : G.obj B ⟶ D) (q₁ : G₁.obj B ⟶ D₁) (d : L.obj D ⟶ D₁),
      L.map q ≫ d = σ.hom.app B ≫ q₁ →
      η_ V D = ε G ≫ G.map (η_ T B) ≫ δ G T B ≫ (p ⊗ₘ q) →
      η_ V₁ D₁ = ε G₁ ≫ G₁.map (η_ T B) ≫ δ G₁ T B ≫ (p₁ ⊗ₘ q₁) →
      η_ V₁ D₁ = ε L ≫ L.map (η_ V D) ≫ δ L V D ≫ (m ⊗ₘ d) := by
  refine fun {D D₁} e e₁ q q₁ d hq h h₁ => ?_
  exact @dmTraceKernel_coevaluation_transport _ _ _ _ _ _ _ _ _
    (dmStackDerivedPullback f hY hP) (dmStackDerivedPullback v hP hP₁)
    (dmStackDerivedPullback f₁ hY hP₁)
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f hY hP)).toMonoidal
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism v hP hP₁)).toMonoidal
    (pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism f₁ hY hP₁)).toMonoidal
    _ (forgettingCotangentTriangle_isMonoidal f v f₁ ef hP hY hP₁)
    _ _ _ _ _ _ pair
    e e₁ _ q _ q₁ _ d
    (dmTraceKernel_test_pairing_left hY hP hP₁ f f₁ v ef TY) hq h h₁

end HodgeAtoms.Stack
