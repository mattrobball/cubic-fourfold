module


public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.normalChartEtaleModule
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInQuotientRing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


end

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))






set_option backward.isDefEq.respectTransparency false in
/-- The map from the pulled-back ambient ideal to the étale conormal module
is the adjoint of the kernel comparison followed by extension of scalars. -/
def isChartConormalModuleMap {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let G := Sheaf.modulePullback.{u+1} _ _ g
    let I := (normalChartEtaleModule P).obj i.ker.sheaf
    let K := cotangentKernelInSourceRing.{u+1} g.structureMap
    let Q := cotangentKernelInQuotientRing.{u+1} g.structureMap
    (F.obj I ≅ K) → (G.obj I ⟶ Q) → Prop := by
  intro hP hU g A inverseImage F G I K Q k m
  let φ := g.structureMap
  let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map φ ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u+1} _).inv.app (ringCatSheaf (EtaleRing U))
  let extension := SheafOfModules.pullbackPushforwardAdjunction.{u+1} (F := 𝟭 _) ψ
  let adj := Sheaf.modulePullbackDirectImageAdjunction.{u+1} _ _ g
  let adjGeom := Sheaf.modulePullbackDirectImageAdjunction.{u+1} _ _ inverseImage
  let sourceKernelThenExtensionUnit := k.hom ≫ extension.unit.app K
  let directMate := adj.homEquiv I Q m
  let geomMate := adjGeom.homEquiv I _ sourceKernelThenExtensionUnit
  let J := etaleTopology (schemeStack P).toSchPseudofunctor
  let underlying := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
    sheafCompose J (forget AddCommGrpCat.{u+1})
  let e := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
  let e' := eqToIso (Sheaf.moduleDirectImage_comp_underlying inverseImage)
  let directUnderlyingMate := underlying.map directMate ≫ e.hom.app Q
  let geometricUnderlyingMate := underlying.map geomMate ≫
    e'.hom.app ((SheafOfModules.pushforward ψ).obj Q)
  exact HEq directUnderlyingMate geometricUnderlyingMate


end HodgeAtoms.Stack
