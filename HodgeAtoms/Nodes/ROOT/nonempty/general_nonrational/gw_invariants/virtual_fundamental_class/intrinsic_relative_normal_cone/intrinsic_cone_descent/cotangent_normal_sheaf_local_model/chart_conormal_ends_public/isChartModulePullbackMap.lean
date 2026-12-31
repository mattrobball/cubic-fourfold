module


public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_etale_zariski_ringed_square
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
public import TauCeti.AlgebraicGeometry.Scheme.Opens
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat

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
/-- The scheme pullback unit, transported through the specified Zariski
realizations and the étale-Zariski ringed square, agrees sectionwise with the
mate of the étale pullback map. -/
def isChartModulePullbackMap {U P : Scheme.{u}} (i : U ⟶ P) (N : P.Modules)
    (A : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))
    (B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing U)))
    (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj N.val ≅
      schemeEtaleZariskiModulePresheaf P A)
    (rU : uliftModulePresheaf.{u+1} U.ringCatSheaf.obj
        ((Scheme.Modules.pullback i).obj N).val ≅ schemeEtaleZariskiModulePresheaf U B) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    ((Sheaf.modulePullback.{u+1} _ _ g).obj A ⟶ B) → Prop := by
  intro hP hU g m
  let εP := etaleZariskiRingedToposMorphism P
  let εU := etaleZariskiRingedToposMorphism U
  let rZ := zariskiLiftedRingedToposMorphism.{u,u+1} i
  let adj := Sheaf.modulePullbackDirectImageAdjunction _ _ g
  let mate := adj.homEquiv _ _ m
  let nativeAdj := Scheme.Modules.pullbackPushforwardAdjunction i
  let nativeMate := nativeAdj.unit.app N
  let D := eqToIso (Sheaf.moduleDirectImage_comp_underlying g)
  let DP := eqToIso (Sheaf.moduleDirectImage_comp_underlying εP)
  let DU := eqToIso (Sheaf.moduleDirectImage_comp_underlying εU)
  let J := etaleTopology (schemeStack U).toSchPseudofunctor
  let I := etaleTopology (schemeStack P).toSchPseudofunctor
  let flatP := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing P)) ⋙
    sheafCompose I (forget AddCommGrpCat.{u+1})
  let flatU := SheafOfModules.toSheaf (ringCatSheaf (EtaleRing U)) ⋙
    sheafCompose J (forget AddCommGrpCat.{u+1})
  let topologySquareComparison := (schemeEtaleZariskiRingedSquare i).choose.toGeometricIso.beta
  let opens : P.Opens ≌ AsSmall.{u+1} P.Opens := AsSmall.equiv
  exact ∀ (W : P.Opens) (s : N.val.obj (op W)),
    let V := (TopologicalSpace.Opens.map i.base).obj W
    let W' := op (opens.functor.obj W)
    let s₀ := rP.hom.app (op W) (ULift.up s)
    let s₁ := (εP.geometric.R.map (flatP.map mate)).hom.app W' ((DP.app A).hom.hom.app W' s₀)
    let s₂ := (εP.geometric.R.map (D.hom.app B)).hom.app W' s₁
    let s₃ := (topologySquareComparison.inv.app (flatU.obj B)).hom.app W' s₂
    let s₄ := (rZ.geometric.R.map (DU.inv.app B)).hom.app W' s₃
    rU.hom.app (op V) (ULift.up (nativeMate.val.app (op W) s)) = s₄



end HodgeAtoms.Stack
