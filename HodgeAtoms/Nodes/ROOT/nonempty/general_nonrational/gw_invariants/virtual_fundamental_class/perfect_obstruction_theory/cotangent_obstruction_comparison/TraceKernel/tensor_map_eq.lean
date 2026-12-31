module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification_public.dmModulePullbackObj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleTwoIso.api

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false


local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

open Functor.LaxMonoidal Functor.OplaxMonoidal

set_option synthInstance.maxSize 512
local notation "S₀[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0

@[blueprint "HodgeAtoms.Stack.dmTraceKernel_tensor_map_eq"]
theorem dmTraceKernel_tensor_map_eq
    {Y T T₁ P P₁ : StackInGroupoids.{0}}
    (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hT₁ : IsDeligneMumford T₁)
    (hP : IsDeligneMumford P) (hP₁ : IsDeligneMumford P₁)
    (u : StackInGroupoids.Hom T₁ T)
    (f : StackInGroupoids.Hom P Y) (f₁ : StackInGroupoids.Hom P₁ Y)
    (t : StackInGroupoids.Hom P T) (t₁ : StackInGroupoids.Hom P₁ T₁)
    (v : StackInGroupoids.Hom P₁ P)
    (ef : Cell(P₁, Y; v.vcomp f, f₁)) (et : Cell(P₁, T; v.vcomp t, t₁.vcomp u))
    (TY : DifferentialStackModules Y) (J : DifferentialStackModules T) :
    let φ := inducedEtaleRingedToposMorphism v hP hP₁
    letI := moduleDirectImageLaxMonoidal (Ret[P]) (Ret[P₁]) φ
    letI := modulePullbackMonoidal (Ret[P]) (Ret[P₁]) φ
    let α := (etaleModuleCompIso f v hY hP hP₁).inv.app TY ≫
      (etaleModuleTwoIso ef hY hP₁).hom.app TY
    let β := (etaleModuleCompIso t v hT hP hP₁).inv.app J ≫
      (etaleModuleTwoIso et hT hP₁).hom.app J ≫ (etaleModuleCompIso u t₁ hT hT₁ hP₁).hom.app J
    dmPullbackTensorBaseChangeMap hY hT hT₁ hP hP₁ u f f₁ t t₁ v ef et TY J =
      δ (modulePullback (Ret[P]) (Ret[P₁]) φ) (dmModulePullbackObj hY hP f TY)
        (dmModulePullbackObj hT hP t J) ≫ (α ⊗ₘ β) := by
  dsimp only
  rw [etaleModuleCompIso_eq, etaleModuleTwoIso_eq, etaleModuleCompIso_eq,
    etaleModuleTwoIso_eq, etaleModuleCompIso_eq]
  rfl

end HodgeAtoms.Stack
