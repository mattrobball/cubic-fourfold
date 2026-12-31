module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square_public.dualityTargetTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleStructureSheafPullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.derived_pullback_unit_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualityTargetTransport_paste

/-!
# Pasting of the pullback of the structure sheaf and of transported internal duals
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Functor.LaxMonoidal
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

/-- Maps `F.obj UA ⟶ UB` that correspond to the unit comparisons of monoidal functors paste along a
monoidal comparison of a composite with a third functor. -/
private theorem unit_comparison_paste {A B C : Type*} [Category* A] [Category* B] [Category* C]
    [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory C] {F : A ⥤ B} {G : B ⥤ C}
    {H : A ⥤ C} [F.Monoidal] [G.Monoidal] [H.Monoidal] (α : F ⋙ G ⟶ H) [NatTrans.IsMonoidal α]
    {UA : A} {UB : B} {UC : C} (θA : 𝟙_ A ≅ UA) (θB : 𝟙_ B ≅ UB) (θC : 𝟙_ C ≅ UC)
    (pF : F.obj UA ⟶ UB) (pG : G.obj UB ⟶ UC) (pH : H.obj UA ⟶ UC)
    (hF : ε F ≫ F.map θA.hom ≫ pF = θB.hom) (hG : ε G ≫ G.map θB.hom ≫ pG = θC.hom)
    (hH : ε H ≫ H.map θA.hom ≫ pH = θC.hom) :
    α.app UA ≫ pH = G.map pF ≫ pG := by
  rw [← cancel_epi (G.map (F.map θA.hom)), ← cancel_epi (G.map (ε F)), ← cancel_epi (ε G)]
  trans θC.hom
  · have h1 : ε G ≫ G.map (ε F) ≫ α.app (𝟙_ A) = ε H := by
      simpa using NatTrans.IsMonoidal.unit (τ := α)
    have h2 : G.map (F.map θA.hom) ≫ α.app UA = α.app (𝟙_ A) ≫ H.map θA.hom :=
      α.naturality θA.hom
    rw [reassoc_of% h2, reassoc_of% h1, hH]
  · rw [← G.map_comp_assoc (F.map θA.hom) pF, ← G.map_comp_assoc, hF, hG]

/-- `dualityTargetTransport_paste` for the inverse of a monoidal isomorphism of functors. -/
private theorem dualityTargetTransport_paste_inv {B B₁ B₂ : Type*} [Category* B] [Category* B₁]
    [Category* B₂] [MonoidalCategory B] [MonoidalCategory B₁] [MonoidalCategory B₂]
    [MonoidalClosed B] [MonoidalClosed B₁] [MonoidalClosed B₂]
    {G₁ : B ⥤ B₁} {G₂ : B₁ ⥤ B₂} {G₃ : B ⥤ B₂} [G₁.Monoidal] [G₂.Monoidal] [G₃.Monoidal]
    (α : G₁ ⋙ G₂ ≅ G₃) [NatTrans.IsMonoidal α.hom] {P O : B} {P₁ O₁ : B₁} {P₂ O₂ : B₂}
    (p₁ : G₁.obj P ≅ P₁) (p₂ : G₂.obj P₁ ≅ P₂) (p₃ : G₃.obj P ≅ P₂)
    (hp : α.inv.app P ≫ G₂.map p₁.hom ≫ p₂.hom = p₃.hom)
    (u₁ : G₁.obj O ⟶ O₁) (u₂ : G₂.obj O₁ ⟶ O₂) (u₃ : G₃.obj O ⟶ O₂)
    (hu : α.hom.app O ≫ u₃ = G₂.map u₁ ≫ u₂) :
    α.inv.app ((ihom P).obj O) ≫ G₂.map (dualityTargetTransport G₁ p₁ u₁) ≫
        dualityTargetTransport G₂ p₂ u₂ = dualityTargetTransport G₃ p₃ u₃ :=
  dualityTargetTransport_paste α.inv p₁ p₂ p₃ hp u₁ u₂ u₃ (by
    rw [← hu]
    exact Iso.inv_hom_id_app_assoc _ _ _)

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Oet[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "K[" f "," hS "," hX "]" => ringedToposTotalLeftPullback _ _ (E[f,hS,hX])
local notation "Unit[" X "]" => Functor.obj (DerivedCategory.singleFunctor (Mod[X]) 0)
  (SheafOfModules.unit (ringCatSheaf (Oet[X])))
local notation "Cell[" Y "," X ";" f "," g "]" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The pullback map of the structure sheaf in degree zero is the unit comparison of the derived
pullback, read through the identification of the derived tensor unit with the structure sheaf. -/
private theorem etaleStructureSheafPullback_unit
    {S T : StackInGroupoids.{u}} (a : StackInGroupoids.Hom T S)
    (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    letI : (K[a,hS,hT]).Monoidal :=
      (pullback_symmetric_monoidal (Oet[S]) (Oet[T]) E[a,hS,hT]).toMonoidal
    ε (K[a,hS,hT]) ≫ (K[a,hS,hT]).map (((DerivedCategory.quotientCompQhIso (Mod[S])).app
        (HomologicalComplex.tensorUnit (Mod[S]) (ComplexShape.up ℤ))).hom) ≫
      etaleStructureSheafPullback a hS hT =
        ((DerivedCategory.quotientCompQhIso (Mod[T])).app
          (HomologicalComplex.tensorUnit (Mod[T]) (ComplexShape.up ℤ))).hom := by
  rw [etaleStructureSheafPullback_def]
  exact totalPullback_unit_singleComparison E[a,hS,hT]

/-- The pullback maps of the structure sheaf paste along the derived triangle comparison. -/
@[blueprint "etale_structure_sheaf_pullback_paste"]
theorem etaleStructureSheafPullback_paste
    {X S T : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) (g : StackInGroupoids.Hom T X) (k : StackInGroupoids.Hom T S)
    (a : Cell[T,S;g.vcomp f,k])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S) (hT : IsDeligneMumford T) :
    (dmEtaleDerivedTriangleComparison f g k a hX hS hT).hom.app Unit[S] ≫
        etaleStructureSheafPullback k hS hT =
      (K[g,hX,hT]).map (etaleStructureSheafPullback f hS hX) ≫
        etaleStructureSheafPullback g hX hT := by
  letI : (K[f,hS,hX]).Braided := pullback_symmetric_monoidal (Oet[S]) (Oet[X]) E[f,hS,hX]
  letI : (K[g,hX,hT]).Braided := pullback_symmetric_monoidal (Oet[X]) (Oet[T]) E[g,hX,hT]
  letI : (K[k,hS,hT]).Braided := pullback_symmetric_monoidal (Oet[S]) (Oet[T]) E[k,hS,hT]
  haveI := dmEtaleDerivedTriangleComparison_isMonoidal f g k a hX hS hT
  exact unit_comparison_paste (F := K[f,hS,hX]) (G := K[g,hX,hT]) (H := K[k,hS,hT])
    (dmEtaleDerivedTriangleComparison f g k a hX hS hT).hom _ _ _ _ _ _
    (etaleStructureSheafPullback_unit f hS hX) (etaleStructureSheafPullback_unit g hX hT)
    (etaleStructureSheafPullback_unit k hS hT)

/-- Transported internal duals with values in the structure sheaf paste along the derived triangle
comparison, provided the identifications of the dualized objects do. -/
@[blueprint "etale_internal_dual_transport_paste"]
theorem etaleInternalDualTransport_paste
    {S T W : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom T S) (j : StackInGroupoids.Hom W T) (k : StackInGroupoids.Hom W S)
    (a : Cell[W,S;j.vcomp g,k])
    (hT : IsDeligneMumford T) (hS : IsDeligneMumford S) (hW : IsDeligneMumford W)
    {P : DerivedCategory (Mod[S])} {P₁ : DerivedCategory (Mod[T])} {P₂ : DerivedCategory (Mod[W])}
    (p₁ : (K[g,hS,hT]).obj P ≅ P₁) (p₂ : (K[j,hT,hW]).obj P₁ ≅ P₂) (p₃ : (K[k,hS,hW]).obj P ≅ P₂)
    (hp : (dmEtaleDerivedTriangleComparison g j k a hT hS hW).inv.app P ≫
      (K[j,hT,hW]).map p₁.hom ≫ p₂.hom = p₃.hom) :
    letI := (derivedSheafMonoidalClosed (Oet[S])).some
    letI := (derivedSheafMonoidalClosed (Oet[T])).some
    letI := (derivedSheafMonoidalClosed (Oet[W])).some
    letI : (K[g,hS,hT]).Braided := pullback_symmetric_monoidal _ _ E[g,hS,hT]
    letI : (K[j,hT,hW]).Braided := pullback_symmetric_monoidal _ _ E[j,hT,hW]
    letI : (K[k,hS,hW]).Braided := pullback_symmetric_monoidal _ _ E[k,hS,hW]
    (dmEtaleDerivedTriangleComparison g j k a hT hS hW).inv.app ((ihom P).obj Unit[S]) ≫
        (K[j,hT,hW]).map (dualityTargetTransport (K[g,hS,hT]) p₁
          (etaleStructureSheafPullback g hS hT)) ≫
        dualityTargetTransport (K[j,hT,hW]) p₂ (etaleStructureSheafPullback j hT hW) =
      dualityTargetTransport (K[k,hS,hW]) p₃ (etaleStructureSheafPullback k hS hW) := by
  letI := (derivedSheafMonoidalClosed (Oet[S])).some
  letI := (derivedSheafMonoidalClosed (Oet[T])).some
  letI := (derivedSheafMonoidalClosed (Oet[W])).some
  letI : (K[g,hS,hT]).Braided := pullback_symmetric_monoidal _ _ E[g,hS,hT]
  letI : (K[j,hT,hW]).Braided := pullback_symmetric_monoidal _ _ E[j,hT,hW]
  letI : (K[k,hS,hW]).Braided := pullback_symmetric_monoidal _ _ E[k,hS,hW]
  haveI := dmEtaleDerivedTriangleComparison_isMonoidal g j k a hT hS hW
  exact dualityTargetTransport_paste_inv (G₁ := K[g,hS,hT]) (G₂ := K[j,hT,hW])
    (G₃ := K[k,hS,hW]) (dmEtaleDerivedTriangleComparison g j k a hT hS hW) p₁ p₂ p₃ hp _ _ _
    (etaleStructureSheafPullback_paste g j k a hT hS hW)

end HodgeAtoms
