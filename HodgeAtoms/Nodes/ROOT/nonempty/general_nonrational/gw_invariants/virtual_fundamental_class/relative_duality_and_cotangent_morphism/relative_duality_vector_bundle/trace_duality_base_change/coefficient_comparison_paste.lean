module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalCartesianDerivedComparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.etale_trace_duality_base_change_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.dualityTargetTransport_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.triangle_comparison_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.trace_duality_base_change.nodal_cartesian_comparison_paste

/-!
# Pasting of dual-tensor transports and of coefficient direct images
-/

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack Functor.LaxMonoidal
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms

universe u

/-- `dualTensorTransport_paste` for the inverse of a monoidal isomorphism of functors, with the
canonical identifications of the pullbacks of the dualized object. -/
private theorem dualTensorTransport_paste_inv {B B₁ B₂ : Type*} [Category* B] [Category* B₁]
    [Category* B₂] [MonoidalCategory B] [MonoidalCategory B₁] [MonoidalCategory B₂]
    [MonoidalClosed B] [MonoidalClosed B₁] [MonoidalClosed B₂]
    {G₁ : B ⥤ B₁} {G₂ : B₁ ⥤ B₂} {G₃ : B ⥤ B₂} [G₁.Monoidal] [G₂.Monoidal] [G₃.Monoidal]
    (α : G₁ ⋙ G₂ ≅ G₃) [NatTrans.IsMonoidal α.hom] {A H : B} {H₁ : B₁} {H₂ : B₂}
    (l₁ : G₁.obj H ⟶ H₁) (l₂ : G₂.obj H₁ ⟶ H₂) (l₃ : G₃.obj H ⟶ H₂)
    (hl : α.inv.app H ≫ G₂.map l₁ ≫ l₂ = l₃) :
    α.inv.app ((ihom A).obj (𝟙_ B) ⊗ H) ≫
        G₂.map (dualTensorTransport G₁ (Iso.refl (G₁.obj A)) l₁) ≫
        dualTensorTransport G₂ (α.app A) l₂ = dualTensorTransport G₃ (Iso.refl (G₃.obj A)) l₃ :=
  dualTensorTransport_paste α.inv (Iso.refl _) (α.app A) (Iso.refl _) (by simp) l₁ l₂ l₃ hl

/-- If base-change comparisons of direct images paste, then so do their composites with maps of
coefficients that paste. -/
private theorem coefficient_comparison_paste {X S Y T Z W : Type*} [Category* X] [Category* S]
    [Category* Y] [Category* T] [Category* Z] [Category* W]
    {F : X ⥤ S} {FU : Y ⥤ T} {FW : Z ⥤ W} {KU : X ⥤ Y} {KR : Y ⥤ Z} {KW : X ⥤ Z}
    {GU : S ⥤ T} {GR : T ⥤ W} {GW : S ⥤ W} (χK : KU ⋙ KR ≅ KW) (χG : GU ⋙ GR ≅ GW)
    (mU : ∀ A, GU.obj (F.obj A) ⟶ FU.obj (KU.obj A))
    (mW : ∀ A, GW.obj (F.obj A) ⟶ FW.obj (KW.obj A))
    (mR : ∀ A, GR.obj (FU.obj A) ⟶ FW.obj (KR.obj A))
    (hR : ∀ {A B : Y} (f : A ⟶ B), GR.map (FU.map f) ≫ mR B = mR A ≫ FW.map (KR.map f))
    (hm : ∀ A, χG.inv.app (F.obj A) ≫ GR.map (mU A) ≫ mR (KU.obj A) ≫ FW.map (χK.hom.app A) = mW A)
    {B : X} {B₁ : Y} {B₂ : Z} (cU : KU.obj B ⟶ B₁) (cR : KR.obj B₁ ⟶ B₂) (cW : KW.obj B ⟶ B₂)
    (hc : χK.inv.app B ≫ KR.map cU ≫ cR = cW) :
    χG.inv.app (F.obj B) ≫ GR.map (mU B ≫ FU.map cU) ≫ mR B₁ ≫ FW.map cR = mW B ≫ FW.map cW := by
  have h1 : FW.map (χK.hom.app B) ≫ FW.map cW = FW.map (KR.map cU) ≫ FW.map cR := by
    rw [← hc, ← FW.map_comp, ← FW.map_comp]
    exact congrArg FW.map (Iso.hom_inv_id_app_assoc χK B _)
  rw [← hm B, GR.map_comp]
  simp only [Category.assoc]
  rw [h1, reassoc_of% (hR cU)]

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

local notation "F[" f "," hS "," hX "]" => unboundedTotalDirectImage (E[f,hS,hX])
local notation "Dual[" A "]" => Functor.obj (ihom A) (𝟙_ _)
local notation "Qcoeff[" A "," H "]" => Dual[A] ⊗ H
local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- The derived base-change comparison of a Cartesian square is natural in the derived object. -/
theorem nodalCartesianDerivedComparison_naturality
    {X S Y T : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    {g : StackInGroupoids.Hom T S} {k : StackInGroupoids.Hom Y X}
    {q : StackInGroupoids.Hom Y T} (sq : Square[Y.toSchPseudofunctor; k, q; f, g])
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    {A B : DerivedCategory.{u + 1} (Mod[X])} (a : A ⟶ B) :
    (K[g,hS,hT]).map ((F[f,hS,hX]).map a) ≫ nodalCartesianDerivedComparison sq hX hS hY hT B =
      nodalCartesianDerivedComparison sq hX hS hY hT A ≫
        (F[q,hT,hY]).map ((K[k,hX,hY]).map a) := by
  have h : ∃ m : F[f,hS,hX] ⋙ K[g,hS,hT] ⟶ K[k,hX,hY] ⋙ F[q,hT,hY],
      ∀ C, nodalCartesianDerivedComparison sq hX hS hY hT C = m.app C :=
    ⟨_, fun C => nodalCartesianDerivedComparison_eq_mate sq hX hS hY hT C⟩
  obtain ⟨m, hm⟩ := h
  rw [hm, hm]
  exact m.naturality a

/-- The transports of a dual tensored with a coefficient paste along the derived triangle
comparison, if the maps of coefficients do. -/
@[blueprint "etale_dual_tensor_transport_paste"]
theorem etaleDualTensorTransport_paste
    {X Y Z : StackInGroupoids.{u}}
    (k : StackInGroupoids.Hom Y X) (i : StackInGroupoids.Hom Z Y) (kOuter : StackInGroupoids.Hom Z X)
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    {A H : DerivedCategory (Mod[X])} {HY : DerivedCategory (Mod[Y])} {HZ : DerivedCategory (Mod[Z])}
    (lU : (K[k,hX,hY]).obj H ⟶ HY) (lR : (K[i,hY,hZ]).obj HY ⟶ HZ)
    (lW : (K[kOuter,hX,hZ]).obj H ⟶ HZ)
    (hl : (dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).inv.app H ≫
      (K[i,hY,hZ]).map lU ≫ lR = lW) :
    letI := (derivedSheafMonoidalClosed (Oet[X])).some
    letI := (derivedSheafMonoidalClosed (Oet[Y])).some
    letI := (derivedSheafMonoidalClosed (Oet[Z])).some
    letI : (K[k,hX,hY]).Braided := pullback_symmetric_monoidal _ _ E[k,hX,hY]
    letI : (K[kOuter,hX,hZ]).Braided := pullback_symmetric_monoidal _ _ E[kOuter,hX,hZ]
    letI : (K[i,hY,hZ]).Braided := pullback_symmetric_monoidal _ _ E[i,hY,hZ]
    (dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).inv.app (Qcoeff[A,H]) ≫
        (K[i,hY,hZ]).map (dualTensorTransport (K[k,hX,hY]) (Iso.refl ((K[k,hX,hY]).obj A)) lU) ≫
        dualTensorTransport (K[i,hY,hZ])
          ((dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).app A) lR =
      dualTensorTransport (K[kOuter,hX,hZ]) (Iso.refl ((K[kOuter,hX,hZ]).obj A)) lW := by
  let := (derivedSheafMonoidalClosed (Oet[X])).some
  let := (derivedSheafMonoidalClosed (Oet[Y])).some
  let := (derivedSheafMonoidalClosed (Oet[Z])).some
  let : (K[k,hX,hY]).Braided := pullback_symmetric_monoidal _ _ E[k,hX,hY]
  let : (K[kOuter,hX,hZ]).Braided := pullback_symmetric_monoidal _ _ E[kOuter,hX,hZ]
  let : (K[i,hY,hZ]).Braided := pullback_symmetric_monoidal _ _ E[i,hY,hZ]
  haveI := dmEtaleDerivedTriangleComparison_isMonoidal k i kOuter curveCell hY hX hZ
  exact dualTensorTransport_paste_inv (G₁ := K[k,hX,hY]) (G₂ := K[i,hY,hZ]) (G₃ := K[kOuter,hX,hZ])
    (dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ) lU lR lW hl

/-- Base-change comparisons followed by maps of coefficients paste, if the maps of coefficients
do and the 2-cell of the outer square is the paste of the 2-cells of the inner ones. -/
@[blueprint "nodal_cartesian_coefficient_comparison_paste"]
theorem nodalCartesianCoefficientComparison_paste
    {X S Y T Z W : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    {k : StackInGroupoids.Hom Y X} {g : StackInGroupoids.Hom T S}
    {q : StackInGroupoids.Hom Y T}
    {i : StackInGroupoids.Hom Z Y} {j : StackInGroupoids.Hom W T}
    {r : StackInGroupoids.Hom Z W}
    {kOuter : StackInGroupoids.Hom Z X} {gOuter : StackInGroupoids.Hom W S}
    (sq₁ : Square[Y.toSchPseudofunctor; k, q; f, g])
    (sq₂ : Square[Z.toSchPseudofunctor; i, r; q, j])
    (outer : Square[Z.toSchPseudofunctor; kOuter, r; f, gOuter])
    (curveCell : Cell[Z,X;i.vcomp k,kOuter])
    (baseCell : Cell[W,S;j.vcomp g,gOuter])
    (hcoh : Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) curveCell f ≪≫
        cartesianSquareCell outer =
      (Pseudofunctor.StrongTrans.associator i k f ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i (cartesianSquareCell sq₁) ≪≫
        (Pseudofunctor.StrongTrans.associator i q g).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (cartesianSquareCell sq₂) g ≪≫
        Pseudofunctor.StrongTrans.associator r j g) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) r baseCell)
    (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
    (hY : IsDeligneMumford Y) (hT : IsDeligneMumford T)
    (hZ : IsDeligneMumford Z) (hW : IsDeligneMumford W)
    {B : DerivedCategory (Mod[X])} {B₁ : DerivedCategory (Mod[Y])} {B₂ : DerivedCategory (Mod[Z])}
    (cU : (K[k,hX,hY]).obj B ⟶ B₁) (cR : (K[i,hY,hZ]).obj B₁ ⟶ B₂)
    (cW : (K[kOuter,hX,hZ]).obj B ⟶ B₂)
    (hc : (dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ).inv.app B ≫
      (K[i,hY,hZ]).map cU ≫ cR = cW) :
    (dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW).inv.app
        ((F[f,hS,hX]).obj B) ≫
      (K[j,hT,hW]).map (nodalCartesianDerivedComparison sq₁ hX hS hY hT B ≫
        (F[q,hT,hY]).map cU) ≫
      nodalCartesianDerivedComparison sq₂ hY hT hZ hW B₁ ≫ (F[r,hW,hZ]).map cR =
      nodalCartesianDerivedComparison outer hX hS hZ hW B ≫ (F[r,hW,hZ]).map cW :=
  coefficient_comparison_paste (F := F[f,hS,hX]) (FU := F[q,hT,hY]) (FW := F[r,hW,hZ])
    (KU := K[k,hX,hY]) (KR := K[i,hY,hZ]) (KW := K[kOuter,hX,hZ])
    (GU := K[g,hS,hT]) (GR := K[j,hT,hW]) (GW := K[gOuter,hS,hW])
    (dmEtaleDerivedTriangleComparison k i kOuter curveCell hY hX hZ)
    (dmEtaleDerivedTriangleComparison g j gOuter baseCell hT hS hW)
    (nodalCartesianDerivedComparison sq₁ hX hS hY hT)
    (nodalCartesianDerivedComparison outer hX hS hZ hW)
    (nodalCartesianDerivedComparison sq₂ hY hT hZ hW)
    (fun a => nodalCartesianDerivedComparison_naturality sq₂ hY hT hZ hW a)
    (fun A => nodalCartesianDerivedComparison_paste sq₁ sq₂ outer curveCell baseCell hcoh
      hX hS hY hT hZ hW A) cU cR cW hc

end HodgeAtoms
