module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.stable_map_relative_pot_on_slice
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.cartesianSquareCell
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_presented_base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_presented_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_fixed_arrows
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_fixed_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_tangent_coefficient

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_compatible_pullbacks
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h3_normalized_differential
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h3_triangle

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed Bicategory
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
attribute [local instance] smallEtaleHasDerivedCategory
attribute [-instance] smallSheafModuleDerivedCategory_dm_derived_base_change_comparison
attribute [local irreducible] instCategoryDerivedCategory

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation:max "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


/-- A comparison between the differentials before normalization transports
across the two invertible cotangent comparisons. -/
theorem forgettingNormalizedTriangle {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) {A B K W : C} {A' B' K' W' : D}
    (d : A ⟶ K) (d' : A' ⟶ K') (δ : B ⟶ W) (δ' : B' ⟶ W')
    (c : K ⟶ W) (c' : K' ⟶ W') [IsIso c] [IsIso c']
    (v : F.obj W ⟶ W') (m : F.obj K ⟶ K')
    (a : B ≅ A) (b : B' ≅ A') (i : B' ≅ F.obj B)
    (ha : a.hom ≫ d = δ ≫ inv c) (hb : b.hom ≫ d' = δ' ≫ inv c')
    (hi : i.hom ≫ F.map δ ≫ v = δ') (hc : F.map c ≫ v = m ≫ c') :
    ∃ j : A' ≅ F.obj A, j.hom ≫ F.map d ≫ m = d' := by
  refine ⟨b.symm ≪≫ i ≪≫ F.mapIso a, ?_⟩
  apply (cancel_epi b.hom).mp
  apply (cancel_mono c').mp
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Iso.hom_inv_id_assoc, ← F.map_comp_assoc, ha, ← hc]
  rw [F.map_comp_assoc, IsIso.inv_hom_id, F.map_id, Category.id_comp, hi, ← Category.assoc, hb]
  simp

/-- A commuting diagram of the two universal curves and the common prestable
base transports the actual obstruction theory under a contraction with
invertible unit on bundles. -/
theorem forgettingCompatibleDiagram
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {T D : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hD : IsAlgebraicStack D)
    (base : StackInGroupoids.Hom T (schemeStack (Spec (CommRingCat.of ℂ))))
    (d : St T ⟶ St D) (E : RelativePerfectObstructionTheory d hT hD)
    (baseDim0 : ℤ) (M0 : StackOver S)
    {B0 C0 U0 : StackInGroupoids.{0}}
    (p0 : St M0.X ⟶ St B0) (q0 : St C0 ⟶ St B0)
    (π0 : St U0 ⟶ St M0.X) (ρ0 : St U0 ⟶ St C0)
    (eComm0 : π0 ≫ p0 ≅ ρ0 ≫ q0)
    {isTargetLift0 : StackInGroupoids.Hom C0 (schemeStack S) →
      StackInGroupoids.Hom U0 (schemeStack Y) → Prop}
    (D0 : StableMapRelativePOTData (U := U0) y baseDim0 M0 p0 q0 π0 ρ0 eComm0 isTargetLift0)
    {V0 : StackInGroupoids.{0}} (g0 : St T ⟶ St M0.X)
    (k0 : St V0 ⟶ St U0) (t0 : St V0 ⟶ St T)
    (sq0 : TwoCartesianSquareAt (Y := V0.toSchPseudofunctor) π0 g0 k0 t0)
    (hV0 : IsDeligneMumford V0)
    (r0 : St D ⟶ St B0) (e0 : g0 ≫ p0 ≅ d ≫ r0)
    (baseDim1 : ℤ) (M1 : StackOver S)
    {B1 C1 U1 : StackInGroupoids.{0}}
    (p1 : St M1.X ⟶ St B1) (q1 : St C1 ⟶ St B1)
    (π1 : St U1 ⟶ St M1.X) (ρ1 : St U1 ⟶ St C1)
    (eComm1 : π1 ≫ p1 ≅ ρ1 ≫ q1)
    {isTargetLift1 : StackInGroupoids.Hom C1 (schemeStack S) →
      StackInGroupoids.Hom U1 (schemeStack Y) → Prop}
    (D1 : StableMapRelativePOTData (U := U1) y baseDim1 M1 p1 q1 π1 ρ1 eComm1 isTargetLift1)
    {V1 : StackInGroupoids.{0}} (g1 : St T ⟶ St M1.X)
    (k1 : St V1 ⟶ St U1) (t1 : St V1 ⟶ St T)
    (sq1 : TwoCartesianSquareAt (Y := V1.toSchPseudofunctor) π1 g1 k1 t1)
    (hV1 : IsDeligneMumford V1)
    (r1 : St D ⟶ St B1) (e1 : g1 ≫ p1 ≅ d ≫ r1)
    (ρ : St V1 ⟶ St V0) (e : ρ ≫ t0 ≅ t1)
    (hOld : D0.pot.IsBaseChangeCompatible E g0 r0 e0)
    (hu : ∀ W : Modules V0, SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[V0])) W →
      ∀ n : ℤ, IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hV0 hV1)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor (Modules V0) n).obj W)))
    {Z0 : StackInGroupoids.{0}} (hZ0 : IsAlgebraicStack Z0)
    (l0 : St V0 ⟶ St Z0) (z0 : St Z0 ⟶ St D)
    (a0 : St Z0 ⟶ St C0)
    (w0 : k0 ≫ ρ0 ≅ l0 ≫ a0)
    (s0 : t0 ≫ d ≅ l0 ≫ z0)
    (β0 : a0 ≫ q0 ≅ z0 ≫ r0)
    (hl0 : IsRepresentableWith (fun _ _ _ => True) l0)
    (az0 : SmoothAtlas Z0.toSchPseudofunctor)
    (b0 : StackInGroupoids.Hom Z0 (schemeStack S))
    (G0 : StackInGroupoids.Hom V0 (schemeStack Y))
    (eg0 : Cell(V0, schemeStack S; G0 ≫ (schemeStackMap y), l0 ≫ b0))
    (top0 : Cell(V0, schemeStack Y; G0, k0 ≫ D0.F))
    (bot0 : Cell(Z0, schemeStack S; b0, a0 ≫ D0.h))
    (coh0 : whiskerRightIso (cartesianSquareCell sq0) p0 ≪≫
        ((α_ t0 g0 p0) ≪≫ whiskerLeftIso t0 e0 ≪≫ (α_ t0 d r0).symm ≪≫
          whiskerRightIso s0 r0 ≪≫ (α_ l0 z0 r0)) =
      ((α_ k0 π0 p0) ≪≫ whiskerLeftIso k0 eComm0 ≪≫ (α_ k0 ρ0 q0).symm ≪≫
        whiskerRightIso w0 q0 ≪≫ (α_ l0 a0 q0)) ≪≫ whiskerLeftIso l0 β0)
    (hc0 : IsIso (RelativeDmCotangentDescent hT hV0 hD hZ0 d l0 t0 z0 s0 E.presentation
      (RelativeDmCotangentPresentation.ofSmoothAtlas hV0 hZ0 az0)).val)
    {Z1 : StackInGroupoids.{0}} (hZ1 : IsAlgebraicStack Z1)
    (l1 : St V1 ⟶ St Z1) (z1 : St Z1 ⟶ St D)
    (a1 : St Z1 ⟶ St C1)
    (w1 : k1 ≫ ρ1 ≅ l1 ≫ a1)
    (s1 : t1 ≫ d ≅ l1 ≫ z1)
    (β1 : a1 ≫ q1 ≅ z1 ≫ r1)
    (hl1 : IsRepresentableWith (fun _ _ _ => True) l1)
    (az1 : SmoothAtlas Z1.toSchPseudofunctor)
    (b1 : StackInGroupoids.Hom Z1 (schemeStack S))
    (G1 : StackInGroupoids.Hom V1 (schemeStack Y))
    (eg1 : Cell(V1, schemeStack S; G1 ≫ (schemeStackMap y), l1 ≫ b1))
    (top1 : Cell(V1, schemeStack Y; G1, k1 ≫ D1.F))
    (bot1 : Cell(Z1, schemeStack S; b1, a1 ≫ D1.h))
    (coh1 : whiskerRightIso (cartesianSquareCell sq1) p1 ≪≫
        ((α_ t1 g1 p1) ≪≫ whiskerLeftIso t1 e1 ≪≫ (α_ t1 d r1).symm ≪≫
          whiskerRightIso s1 r1 ≪≫ (α_ l1 z1 r1)) =
      ((α_ k1 π1 p1) ≪≫ whiskerLeftIso k1 eComm1 ≪≫ (α_ k1 ρ1 q1).symm ≪≫
        whiskerRightIso w1 q1 ≪≫ (α_ l1 a1 q1)) ≪≫ whiskerLeftIso l1 β1)
    (hc1 : IsIso (RelativeDmCotangentDescent hT hV1 hD hZ1 d l1 t1 z1 s1 E.presentation
      (RelativeDmCotangentPresentation.ofSmoothAtlas hV1 hZ1 az1)).val)
    (R : St Z1 ⟶ St Z0) (cellR : R ≫ z0 ≅ z1)
    (commR : ρ ≫ l0 ≅ l1 ≫ R)
    (top : Cell(V1, schemeStack Y; G1, ρ ≫ G0))
    (bot : Cell(Z1, schemeStack S; b1, R ≫ b0))
    (coh : whiskerRightIso e.symm d ≪≫
      (((α_ ρ t0 d) ≪≫ whiskerLeftIso ρ s0 ≪≫ (α_ ρ l0 z0).symm ≪≫
        whiskerRightIso commR z0 ≪≫ (α_ l1 R z0)) ≪≫ whiskerLeftIso l1 cellR) = s1) :
    D1.pot.IsBaseChangeCompatible E g1 r1 e1 := by
  refine forgettingCompatiblePullbacks y hT hD base d E
    baseDim0 M0 p0 q0 π0 ρ0 eComm0 D0 g0 k0 t0 sq0 hV0 r0 e0
    baseDim1 M1 p1 q1 π1 ρ1 eComm1 D1 g1 k1 t1 sq1 hV1 r1 e1 ρ e hOld hu ?_
  intro hu0 hu1
  have hn0 := forgettingNormalizedDifferential y (SDM Y) (SDM S) D0.aS D0.aS
    D0.hM D0.hU hT hV0 D0.hB D0.hC hD hZ0
    (e := eComm0) (b := e0) (w := w0) (s := s0) (cartesianSquareCell sq0) β0
    (RelativeDmCotangentPresentation.ofSmoothAtlas D0.hM D0.hB D0.a) E.presentation
    D0.hρ hl0 D0.a' az0 D0.h b0 D0.F G0 D0.eF eg0 top0 bot0 coh0
  obtain ⟨i0,hi0⟩ := hn0
  have hn1 := forgettingNormalizedDifferential y (SDM Y) (SDM S) D1.aS D1.aS
    D1.hM D1.hU hT hV1 D1.hB D1.hC hD hZ1
    (e := eComm1) (b := e1) (w := w1) (s := s1) (cartesianSquareCell sq1) β1
    (RelativeDmCotangentPresentation.ofSmoothAtlas D1.hM D1.hB D1.a) E.presentation
    D1.hρ hl1 D1.a' az1 D1.h b1 D1.F G1 D1.eF eg1 top1 bot1 coh1
  obtain ⟨i1,hi1⟩ := hn1
  obtain ⟨i,hi⟩ := smoothTargetRelativeDifferential_change_curve y (SDM Y) (SDM S)
    D1.aS D0.aS hV1 hV0 hZ1 hZ0 l1 hl1 l0 hl0 az1 az0 b1 G1 b0 G0 eg1 eg0 ρ R commR top bot
  have ht := forgettingCurveCotangent_paste hT hD hZ1 hZ0 hV1 hV0
    (commQ := s0) (commP := s1) (commM := e) (cellR := cellR) (commR := commR)
    E.presentation (RelativeDmCotangentPresentation.ofSmoothAtlas hV0 hZ0 az0)
    (RelativeDmCotangentPresentation.ofSmoothAtlas hV1 hZ1 az1) coh
  exact forgettingNormalizedTriangle (dmStackDerivedPullback ρ hV0 hV1)
    _ _ _ _ _ _ _ _ i0 i1 i hi0 hi1 hi ht

end HodgeAtoms.Stack
