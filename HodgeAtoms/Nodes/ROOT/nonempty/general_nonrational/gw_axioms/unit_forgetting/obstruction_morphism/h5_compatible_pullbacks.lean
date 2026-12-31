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

local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- On a contraction between two Cartesian families, the relation on normalized
evaluation differentials and the unit on vector bundles suffice to transfer
compatibility with the intermediate obstruction theory. -/
theorem forgettingCompatiblePullbacks
    {Y S : Scheme.{0}} (y : Y ⟶ S) [Smooth y]
    {T D : StackInGroupoids.{0}} (hT : IsDeligneMumford T) (hD : IsAlgebraicStack D)
    (base : StackInGroupoids.Hom T (schemeStack (Spec (CommRingCat.of ℂ))))
    (d : StackInGroupoids.Hom T D) (E : RelativePerfectObstructionTheory d hT hD)
    (baseDim0 : ℤ) (M0 : StackOver S)
    {B0 C0 U0 : StackInGroupoids.{0}}
    (p0 : StackInGroupoids.Hom M0.X B0) (q0 : StackInGroupoids.Hom C0 B0)
    (π0 : StackInGroupoids.Hom U0 M0.X) (ρ0 : StackInGroupoids.Hom U0 C0)
    (eComm0 : Cell(U0, B0; π0.vcomp p0, ρ0.vcomp q0))
    {isTargetLift0 : StackInGroupoids.Hom C0 (schemeStack S) →
      StackInGroupoids.Hom U0 (schemeStack Y) → Prop}
    (D0 : StableMapRelativePOTData (U := U0) y baseDim0 M0 p0 q0 π0 ρ0 eComm0 isTargetLift0)
    {V0 : StackInGroupoids.{0}} (g0 : StackInGroupoids.Hom T M0.X)
    (k0 : StackInGroupoids.Hom V0 U0) (t0 : StackInGroupoids.Hom V0 T)
    (sq0 : TwoCartesianSquareAt (Y := V0.toSchPseudofunctor) π0 g0 k0 t0)
    (hV0 : IsDeligneMumford V0)
    (r0 : StackInGroupoids.Hom D B0) (e0 : Cell(T, B0; g0.vcomp p0, d.vcomp r0))
    (baseDim1 : ℤ) (M1 : StackOver S)
    {B1 C1 U1 : StackInGroupoids.{0}}
    (p1 : StackInGroupoids.Hom M1.X B1) (q1 : StackInGroupoids.Hom C1 B1)
    (π1 : StackInGroupoids.Hom U1 M1.X) (ρ1 : StackInGroupoids.Hom U1 C1)
    (eComm1 : Cell(U1, B1; π1.vcomp p1, ρ1.vcomp q1))
    {isTargetLift1 : StackInGroupoids.Hom C1 (schemeStack S) →
      StackInGroupoids.Hom U1 (schemeStack Y) → Prop}
    (D1 : StableMapRelativePOTData (U := U1) y baseDim1 M1 p1 q1 π1 ρ1 eComm1 isTargetLift1)
    {V1 : StackInGroupoids.{0}} (g1 : StackInGroupoids.Hom T M1.X)
    (k1 : StackInGroupoids.Hom V1 U1) (t1 : StackInGroupoids.Hom V1 T)
    (sq1 : TwoCartesianSquareAt (Y := V1.toSchPseudofunctor) π1 g1 k1 t1)
    (hV1 : IsDeligneMumford V1)
    (r1 : StackInGroupoids.Hom D B1) (e1 : Cell(T, B1; g1.vcomp p1, d.vcomp r1))
    (ρ : StackInGroupoids.Hom V1 V0) (e : Cell(V1, T; ρ.vcomp t0, t1))
    (hOld : D0.pot.IsBaseChangeCompatible E g0 r0 e0)
    (hu : ∀ W : Modules V0, SheafOfModules.isFiniteLocallyFree (ringCatSheaf (Ret[V0])) W →
      ∀ n : ℤ, IsIso ((derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism ρ hV0 hV1)).derivedAdj.unit.app
          ((DerivedCategory.singleFunctor (Modules V0) n).obj W))) :
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap y) (SDM S) (SDM Y)).structureMap).1
    let A0 := (DerivedCategory.singleFunctor (Modules U0) 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U0])
        (inducedEtaleRingedToposMorphism D0.F (SDM Y) D0.hU)).obj Ω)
    let I0 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p0) D0.hM D0.hB D0.a
    let Iρ0 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ0) D0.hU D0.hC D0.a'
    let c0 := (RelativeDmCotangentDescent D0.hM D0.hU D0.hB D0.hC p0 ρ0 π0 q0 eComm0 I0 Iρ0).val
    let K0 := I0.cotangentObject D0.hM D0.hB
    let J0 := dmStackDerivedPullback k0 D0.hU hV0
    let L0 := dmStackDerivedPullback t0 hT hV0
    let θ0 := (dmDerivedPullbackCompIso g0 t0 D0.hM hT hV0).symm ≪≫
      (dmEtaleDerivedTwoMorphism D0.hM hV0 (cartesianSquareCell sq0)).symm ≪≫
        dmDerivedPullbackCompIso π0 k0 D0.hM D0.hU hV0
    let u0 := θ0.hom.app K0 ≫ J0.map c0
    let j0 := (RelativeDmCotangentDescent D0.hM hT D0.hB hD p0 d g0 r0 e0 I0 E.presentation).val
    let δ0 := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
      D0.aS D0.hU D0.hC ρ0 D0.hρ D0.a' D0.h D0.F D0.eF).val
    let A1 := (DerivedCategory.singleFunctor (Modules U1) 0).obj
      ((Sheaf.modulePullback (Ret[schemeStack Y]) (Ret[U1])
        (inducedEtaleRingedToposMorphism D1.F (SDM Y) D1.hU)).obj Ω)
    let I1 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := p1) D1.hM D1.hB D1.a
    let Iρ1 := RelativeDmCotangentPresentation.ofSmoothAtlas (f := ρ1) D1.hU D1.hC D1.a'
    let c1 := (RelativeDmCotangentDescent D1.hM D1.hU D1.hB D1.hC p1 ρ1 π1 q1 eComm1 I1 Iρ1).val
    let K1 := I1.cotangentObject D1.hM D1.hB
    let J1 := dmStackDerivedPullback k1 D1.hU hV1
    let L1 := dmStackDerivedPullback t1 hT hV1
    let θ1 := (dmDerivedPullbackCompIso g1 t1 D1.hM hT hV1).symm ≪≫
      (dmEtaleDerivedTwoMorphism D1.hM hV1 (cartesianSquareCell sq1)).symm ≪≫
        dmDerivedPullbackCompIso π1 k1 D1.hM D1.hU hV1
    let u1 := θ1.hom.app K1 ≫ J1.map c1
    let j1 := (RelativeDmCotangentDescent D1.hM hT D1.hB hD p1 d g1 r1 e1 I1 E.presentation).val
    let δ1 := (smoothTargetRelativeDifferential y (SDM Y) (SDM S)
      D1.aS D1.hU D1.hC ρ1 D1.hρ D1.a' D1.h D1.F D1.eF).val
    let F := dmStackDerivedPullback ρ hV0 hV1
    let m := (dmDerivedPullbackCompIso t0 ρ hT hV0 hV1).symm ≪≫ dmEtaleDerivedTwoMorphism hT hV1 e
    (∀ [IsIso u0] [IsIso u1], ∃ i : J1.obj A1 ≅ F.obj (J0.obj A0),
      i.hom ≫ F.map ((J0.map δ0 ≫ inv u0) ≫ L0.map j0) ≫
        m.hom.app (E.presentation.cotangentObject hT hD) =
          ((J1.map δ1 ≫ inv u1) ≫ L1.map j1)) →
    D1.pot.IsBaseChangeCompatible E g1 r1 e1 := by
  intro Ω A0 I0 Iρ0 c0 K0 J0 L0 θ0 u0 j0 δ0 A1 I1 Iρ1 c1 K1 J1 L1 θ1 u1 j1 δ1 F m hd
  have z0 := forgettingPresentedBaseChange y baseDim0 M0 p0 q0 π0 ρ0 eComm0 D0
    g0 k0 t0 sq0 hT hV0 hD E.presentation
  refine z0.elim fun bc0 z0 => z0.elim fun proj0 z0 => ?_
  have real0 := z0.1
  refine z0.2.elim fun hc0 z0 => z0.elim fun hu0 z0 => ?_
  refine z0.elim fun eps0 z0 => z0.elim fun hp0 hε0 => ?_
  have he0 := hε0 j0
  have z1 := forgettingPresentedBaseChange y baseDim1 M1 p1 q1 π1 ρ1 eComm1 D1
    g1 k1 t1 sq1 hT hV1 hD E.presentation
  refine z1.elim fun bc1 z1 => z1.elim fun proj1 z1 => ?_
  have real1 := z1.1
  refine z1.2.elim fun hc1 z1 => z1.elim fun hu1 z1 => ?_
  refine z1.elim fun eps1 z1 => z1.elim fun hp1 hε1 => ?_
  have he1 := hε1 j1
  obtain ⟨i,hi⟩ := @hd hu0 hu1
  obtain ⟨W,hW,⟨hA⟩⟩ := forgettingTangentCoefficient y D0.hU hV0 D0.F k0
  obtain ⟨hp,hf,hl⟩ := forgettingNodalProperties t1 hV1 hT hc1
  have ht0 := D0.valid.2.2.2.1
  have ht1 := D1.valid.2.2.2.1
  have hq := forgettingFixedTraceDuality t0 base hV0 hT hc0 ht0 D0.system W hW _ (Iso.refl _)
  have hs := forgettingPullbackTraceDuality t1 base hV1 hT hc1 ht1 D1.system ρ hV0 W hW
  have h := forgettingFixedArrows t1 t0 ρ e hV1 hV0 hT base hp hf hl hc1 ht1 D1.system
    (D0.system.descent t0 hV0 hT hc0).data W hW (J0.obj A0) (J1.obj A1)
    (E.presentation.cotangentObject hT hD)
  refine (@h ((J0.map δ0 ≫ inv u0) ≫ L0.map j0) ((J1.map δ1 ≫ inv u1) ≫ L1.map j1)
    hp0 hp1 i hi hu hq hs hA).elim fun j hj => ?_
  exact forgettingPresentedArrows D0.pot D1.pot E g0 r0 e0 g1 r1 e1 hOld I0 I1
    _ _ _ _ real0 real1 _ _ eps0 eps1 _ _ he0 he1 j hj

end HodgeAtoms.Stack
