module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism_comp_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.monoidal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift.pullback.api
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.scheme_line_projection_formula_zariski_pullback_iso
public import StacksFrontier.Topology.Sheaves.Cohomology.DerivedPullback.Unconditional
public import StacksFrontier.AlgebraicGeometry.Duality.DerivedTilde.QuasiCoherentDerivedPullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.lifted_zariski_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.triangle_counit.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.native_triangle_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.homotopy_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child5_is_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child4_functor.api

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.SchemeEtaleZariski

universe u

open CategoryTheory.Sheaf TopologicalSpace Opposite
set_option quotPrecheck false in
local notation "Z[" f "]" => zariskiLiftedRingedToposMorphism f
set_option quotPrecheck false in
local notation "E[" X "]" => (schemeULiftModuleEquiv X).functor
set_option quotPrecheck false in
local notation "L[" f "]" => Stacks.RingedSpaceModuleAdjunction.modulePullback (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "K[" F "]" => (F).mapHomotopyCategory (ComplexShape.up ℤ)
set_option quotPrecheck false in
local notation "Q[" f "]" => (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map (f)
set_option quotPrecheck false in
local notation "MC[" s "]" => NatTrans.mapHomologicalComplex (s) (ComplexShape.up ℤ)

attribute [local instance] Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
set_option quotPrecheck false in
local notation "D[" f "]" => Stacks.Duality.derivedPullback (f)
set_option quotPrecheck false in
local notation "Gm[" f "]" => Stacks.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison (f).toLRSHom.toShHom
set_option quotPrecheck false in
local notation "QD[" g "]" => DerivedCategory.Qh.map (g)
set_option quotPrecheck false in
local notation "cD[" a "," b "]" => Stacks.Duality.derivedPullbackCompIso (a) (b)

attribute [local instance] _root_.Child1
set_option quotPrecheck false in
local notation "ZL[" f "]" => ringedToposTotalLeftPullback _ _ Z[f]
set_option quotPrecheck false in
local notation "FC[" f "]" => totalLeftPullbackFlatKFlatComparison _ _ Z[f]
set_option quotPrecheck false in
local notation "V[" X "]" => E[X].mapDerivedCategory
set_option quotPrecheck false in
local notation "H[" X "]" => E[X].mapDerivedCategoryFactorsh
set_option quotPrecheck false in
local notation "q[" X "]" => (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj (X)
set_option quotPrecheck false in
local notation "s[" f "]" => (zariskiULiftPullbackIso f).hom

theorem zariskiULiftPullbackIso_comp_flat
    {A B C : Scheme.{u}} (a : A ⟶ B) (b : B ⟶ C)
    (X : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} C).1)) ℤ)
    (hx : X.IsKFlat) (hf : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} C).1 (X.X n)) :
    let Y := DerivedCategory.Qh.obj q[X]
    cD[schemeULiftMap a,schemeULiftMap b].hom.app (V[C].obj Y) ≫
      (eqToHom (congrArg (fun m : schemeULift A ⟶ schemeULift C =>
        D[m].obj (V[C].obj Y)) (schemeULiftMap_comp a b).symm) :
          (Stacks.Duality.derivedPullback (schemeULiftMap a ≫ schemeULiftMap b)).obj (V[C].obj Y) ⟶
            (Stacks.Duality.derivedPullback (schemeULiftMap (a ≫ b))).obj (V[C].obj Y)) ≫
      s[a ≫ b].app Y ≫ V[A].map ((liftedZariskiTriangle a b _ rfl).hom.app Y) =
    D[schemeULiftMap a].map (s[b].app Y) ≫ s[a].app (ZL[b].obj Y) := by
  intro Y
  let hAddA : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} a)).choose
  let hAddB : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).choose
  let hAddAB : (modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).Additive :=
    (modulePullback_preserves_kflat_and_quasi_iso
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} A).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} (a ≫ b))).choose
  let mkLeft {Z W : Scheme.{u}} (m : Z ⟶ W) :
      ((schemeULiftModuleEquiv W).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePullback
          (schemeULiftMap m).toLRSHom.toShHom).PreservesZeroMorphisms :=
    @CategoryTheory.Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _
      (schemeULiftModuleEquiv W).functor
      (Stacks.RingedSpaceModuleAdjunction.modulePullback
        (schemeULiftMap m).toLRSHom.toShHom)
      (CategoryTheory.Functor.preservesZeroMorphisms_of_additive _)
      (inferInstanceAs ((AlgebraicGeometry.Scheme.Modules.pullback (schemeULiftMap m)).PreservesZeroMorphisms))
  let mkRight {Z W : Scheme.{u}} (m : Z ⟶ W)
      [(CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} m)).Additive] :
      ((CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} m)) ⋙
        (schemeULiftModuleEquiv Z).functor).PreservesZeroMorphisms :=
    @CategoryTheory.Functor.preservesZeroMorphisms_comp _ _ _ _ _ _ _ _ _
      (CategoryTheory.Sheaf.modulePullback.{u + 1}
        (zariskiLiftedCommRingSheaf.{u, u + 1} W).1
        (zariskiLiftedCommRingSheaf.{u, u + 1} Z).1
        (zariskiLiftedRingedToposMorphism.{u, u + 1} m))
      (schemeULiftModuleEquiv Z).functor
      (CategoryTheory.Functor.preservesZeroMorphisms_of_additive _)
      (CategoryTheory.Functor.preservesZeroMorphisms_of_additive _)
  let Sb := @NatIso.mapHomologicalComplex _ _ _ _ _ _ _ _ _
    (mkLeft b) (mkRight b) (schemeULiftPullbackIso b) (ComplexShape.up ℤ)
  let _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift A).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift A)
  let _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift B).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift B)
  let _ : HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (Stacks.structureSheafRing (schemeULift C).toRingedSpace)) :=
    Stacks.AlgebraicGeometry.Scheme.Modules.hasDerivedCategory (schemeULift C)
  let z := (zariskiLiftedRingedToposMorphism_comp_iso_nonempty a b).some
  let Zt := (modulePullbackTwoIso z).hom ≫ (modulePullbackCompIso Z[b] Z[a]).hom
  let x := (flatKFlatCochainPullback _ _ Z[b]).obj ⟨X, hx, hf⟩
  let Xb : CochainComplex (SheafOfModules.{u + 1}
      (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} B).1)) ℤ :=
    ((modulePullback.{u + 1}
      (zariskiLiftedCommRingSheaf.{u, u + 1} C).1
      (zariskiLiftedCommRingSheaf.{u, u + 1} B).1
      (zariskiLiftedRingedToposMorphism.{u, u + 1} b)).mapHomologicalComplex (ComplexShape.up ℤ)).obj X
  have hx_eq : x.obj = Xb := flatKFlatCochainPullback_obj_obj _ _ Z[b] ⟨X, hx, hf⟩
  have hxb : CochainComplex.IsKFlat Xb := hx_eq ▸ x.property.1
  have hfb : ∀ n, _root_.Flat.{u + 1} (zariskiLiftedCommRingSheaf.{u, u + 1} B).1 (Xb.X n) :=
    hx_eq ▸ x.property.2
  have hflat := liftedZariskiTriangle_flat a b X hx hf
  have hb := zariskiULiftPullbackIso_hom_app b X hx hf
  have ha := zariskiULiftPullbackIso_hom_app a Xb hxb hfb
  have hc := zariskiULiftPullbackIso_hom_app (a ≫ b) X hx hf
  have hcomp := schemeULiftPullbackIso_comp_homotopy a b z X
  let Y' := K[E[C]].obj q[X]
  let c := H[C].hom.app q[X]
  let F := D[schemeULiftMap a]
  let g := Gm[schemeULiftMap a]
  have hn := nativeTriangle_comparison (schemeULiftMap a) (schemeULiftMap b)
    (schemeULiftMap (a ≫ b)) (schemeULiftMap_comp a b) (V[C].obj Y) Y' c
  have hstep2 {F1 F2 : HomotopyCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} B).1)) (ComplexShape.up ℤ) ⥤
        DerivedCategory.{u + 1} (schemeULift B).Modules}
      {U3 U4 U5 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      (η : F1 ≅ F2) (K0 : HomotopyCategory (SheafOfModules.{u + 1}
        (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} B).1)) (ComplexShape.up ℤ))
      {m1 : F.obj (F1.obj K0) ⟶ U5} {m2 : F.obj (F2.obj K0) ⟶ U3} {m3 : U3 ⟶ U4} {m4 : U4 ⟶ U5}
      (h : m1 = F.map (η.hom.app K0) ≫ m2 ≫ m3 ≫ m4) :
      F.map (η.inv.app K0) ≫ m1 = m2 ≫ m3 ≫ m4 := by
    rw [h, ← F.map_comp_assoc, Iso.inv_hom_id_app, F.map_id, Category.id_comp]
  have hsub2 := hstep2 H[B] q[Xb] ha
  have hstep3 {U1 U2 U3 U4 U5 U6 U7 U8 U9 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {i1 : U1 ⟶ U2} {i2 : U2 ⟶ U3} {r1 : U3 ⟶ U4} {p1 : U3 ⟶ U5} {q1 : U5 ⟶ U6}
      {n1 : U6 ⟶ U7} {o1 : U7 ⟶ U4} {u1 : U1 ⟶ U8} {v1 : U8 ⟶ U9} {w1 : U9 ⟶ U6}
      (hr : r1 = p1 ≫ q1 ≫ n1 ≫ o1)
      (hnat : i1 ≫ i2 ≫ p1 ≫ q1 = u1 ≫ v1 ≫ w1) :
      i1 ≫ i2 ≫ r1 = u1 ≫ v1 ≫ w1 ≫ n1 ≫ o1 := by
    calc i1 ≫ i2 ≫ r1 = i1 ≫ i2 ≫ p1 ≫ q1 ≫ n1 ≫ o1 := by rw [hr]
      _ = (i1 ≫ i2 ≫ p1 ≫ q1) ≫ n1 ≫ o1 := by simp only [Category.assoc]
      _ = (u1 ≫ v1 ≫ w1) ≫ n1 ≫ o1 := by rw [hnat]
      _ = u1 ≫ v1 ≫ w1 ≫ n1 ≫ o1 := by simp only [Category.assoc]
  have hsub3 := hstep3 hc hn
  have he := (H[A].inv.naturality (Q[MC[Zt].app X])).symm
  have hg := g.naturality (Q[Sb.hom.app X])
  let P : HomotopyCategory (schemeULift A).Modules (ComplexShape.up ℤ) ⥤
      DerivedCategory.{u + 1} (schemeULift A).Modules := DerivedCategory.Qh
  have hstep4
      {X1 X2 X3 X4 Y1 : HomotopyCategory (schemeULift A).Modules (ComplexShape.up ℤ)}
      {Z1 Z2 Z3 Z4 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {k1 : X1 ⟶ X2} {n1 : X2 ⟶ X3} {l1 : X3 ⟶ X4} {d1 : X1 ⟶ Y1} {w1 : Y1 ⟶ X4}
      {h1 : Z1 ⟶ P.obj X1} {o1 : P.obj X3 ⟶ Z2} {Wl : Z2 ⟶ Z3} {u1 : P.obj X4 ⟶ Z3}
      {Gd : Z1 ⟶ Z4} {v1 : Z4 ⟶ P.obj Y1}
      (hc1 : k1 ≫ n1 ≫ l1 = d1 ≫ w1)
      (he1 : o1 ≫ Wl = P.map l1 ≫ u1)
      (hg1 : Gd ≫ v1 = h1 ≫ P.map d1) :
      h1 ≫ P.map k1 ≫ P.map n1 ≫ o1 ≫ Wl = Gd ≫ v1 ≫ P.map w1 ≫ u1 := by
    calc h1 ≫ P.map k1 ≫ P.map n1 ≫ o1 ≫ Wl
        = h1 ≫ P.map k1 ≫ P.map n1 ≫ P.map l1 ≫ u1 := by rw [he1]
      _ = h1 ≫ P.map (k1 ≫ n1 ≫ l1) ≫ u1 := by simp only [P.map_comp, Category.assoc]
      _ = h1 ≫ P.map (d1 ≫ w1) ≫ u1 := by rw [hc1]
      _ = (h1 ≫ P.map d1) ≫ P.map w1 ≫ u1 := by simp only [P.map_comp, Category.assoc]
      _ = (Gd ≫ v1) ≫ P.map w1 ≫ u1 := by rw [← hg1]
      _ = Gd ≫ v1 ≫ P.map w1 ≫ u1 := by simp only [Category.assoc]
  have hsub4 := hstep4 hcomp he hg
  have hstepC
      {U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 U13 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {i0 : U1 ⟶ U2} {j0 : U2 ⟶ U3} {r0 : U3 ⟶ U4} {fc0 : U4 ⟶ U5} {wl0 : U5 ⟶ U6}
      {fe0 : U1 ⟶ U7} {h0 : U7 ⟶ U8} {k0 : U8 ⟶ U9} {n0 : U9 ⟶ U10} {o0 : U10 ⟶ U5}
      {fd0 : U7 ⟶ U11} {v0 : U11 ⟶ U12} {w0 : U12 ⟶ U13} {u0 : U13 ⟶ U6}
      (h3 : i0 ≫ j0 ≫ r0 ≫ fc0 = fe0 ≫ h0 ≫ k0 ≫ n0 ≫ o0)
      (h4 : h0 ≫ k0 ≫ n0 ≫ o0 ≫ wl0 = fd0 ≫ v0 ≫ w0 ≫ u0) :
      i0 ≫ j0 ≫ r0 ≫ fc0 ≫ wl0 = fe0 ≫ fd0 ≫ v0 ≫ w0 ≫ u0 := by
    calc i0 ≫ j0 ≫ r0 ≫ fc0 ≫ wl0
        = (i0 ≫ j0 ≫ r0 ≫ fc0) ≫ wl0 := by simp only [Category.assoc]
      _ = (fe0 ≫ h0 ≫ k0 ≫ n0 ≫ o0) ≫ wl0 := by rw [h3]
      _ = fe0 ≫ (h0 ≫ k0 ≫ n0 ≫ o0 ≫ wl0) := by simp only [Category.assoc]
      _ = fe0 ≫ fd0 ≫ v0 ≫ w0 ≫ u0 := by rw [h4]
  have hsub34 := hstepC hsub3 hsub4
  have hstepD
      {U1 U2 U3 U4 U5 U6 U7 U8 U9 U10 U11 U12 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {i0 : U1 ⟶ U2} {j0 : U2 ⟶ U3} {r0 : U3 ⟶ U4} {fc0 : U4 ⟶ U5} {wl0 : U5 ⟶ U6}
      {fe0 : U1 ⟶ U7} {fd0 : U7 ⟶ U8} {v0 : U8 ⟶ U9} {w0 : U9 ⟶ U10} {u0 : U10 ⟶ U6}
      {fm0 : U8 ⟶ U11} {sa0 : U11 ⟶ U12} {fa0 : U12 ⟶ U6}
      (h34 : i0 ≫ j0 ≫ r0 ≫ fc0 ≫ wl0 = fe0 ≫ fd0 ≫ v0 ≫ w0 ≫ u0)
      (h2 : fm0 ≫ sa0 ≫ fa0 = v0 ≫ w0 ≫ u0) :
      i0 ≫ j0 ≫ r0 ≫ fc0 ≫ wl0 = fe0 ≫ fd0 ≫ fm0 ≫ sa0 ≫ fa0 := by
    rw [h34, ← h2]
  have hsub342 := hstepD hsub34 hsub2
  have hstepE
      {X0 Y0 : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} B).1))}
      {Z0 T0 U0 : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} A).1))}
      {M0 M1 N0 O0 : DerivedCategory.{u + 1} (schemeULift B).Modules}
      {P0 Q0 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {b0 : X0 ⟶ Y0} {a0 : ZL[a].obj Y0 ⟶ U0} {c0 : Z0 ⟶ T0} {l0 : T0 ⟶ U0}
      {i0 : F.obj M0 ⟶ P0} {j0 : P0 ⟶ Q0} {r0 : Q0 ⟶ V[A].obj Z0}
      {p0 : M0 ⟶ V[B].obj X0} {e1 : M0 ⟶ M1} {e2 : M1 ⟶ N0} {d0 : N0 ⟶ O0} {m0 : O0 ⟶ V[B].obj Y0}
      (h342 : i0 ≫ j0 ≫ r0 ≫ V[A].map c0 ≫ V[A].map l0 =
        F.map (e1 ≫ e2) ≫ F.map d0 ≫ F.map m0 ≫ s[a].app Y0 ≫ V[A].map a0)
      (hb0 : p0 ≫ V[B].map b0 = e1 ≫ e2 ≫ d0 ≫ m0) :
      i0 ≫ j0 ≫ r0 ≫ V[A].map (c0 ≫ l0) =
        (F.map p0 ≫ s[a].app X0) ≫ V[A].map (ZL[a].map b0 ≫ a0) := by
    rw [V[A].map_comp, h342, V[A].map_comp]
    have hs : F.map (V[B].map b0) ≫ s[a].app Y0 = s[a].app X0 ≫ V[A].map (ZL[a].map b0) :=
      s[a].naturality b0
    calc F.map (e1 ≫ e2) ≫ F.map d0 ≫ F.map m0 ≫ s[a].app Y0 ≫ V[A].map a0
        = F.map (e1 ≫ e2 ≫ d0 ≫ m0) ≫ s[a].app Y0 ≫ V[A].map a0 := by simp only [F.map_comp, Category.assoc]
      _ = F.map (p0 ≫ V[B].map b0) ≫ s[a].app Y0 ≫ V[A].map a0 := by rw [← hb0]
      _ = F.map p0 ≫ (F.map (V[B].map b0) ≫ s[a].app Y0) ≫ V[A].map a0 := by simp only [F.map_comp, Category.assoc]
      _ = F.map p0 ≫ (s[a].app X0 ≫ V[A].map (ZL[a].map b0)) ≫ V[A].map a0 := by rw [hs]
      _ = (F.map p0 ≫ s[a].app X0) ≫ V[A].map (ZL[a].map b0) ≫ V[A].map a0 := by simp only [Category.assoc]
  have hsubE := hstepE hsub342 hb
  have hstepF
      {X0 Y0 : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} B).1))}
      {Z0 T0 U0 : DerivedCategory.{u + 1} (SheafOfModules.{u + 1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} A).1))}
      {P0 Q0 R0 : DerivedCategory.{u + 1} (schemeULift A).Modules}
      {b0 : X0 ⟶ Y0} {a0 : ZL[a].obj Y0 ⟶ U0} {c0 : Z0 ⟶ T0} {t0 : Z0 ⟶ ZL[a].obj X0} {l0 : T0 ⟶ U0}
      (hb_iso : IsIso b0) (ha_iso : IsIso a0)
      {i0 : P0 ⟶ Q0} {j0 : Q0 ⟶ R0} {r0 : R0 ⟶ V[A].obj Z0} {rhs : P0 ⟶ V[A].obj (ZL[a].obj X0)}
      (hE : i0 ≫ j0 ≫ r0 ≫ V[A].map (c0 ≫ l0) = rhs ≫ V[A].map (ZL[a].map b0 ≫ a0))
      (ht : t0 ≫ ZL[a].map b0 ≫ a0 = c0 ≫ l0) :
      i0 ≫ j0 ≫ r0 ≫ V[A].map t0 = rhs := by
    let eb := @asIso _ _ _ _ b0 hb_iso
    let ea := @asIso _ _ _ _ a0 ha_iso
    let e := V[A].mapIso (ZL[a].mapIso eb ≪≫ ea)
    calc i0 ≫ j0 ≫ r0 ≫ V[A].map t0
        = (i0 ≫ j0 ≫ r0 ≫ V[A].map t0) ≫ e.hom ≫ e.inv := by rw [e.hom_inv_id, Category.comp_id]
      _ = (i0 ≫ j0 ≫ r0 ≫ V[A].map (t0 ≫ ZL[a].map b0 ≫ a0)) ≫ e.inv := by
          simp only [e, eb, ea, Functor.mapIso_hom, Iso.trans_hom, asIso_hom, V[A].map_comp, Category.assoc]
      _ = (i0 ≫ j0 ≫ r0 ≫ V[A].map (c0 ≫ l0)) ≫ e.inv := by rw [ht]
      _ = (rhs ≫ V[A].map (ZL[a].map b0 ≫ a0)) ≫ e.inv := by rw [hE]
      _ = rhs ≫ e.hom ≫ e.inv := by
          simp only [e, eb, ea, Functor.mapIso_hom, Iso.trans_hom, asIso_hom, V[A].map_comp, Category.assoc]
      _ = rhs := by rw [e.hom_inv_id, Category.comp_id]
  have hb_iso : IsIso (FC[b].app ⟨X, hx, hf⟩) :=
    ((@asIso _ _ _ _ (FC[b]) (totalLeftPullbackFlatKFlatComparisonIsIso _ _ Z[b])).app ⟨X, hx, hf⟩).isIso_hom
  have ha_iso : IsIso (FC[a].app ⟨Xb, hxb, hfb⟩) :=
    ((@asIso _ _ _ _ (FC[a]) (totalLeftPullbackFlatKFlatComparisonIsIso _ _ Z[a])).app ⟨Xb, hxb, hfb⟩).isIso_hom
  exact hstepF hb_iso ha_iso hsubE hflat

end HodgeAtoms.SchemeEtaleZariski
