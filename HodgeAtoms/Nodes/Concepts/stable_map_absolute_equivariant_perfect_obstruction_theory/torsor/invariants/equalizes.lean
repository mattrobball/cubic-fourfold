module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.good_pair_principal_projection
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.module.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.triple
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.presented.api
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare.api

public import HodgeAtoms.Nodes.Concepts.fixed_module_descent_iso
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.property

public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.cover
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.fork
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.condition
public import HodgeAtoms.Nodes.Concepts.stable_map_universal_target_under_postcomposition.two_fiber_product_action
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.mate.api
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.edge
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.transport
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.extension.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.face
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.on_test
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.test.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path.api
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans MonObj
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open Bicategory
open CategoryTheory.Limits TauCeti.AlgebraicGeometry.Spaces
/-- Cancel a pair of pullback comparisons on two faces linked by inverse transport. -/
theorem invariantFaces_of_transport {C : Type*} [Category* C]
    {N T A B Y Z : C} (a : A ≅ Y) (b : B ≅ Z) (e : A ≅ B)
    (t : N ⟶ T) (p : T ⟶ Y) (q : T ⟶ Z) (x : T ⟶ A) (y : T ⟶ B)
    (f : Z ⟶ Y) (hf : f = b.inv ≫ e.inv ≫ a.hom)
    (h : t ≫ p = (t ≫ q) ≫ f)
    (hx : p ≫ a.inv = x) (hy : q ≫ b.inv = y) :
    t ≫ x ≫ e.hom = t ≫ y := by
  rw [← hx, ← hy, Category.assoc p, ← Category.assoc, h, hf]
  simp

/-- The pulled-back direct image faces agree after the local extension
because the transition satisfies the kernel-pair cocycle. -/
theorem dmLiftEdgeEqualizes
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (hc : IsRepresentableWith (fun _ _ _ => True) c)
    {W : Scheme.{0}} (l : StackInGroupoids.Hom (schemeStack W) P)
    (he : IsRepresentableWith (HoldsViaSome @Etale) (l.vcomp c))
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let _F := dmModulePullback c hZ hP
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    let θ := dmModuleSquareOfCell c a c b (twoFibreProductComm c c) hZ hP hP hR
    ∀ e : L.obj M ≅ U.obj M,
    let w := schemeStack_isDeligneMumford W
    let u := l.vcomp c
    let G := Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism c hZ hP)
    let S := dmModulePullback l hP w
    let V := dmModulePullback u hZ w
    ∀ t : S.obj M ⟶ V.obj (G.obj M), DmIsLiftEdgeExtension c hP hZ l M e t →
    dmModuleKernelCocycle c hP hZ M e →
    let A := dmModulePullbackAdj c hZ hP
    let B := dmModulePullbackAdj (a.vcomp c) hZ hR
    let α := (dmModulePullbackComp a c hR hP hZ).symm
    InvariantFacesEqual A B α θ e S V t := by
  intro R hR a b F L U θ e w u G S V t ht hco A B α
  refine dmInvariantFacesEqual_of_test c hP hZ hc l he M e t ?_
  intro D hD i q cell I Q σ
  let χ := twoFibreProductComm c c
  let za := (associator (B := SchPseudofunctor.{0}) i a c) ≪≫ cell
  let zb := (associator (B := SchPseudofunctor.{0}) i b c) ≪≫
      (whiskerLeftIso (B := SchPseudofunctor.{0}) i χ).symm ≪≫ cell
  let r := (dmModulePullbackComp q l hD w hP).hom.app M
  let z := (associator (B := SchPseudofunctor.{0}) q l c).symm
  let ε := A.counit.app M
  let p := (dmModuleSquareOfCell c (i.vcomp a) u q za hZ hP w hD).inv.app (G.obj M) ≫
      (dmModulePullback (i.vcomp a) hP hD).map ε
  let p' := (dmModuleSquareOfCell c (i.vcomp b) u q zb hZ hP w hD).inv.app (G.obj M) ≫
      (dmModulePullback (i.vcomp b) hP hD).map ε
  have h := dmKernelTriangle c hP hZ M e hco D hD i (q.vcomp l) (za ≪≫ z) (zb ≪≫ z)
    r (Q.map t ≫ p) (Q.map t ≫ p') (by
      dsimp only [za, zb, χ]
      apply Iso.ext; simp; rfl)
    (dmLiftEdgeOnTest c hP hZ l M e t ht D hD (i.vcomp a) q za)
    (dmLiftEdgeOnTest c hP hZ l M e t ht D hD (i.vcomp b) q zb)
  have hf := dmModuleFaceAtTest c a b u i q χ cell hP hZ hR w hD (G.obj M) M ε
  have H := invariantFaces_of_transport ((dmModulePullbackComp i a hD hR hP).app M)
    ((dmModulePullbackComp i b hD hR hP).app M) (I.mapIso e)
    (Q.map t) p p'
    (σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫ I.map (L.map ε))
    (σ.inv.app (G.obj M) ≫ I.map (α.hom.app (G.obj M)) ≫
        I.map (θ.hom.app (G.obj M)) ≫ I.map (U.map ε))
    (dmKernelPath c hP hZ M e D hD i) (dmKernelPath_apply c hP hZ M e D hD i) h
    (by dsimp only [p]; rw [Category.assoc]; exact hf.1)
    (by dsimp only [p']; rw [Category.assoc]; exact hf.2)
  simpa only [Category.assoc, CategoryTheory.Functor.mapIso_hom] using H

end HodgeAtoms
