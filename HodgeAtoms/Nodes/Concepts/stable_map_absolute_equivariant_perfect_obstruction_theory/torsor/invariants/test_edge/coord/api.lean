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
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.path.api
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.edge
import all HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.torsor.invariants.triangle.span
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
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
/-- An edge can be presented using any transport that realizes the equalities of its two endpoints. -/
theorem spanTransportEdge_of_coordinates
    {S : Type*} [Bicategory S] {P Z R D : S} {E : Type*} [Category* E]
    (c : P ⟶ Z) (a b : R ⟶ P) (χ : a ≫ c ≅ b ≫ c)
    (V : (D ⟶ P) → E) (path : ∀ l : D ⟶ R, V (l ≫ b) ⟶ V (l ≫ a))
    (cast : ∀ {x y : D ⟶ P}, x = y → (V x ⟶ V y))
    (hcast : ∀ {x y : D ⟶ P} (p : x = y), cast p = eqToHom (congrArg V p))
    (x y : D ⟶ P) (z : x ≫ c ≅ y ≫ c) {N : E} (r : N ⟶ V y) (v : N ⟶ V x)
    (k : D ⟶ R) (p : x = k ≫ a) (q : y = k ≫ b) (m : V (k ≫ b) ⟶ V (k ≫ a))
    (hm : path k = m)
    (hc : whiskerRightIso (eqToIso p) c ≪≫
      (associator k a c) ≪≫ whiskerLeftIso k χ ≪≫ (associator k b c).symm =
      z ≪≫ whiskerRightIso (eqToIso q) c)
    (hv : v ≫ cast p = r ≫ cast q ≫ m) :
    IsSpanTransportEdge c a b χ V path x y z r v := by
  refine ⟨k, p, q, hc, ?_⟩
  rw [← hcast, ← hcast, hm]
  exact hv

/-- A kernel point with the prescribed cell and coordinate formula gives a kernel edge. -/
theorem isDmKernelEdge_of_coordinates
    {P Z : StackInGroupoids.{0}} (c : StackInGroupoids.Hom P Z)
    (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
    (M : DifferentialStackModules P) :
    let R := twoFibreProductStack c c
    let hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford c c hP hZ hP
    let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{1,0} c c
    let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{1,0} c c
    let L := dmModulePullback a hP hR
    let U := dmModulePullback b hP hR
    ∀ e : L.obj M ≅ U.obj M,
    ∀ (D : StackInGroupoids.{0}) (hD : IsDeligneMumford D)
      (d y : StackInGroupoids.Hom D P)
      (z : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor)
        (G := Z.toSchPseudofunctor)) (d.vcomp c) (y.vcomp c))
      {N : DifferentialStackModules D}
      (r : N ⟶ (dmModulePullback y hP hD).obj M)
      (v : N ⟶ (dmModulePullback d hP hD).obj M)
      (k : StackInGroupoids.Hom D R) (hd : d = k.vcomp a) (hy : y = k.vcomp b),
    let cell := (associator (B := SchPseudofunctor.{0}) k a c) ≪≫
        whiskerLeftIso (B := SchPseudofunctor.{0}) k (twoFibreProductComm c c) ≪≫
        (associator (B := SchPseudofunctor.{0}) k b c).symm
    let path := (dmModulePullbackComp k b hD hR hP).inv.app M ≫
      (dmModulePullback k hR hD).map e.inv ≫ (dmModulePullbackComp k a hD hR hP).hom.app M
    whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hd) c ≪≫ cell =
      z ≪≫ whiskerRightIso (B := SchPseudofunctor.{0}) (eqToIso hy) c →
    v ≫ (dmModulePullbackCongr hP hD hd).hom.app M = r ≫ (dmModulePullbackCongr hP hD hy).hom.app M ≫ path →
    IsDmKernelEdge c hP hZ M e D hD d y z r v := by
  intro R hR a b L U e D hD d y z N r v k hd hy cell path hc hv
  exact spanTransportEdge_of_coordinates (S := SchPseudofunctor.{0})
    (P := P.toSchPseudofunctor) (Z := Z.toSchPseudofunctor) (R := R.toSchPseudofunctor)
    (D := D.toSchPseudofunctor) (E := DifferentialStackModules D)
    c a b (twoFibreProductComm c c)
    (fun f : StackInGroupoids.Hom D P => (dmModulePullback f hP hD).obj M)
    (dmKernelPath c hP hZ M e D hD)
    (fun {_ _} h => (dmModulePullbackCongr hP hD h).hom.app M)
    (fun {_ _} h => dmModulePullbackCongr_hom_app hP hD h M)
    d y z r v k hd hy path (dmKernelPath_apply c hP hZ M e D hD k) hc hv

end HodgeAtoms
