module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import Mathlib.CategoryTheory.CommSq
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.EquivariantActionGroupoidDescent
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.tripDom

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.roof_paste

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- On an overlap it suffices to compare the two coefficient maps with the
action using one common direct image functor and its three base change maps. -/
theorem dmTorsorObjectMarking_directImage
    {E : DerivedCategory (DifferentialStackModules Z)}
    {A : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj A)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) :
  let R := twoFibreProductStack q q
  let hR : IsDeligneMumford R := (dmStackFibreProduct_isDeligneMumford q q hP hZ hP)
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let d := O.transition
  let J := dmStackDerivedPullback a hP hR
  let K := dmStackDerivedPullback b hP hR
  let L := dmStackDerivedPullback d hGX hR
  let l₀ := dmEtaleDerivedTriangleComparison q a (b.vcomp q) (twoFibreProductComm q q) hP hZ hR
  let l₁ := dmEtaleDerivedTriangleComparison q b (b.vcomp q) (Iso.refl _) hP hZ hR
  let r₀ := dmEtaleDerivedTriangleComparison p a (d.vcomp s) O.before hP hX hR
  let r₁ := dmEtaleDerivedTriangleComparison p b (d.vcomp action.smul) O.afterAction hP hX hR
  let s₀ := dmEtaleDerivedTriangleComparison s d (d.vcomp s) (Iso.refl _) hGX hX hR
  let s₁ := dmEtaleDerivedTriangleComparison action.smul d (d.vcomp action.smul) (Iso.refl _) hGX hX hR
  ∀ {C : Type*} [Category* C] (F : C ⥤ DerivedCategory (DifferentialStackModules R))
    {U V W : C}
    (u : (dmStackDerivedPullback (b.vcomp q) hZ hR).obj E ⟶ F.obj U)
    (v : (dmStackDerivedPullback (d.vcomp s) hX hR).obj A ⟶ F.obj V)
    (w : (dmStackDerivedPullback (d.vcomp action.smul) hX hR).obj A ⟶ F.obj W) [Mono w]
    (x : U ⟶ V) (y : U ⟶ W) (z : V ⟶ W),
    J.map j.hom ≫ r₀.hom.app A ≫ v = l₀.hom.app E ≫ u ≫ F.map x →
    K.map j.hom ≫ r₁.hom.app A ≫ w = l₁.hom.app E ≫ u ≫ F.map y →
    L.map α.descentIso.hom ≫ s₁.hom.app A ≫ w = s₀.hom.app A ≫ v ≫ F.map z →
    x ≫ z = y →
    DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j α := by
  intro R hR a b product s d J K L l₀ l₁ r₀ r₁ s₀ s₁ C _ F U V W u v w _ x y z ha hb hk hc
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let ca := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p a s O.transition O.before hX hP hGX hR
  let cb := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := product) (X := X.X)
    p b action.smul O.transition O.afterAction hX hP hGX hR
  exact directImageMarking_of_faces F (J.map j.hom) (K.map j.hom) (θ.hom.app E)
    (ca.hom.app A) (cb.hom.app A) (L.map α.descentIso.hom)
    (l₀.app E) (l₁.app E) (r₀.app A) (r₁.app A) (s₀.app A) (s₁.app A) u v w x y z
    (dmPullbackSquare_triangle q a q b (twoFibreProductComm q q) hZ hP hP hR E)
    (dmPullbackSquare_triangle p a s d O.before hX hP hGX hR A)
    (dmPullbackSquare_triangle p b action.smul d O.afterAction hX hP hGX hR A)
    ha hb hk hc

end HodgeAtoms
