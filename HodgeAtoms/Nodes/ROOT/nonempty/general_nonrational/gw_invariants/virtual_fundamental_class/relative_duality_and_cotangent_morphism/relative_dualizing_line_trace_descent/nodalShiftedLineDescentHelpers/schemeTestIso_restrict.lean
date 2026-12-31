module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.dm_ring_lift.scheme_valued_pairs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.scheme_stack_two_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.chartOverlapBase

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
  TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open CategoryTheory.Sheaf TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u v u₁ v₁
local notation "Oet[" X "]" => structureSheafCommRing
  (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => HodgeAtoms.Stack.DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "P(" m ")" => Sheaf.modulePullback _ _ m
local notation "DM[" T "]" => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g


set_option backward.isDefEq.respectTransparency false
attribute [local irreducible] modulePullback inducedEtaleRingedToposMorphism structureSheafCommRing

private theorem schemeTestIso_symm {X Y : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hY : IsDeligneMumford Y) {f g : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor} (h : f = g) :
    (etaleModuleTwoIso (eqToIso h).symm hX hY).symm = etaleModuleTwoIso (eqToIso h) hX hY := by
  subst g
  change (etaleModuleTwoIso (Iso.refl f) hX hY).symm = etaleModuleTwoIso (Iso.refl f) hX hY
  rw [etaleModuleTwoIso_refl]
  rfl

private theorem schemeTestIso_change {B : Scheme.{u}} (L M : Mod[schemeStack B])
    (R : ∀ (T : Scheme.{u}) (k : T ⟶ B),
      ((P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M) → Prop)
    (res : ∀ T k a, R T k a → ∀ (Z : Scheme.{u}) (q : Z ⟶ T),
      let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
      R Z (q ≫ k) (C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso a ≪≫ (C.app M).symm))
    {T : Scheme.{u}} (k : T ⟶ B)
    (a : (P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M)
    (ha : R T k a) {Z : Scheme.{u}} (r : Z ⟶ B)
    (u : StackInGroupoids.Hom (schemeStack Z) (schemeStack T)) (q : Z ⟶ T)
    (hu : u = schemeStackMap q)
    (e : Cell(schemeStack Z, schemeStack B; schemeStackMap r, u.vcomp (schemeStackMap k))) :
    let C := etaleModuleCompIso (schemeStackMap k) u DM[B] DM[T] DM[Z]
    let tri := C.symm ≪≫ etaleModuleTwoIso e.symm DM[B] DM[Z]
    R Z r (tri.symm.app L ≪≫ (P(E[u,DM[T],DM[Z]])).mapIso a ≪≫ tri.app M) := by
  subst u
  let c : Cell(schemeStack Z, schemeStack B; schemeStackMap (q ≫ k),
      (schemeStackMap q).vcomp (schemeStackMap k)) := eqToIso (schemeStackMap_comp_eq q k)
  have hr : r = q ≫ k := eq_of_schemeStackMap_iso (e ≪≫ c.symm)
  subst r
  have he : e = c := Iso.ext (schemeStack_twoCell_eq _ _ _ _ _)
  subst e
  intro C tri
  have htri : tri.symm = etaleModuleTwoIso c DM[B] DM[Z] ≪≫ C := by
    rw [show tri.symm = (etaleModuleTwoIso c.symm DM[B] DM[Z]).symm ≪≫ C by rfl]
    rw [schemeTestIso_symm (X := schemeStack B) (Y := schemeStack Z)
      DM[B] DM[Z] (schemeStackMap_comp_eq q k)]
  have htri' : tri = (etaleModuleTwoIso c DM[B] DM[Z] ≪≫ C).symm := congrArg Iso.symm htri
  rw [htri, htri']
  exact res T k a ha Z q

theorem schemeTestIso_restrict {B : Scheme.{u}} (L M : Mod[schemeStack B])
    (R : ∀ (T : Scheme.{u}) (k : T ⟶ B),
      ((P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M) → Prop)
    (res : ∀ T k a, R T k a → ∀ (Z : Scheme.{u}) (q : Z ⟶ T),
      let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
      R Z (q ≫ k) (C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso a ≪≫ (C.app M).symm))
    {T : Scheme.{u}} (k : T ⟶ B)
    (hk : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap k))
    (a : (P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M)
    (ha : R T k a) {Z : Scheme.{u}} (r : Z ⟶ B)
    (hr : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap r))
    (g : (⟨AlgSpace.ofScheme.obj Z, schemeStackMap r, hr⟩ :
      AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor) ⟶
        ⟨AlgSpace.ofScheme.obj T, schemeStackMap k, hk⟩) :
    let U : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj T, schemeStackMap k, hk⟩
    let V : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj Z, schemeStackMap r, hr⟩
    ∃ b, R Z r b ∧
      (L.val.linearHom M).obj.map g.op
        ((L.linearHomObjEquiv M U).symm (etalePullbackHomToOverHom (Y := schemeStack B) DM[B] U (L := L) (M := M) a.hom)) =
      (L.linearHomObjEquiv M V).symm (etalePullbackHomToOverHom (Y := schemeStack B) DM[B] V (L := L) (M := M) b.hom) := by
  intro U V
  let q : Z ⟶ T := yoneda.preimage g.φ.hom
  let u : StackInGroupoids.Hom (schemeStack Z) (schemeStack T) := Pseudofunctor.ofPresheafMap g.φ.hom
  have hu : u = schemeStackMap q := by
    have hq : yoneda.map q = g.φ.hom := yoneda.map_preimage _
    rw [schemeStackMap_def, hq]
  exact ⟨_, schemeTestIso_change L M R res k a ha r u q hu g.iso,
    etalePullbackHomToOverHom_restrict (Y := schemeStack B) DM[B] g (L := L) (M := M) a.hom⟩

end HodgeAtoms


