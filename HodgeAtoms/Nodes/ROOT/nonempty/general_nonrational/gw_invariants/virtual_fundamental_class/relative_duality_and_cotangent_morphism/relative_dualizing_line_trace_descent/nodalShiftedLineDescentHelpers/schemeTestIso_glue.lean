module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTestIso_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.schemeTestIso_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.etaleIso_glue_of_affine
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_stack_map_preimage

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

private theorem nodal_sections_equal {A B : Type*} (R : A → Prop)
    (uniq : ∀ a b, R a → R b → a = b) (v : A → B) (x y : B)
    (hx : ∃ a, R a ∧ x = v a) (hy : ∃ a, R a ∧ y = v a) : x = y := by
  obtain ⟨a, ha, ex⟩ := hx
  obtain ⟨b, hb, ey⟩ := hy
  exact ex.trans ((congrArg v (uniq a b ha hb)).trans ey.symm)

private theorem schemeTestIso_compatible {B : Scheme.{u}} (L M : Mod[schemeStack B])
    (R : ∀ (T : Scheme.{u}) (k : T ⟶ B),
      ((P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M) → Prop)
    (uniq : ∀ T k a b, R T k a → R T k b → a = b)
    (res : ∀ T k a, R T k a → ∀ (Z : Scheme.{u}) (q : Z ⟶ T),
      let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
      R Z (q ≫ k) (C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso a ≪≫ (C.app M).symm))
    (W : B → Scheme.{u}) (v : ∀ i, W i ⟶ B)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (v i)))
    (ψ : ∀ i, (P(E[schemeStackMap (v i),DM[B],DM[W i]])).obj L ≅
      (P(E[schemeStackMap (v i),DM[B],DM[W i]])).obj M)
    (hψ : ∀ i, R (W i) (v i) (ψ i))
    (i j : B) (Z : Scheme.{u}) (r : Z ⟶ B)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap r))
    (g₁ : (⟨AlgSpace.ofScheme.obj Z, schemeStackMap r, hu⟩ : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩)
    (g₂ : (⟨AlgSpace.ofScheme.obj Z, schemeStackMap r, hu⟩ : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor) ⟶
      ⟨AlgSpace.ofScheme.obj (W j), schemeStackMap (v j), hv j⟩) :
    let D : B → AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
      fun x => ⟨AlgSpace.ofScheme.obj (W x), schemeStackMap (v x), hv x⟩
    (L.val.linearHom M).obj.map g₁.op
        ((L.linearHomObjEquiv M (D i)).symm (etalePullbackHomToOverHom (Y := schemeStack B)
          DM[B] (D i) (L := L) (M := M) (ψ i).hom)) =
      (L.val.linearHom M).obj.map g₂.op
        ((L.linearHomObjEquiv M (D j)).symm (etalePullbackHomToOverHom (Y := schemeStack B)
          DM[B] (D j) (L := L) (M := M) (ψ j).hom)) := by
  intro D
  let V : AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj Z, schemeStackMap r, hu⟩
  exact nodal_sections_equal (R Z r) (uniq Z r)
    (fun b => (L.linearHomObjEquiv M V).symm (etalePullbackHomToOverHom (Y := schemeStack B)
      DM[B] V (L := L) (M := M) b.hom)) _ _
    (schemeTestIso_restrict L M R res (v i) (hv i) (ψ i) (hψ i) r hu g₁)
    (schemeTestIso_restrict L M R res (v j) (hv j) (ψ j) (hψ j) r hu g₂)

theorem schemeTestIso_glue {B : Scheme.{u}} (L M : Mod[schemeStack B])
    (R : ∀ (T : Scheme.{u}) (k : T ⟶ B),
      ((P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M) → Prop)
    (uniq : ∀ T k a b, R T k a → R T k b → a = b)
    (res : ∀ T k a, R T k a → ∀ (Z : Scheme.{u}) (q : Z ⟶ T),
      let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
      R Z (q ≫ k) (C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso a ≪≫ (C.app M).symm))
    (W : B → Scheme.{u}) (v : ∀ i, W i ⟶ B)
    (hv : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (v i)))
    (hc : (etaleTopology (schemeStack B).toSchPseudofunctor).CoversTop
        (fun i => ⟨AlgSpace.ofScheme.obj (W i), schemeStackMap (v i), hv i⟩))
    (stable : ∀ (Z : Scheme.{u}) (q : Z ⟶ B),
        ∃ h : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (pullback.snd (v i) q)),
          (etaleTopology (schemeStack Z).toSchPseudofunctor).CoversTop
            (fun i => ⟨AlgSpace.ofScheme.obj (pullback (v i) q), schemeStackMap (pullback.snd (v i) q), h i⟩))
    (ψ : ∀ i, (P(E[schemeStackMap (v i),DM[B],DM[W i]])).obj L ≅
      (P(E[schemeStackMap (v i),DM[B],DM[W i]])).obj M)
    (hψ : ∀ i, R (W i) (v i) (ψ i)) :
    ∃ b : L ≅ M, ∀ T k a, R T k a → (P(E[schemeStackMap k,DM[B],DM[T]])).map b.hom = a.hom := by
  let D : ULift.{u + 1} B → AlgebraicSpaceEtaleObject (schemeStack B).toSchPseudofunctor :=
    fun i => ⟨AlgSpace.ofScheme.obj (W i.down), schemeStackMap (v i.down), hv i.down⟩
  have hcov : (etaleTopology (schemeStack B).toSchPseudofunctor).CoversTop D := by
    intro Q
    refine (etaleTopology (schemeStack B).toSchPseudofunctor).superset_covering ?_ (hc Q)
    intro Z g hg
    obtain ⟨i, ⟨h⟩⟩ := hg
    exact ⟨ULift.up i, ⟨h⟩⟩
  have h := etaleIso_glue_of_affine (Y := schemeStack B) DM[B] L M D hcov (fun i => ψ i.down)
  suffices ∃ b : L ≅ M, ∀ i, (P(E[schemeStackMap (v i),DM[B],DM[W i]])).map b.hom = (ψ i).hom by
    obtain ⟨b, hb⟩ := this
    refine ⟨b, schemeTestIso_ext L M R uniq res W v stable b ?_⟩
    intro i
    have e : (P(E[schemeStackMap (v i),DM[B],DM[W i]])).mapIso b = ψ i := Iso.ext (hb i)
    rw [e]
    exact hψ i
  have aux : ∀ b : L ≅ M,
      (∀ i, (P(E[(D i).v, DM[B], algebraicSpace_isDeligneMumford (D i).V])).map b.hom =
        (ψ i.down).hom) →
      ∀ i, (P(E[schemeStackMap (v i),DM[B],DM[W i]])).map b.hom = (ψ i).hom :=
    fun _ hb i => hb (ULift.up i)
  apply Exists.imp aux
  apply h
  intro i j Z _ u hu g₁ g₂
  obtain ⟨r, he⟩ : ∃ r : Z ⟶ B, schemeStackMap r = u :=
    ⟨_, schemeStackMap_preimage_homOfStrongTrans u⟩
  subst u
  exact schemeTestIso_compatible L M R uniq res W v hv ψ hψ i.down j.down Z r hu g₁ g₂

end HodgeAtoms

