module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalShiftedLineDescentHelpers.nodalLineTests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodalSquareLineGluing.overBridge
import StacksFrontier.Topology.Sheaves.Cohomology.LocallyConcentratedFormality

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


private theorem nodalTest_over_eq {Y : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    {ι : Type u} {Z : ι → AlgebraicSpaceEtaleObject Y.toSchPseudofunctor}
    (hc : (etaleTopology Y.toSchPseudofunctor).CoversTop Z)
    {L M : Mod[Y]} {a b : L ⟶ M}
    (h : ∀ i, (P(E[(Z i).v,hY,algebraicSpace_isDeligneMumford (Z i).V])).map a =
      (P(E[(Z i).v,hY,algebraicSpace_isDeligneMumford (Z i).V])).map b) : a = b := by
  apply Stacks.SheafOfModules.hom_ext_of_coversTop hc
  intro i
  have hi := congrArg (etalePullbackHomToOverHom hY (Z i) (L := L) (M := M)) (h i)
  rw [etalePullbackHomToOverHom_map, etalePullbackHomToOverHom_map] at hi
  exact hi

private theorem schemeTestIso_map {B T Z : Scheme.{u}} (L M : Mod[schemeStack B])
    (k : T ⟶ B) (q : Z ⟶ T) (b : L ≅ M) :
    let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
      etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
    C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso
      ((P(E[schemeStackMap k,DM[B],DM[T]])).mapIso b) ≪≫ (C.app M).symm =
        (P(E[schemeStackMap (q ≫ k),DM[B],DM[Z]])).mapIso b := by
  intro C
  apply Iso.ext
  have h := C.hom.naturality b.hom
  dsimp only [Functor.comp_map] at h
  rw [Iso.trans_hom, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.mapIso_hom,
    ← Category.assoc, ← h, Category.assoc, Iso.symm_hom, Iso.app_inv, Iso.hom_inv_id_app,
    Category.comp_id, Functor.mapIso_hom]

theorem schemeTestIso_ext {B : Scheme.{u}} (L M : Mod[schemeStack B])
    (R : ∀ (T : Scheme.{u}) (k : T ⟶ B),
      ((P(E[schemeStackMap k,DM[B],DM[T]])).obj L ≅ (P(E[schemeStackMap k,DM[B],DM[T]])).obj M) → Prop)
    (uniq : ∀ T k a b, R T k a → R T k b → a = b)
    (res : ∀ T k a, R T k a → ∀ (Z : Scheme.{u}) (q : Z ⟶ T),
      let C := etaleModuleTwoIso (eqToIso (schemeStackMap_comp_eq q k)) DM[B] DM[Z] ≪≫
        etaleModuleCompIso (schemeStackMap k) (schemeStackMap q) DM[B] DM[T] DM[Z]
      R Z (q ≫ k) (C.app L ≪≫ (P(E[schemeStackMap q,DM[T],DM[Z]])).mapIso a ≪≫ (C.app M).symm))
    (W : B → Scheme.{u}) (v : ∀ i, W i ⟶ B)
    (stable : ∀ (Z : Scheme.{u}) (q : Z ⟶ B),
        ∃ h : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (schemeStackMap (pullback.snd (v i) q)),
          (etaleTopology (schemeStack Z).toSchPseudofunctor).CoversTop
            (fun i => ⟨AlgSpace.ofScheme.obj (pullback (v i) q), schemeStackMap (pullback.snd (v i) q), h i⟩))
    (b : L ≅ M)
    (hb : ∀ i, R (W i) (v i) ((P(E[schemeStackMap (v i),DM[B],DM[W i]])).mapIso b)) :
    ∀ T k a, R T k a → (P(E[schemeStackMap k,DM[B],DM[T]])).map b.hom = a.hom := by
  intro T k a ha
  obtain ⟨hv, hc⟩ := stable T k
  apply nodalTest_over_eq (Y := schemeStack T) DM[T] hc
  intro i
  let p := pullback.fst (v i) k
  let q := pullback.snd (v i) k
  have h₁ := res _ _ _ (hb i) _ p
  dsimp only at h₁
  rw [schemeTestIso_map] at h₁
  have h₂ : ∀ (r : pullback (v i) k ⟶ B), p ≫ v i = r →
      R _ r ((P(E[schemeStackMap r,DM[B],DM[pullback (v i) k]])).mapIso b) := by
    rintro _ rfl
    exact h₁
  have h₃ := h₂ (q ≫ k) pullback.condition
  rw [← schemeTestIso_map L M k q b] at h₃
  have he := congrArg Iso.hom (uniq _ _ _ _ h₃ (res _ _ _ ha _ q))
  simp only [Iso.trans_hom, Functor.mapIso_hom, cancel_epi, cancel_mono] at he
  exact he

end HodgeAtoms
