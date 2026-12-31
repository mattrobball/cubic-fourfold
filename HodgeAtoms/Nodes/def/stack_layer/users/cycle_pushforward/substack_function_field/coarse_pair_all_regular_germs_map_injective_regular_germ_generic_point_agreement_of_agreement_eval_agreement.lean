module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesGenericPoint
import StacksFrontier.AlgebraicGeometry.Smooth.CechTorsorAssembly
import StacksFrontier.AlgebraicGeometry.StalkBridge.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- If the sheafified pullbacks of two global functions on `U` along a morphism from an
étale object over a dense open of `|W|` agree, and a scheme point of that étale object maps
to the generic point of `U`, then the pullbacks of the two functions to the spectrum of the
local ring of `U` at its generic point agree. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.generic_point_agreement_of_agreement.eval_agreement"]
theorem coarsePairSectionToRationalGerm_genericPointAgreement_evalAgreement
    {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X)
    (hDM : IsDeligneMumford W.W.toStack)
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    [AlgebraicGeometry.IsIntegral U.1]
    (f g : globalFunctions (yoneda.obj U.1))
    (B0 : {s : Set (dmFiniteTypeProperStacks.points W.W.toStack) //
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s ∧
        @Dense _ (dmFiniteTypeProperStacks.pointsTopology W.W.toStack) s})
    (W' : denseOpenEtaleSubcategory W.W.toStack B0)
    (φ : W'.1.V.obj ⟶ yoneda.obj U.1)
    (T : Scheme.{u}) (x : yoneda.obj T ⟶ W'.1.V.obj) (t₀ : T) (u : T ⟶ U.1)
    (hx : x ≫ φ = yoneda.map u)
    (hu : u t₀ = genericPoint ↥U.1)
    (hsheaf : (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ f) =
      (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
        (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
          forget₂ CommRingCat RingCat)).app (op W'.1) (globalFunctionsMap φ g)) :
    globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U.1 (genericPoint ↥U.1))) f =
      globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U.1 (genericPoint ↥U.1))) g := by
  classical
  have hnat : ∀ {Y : Scheme.{u}} (s : globalFunctions (yoneda.obj Y)) {T' : Scheme.{u}}
      (t : T' ⟶ Y),
      s.1 ((yoneda.obj Y).elementsMk (op T') ((yoneda.obj Y).map t.op (𝟙 Y))) =
        (ConcreteCategory.hom (Scheme.Γ.map t.op))
          (s.1 ((yoneda.obj Y).elementsMk (op Y) (𝟙 Y))) := by
    intro Y s T' t
    have hα := s.2 (CategoryTheory.Functor.Elements.homMk
      (x := (yoneda.obj Y).elementsMk (op Y) (𝟙 Y))
      (y := (yoneda.obj Y).elementsMk (op T') ((yoneda.obj Y).map t.op (𝟙 Y))) t.op (by rfl))
    exact hα.symm
  have hsheafP : Presheaf.IsSheaf (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat) :=
    structurePresheaf_isSheaf W.W.toStack
  have hiso : IsIso (toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
      (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat)) :=
    CategoryTheory.isIso_toSheafify _ hsheafP
  have hfg : globalFunctionsMap φ f = globalFunctionsMap φ g := by
    have hinj : Function.Injective
        (ConcreteCategory.hom ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op W'.1))) := by
      intro a b hab
      have h2 := congrArg
        (ConcreteCategory.hom (inv ((toSheafify (etaleTopology W.W.toStack.toSchPseudofunctor)
          (structurePresheaf W.W.toStack.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat)).app (op W'.1)))) hab
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, IsIso.hom_inv_id] at h2
      simpa using h2
    exact hinj hsheaf
  have hcomp : (ConcreteCategory.hom (Scheme.Γ.map u.op))
        (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) =
      (ConcreteCategory.hom (Scheme.Γ.map u.op))
        (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
    have h := congrArg (fun s : globalFunctions (W'.1.V.obj) =>
      s.1 ((W'.1.V.obj).elementsMk (op T) (x.app (op T) (𝟙 T)))) hfg
    rw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val] at h
    have h2 : φ.app (op T) (x.app (op T) (𝟙 T)) = u := by
      have h3 := congrArg (fun ψ : yoneda.obj T ⟶ yoneda.obj U.1 => ψ.app (op T) (𝟙 T)) hx
      simpa using h3
    have hstep : ∀ s : globalFunctions (yoneda.obj U.1),
        s.1 ((NatTrans.mapElements φ).obj
            ((W'.1.V.obj).elementsMk (op T) (x.app (op T) (𝟙 T)))) =
          (ConcreteCategory.hom (Scheme.Γ.map u.op))
            (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
      intro s
      show s.1 ((yoneda.obj U.1).elementsMk (op T)
          (φ.app (op T) (x.app (op T) (𝟙 T)))) = _
      rw [h2]
      conv_lhs => rw [show u = (yoneda.obj U.1).map u.op (𝟙 U.1) from by simp]
      rw [hnat s u]
    rw [hstep f, hstep g] at h
    exact h
  have hgermU : (CategoryTheory.ConcreteCategory.hom
        (U.1.presheaf.germ ⊤ (genericPoint ↥U.1) (by trivial)))
        (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) =
      (CategoryTheory.ConcreteCategory.hom
        (U.1.presheaf.germ ⊤ (genericPoint ↥U.1) (by trivial)))
        (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
    have hstalk : (CategoryTheory.ConcreteCategory.hom (u.stalkMap t₀))
          ((CategoryTheory.ConcreteCategory.hom
            (U.1.presheaf.germ ⊤ (u t₀) (by trivial)))
            (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) =
        (CategoryTheory.ConcreteCategory.hom (u.stalkMap t₀))
          ((CategoryTheory.ConcreteCategory.hom
            (U.1.presheaf.germ ⊤ (u t₀) (by trivial)))
            (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) := by
      have e1 : (CategoryTheory.ConcreteCategory.hom (u.stalkMap t₀))
            ((CategoryTheory.ConcreteCategory.hom
              (U.1.presheaf.germ ⊤ (u t₀) (by trivial)))
              (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) =
          (CategoryTheory.ConcreteCategory.hom
            (T.presheaf.germ (u ⁻¹ᵁ (⊤ : U.1.Opens)) t₀ (by trivial)))
            (u.app ⊤ (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) :=
        AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply u ⊤ t₀ (by trivial) _
      have e2 : (CategoryTheory.ConcreteCategory.hom (u.stalkMap t₀))
            ((CategoryTheory.ConcreteCategory.hom
              (U.1.presheaf.germ ⊤ (u t₀) (by trivial)))
              (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) =
          (CategoryTheory.ConcreteCategory.hom
            (T.presheaf.germ (u ⁻¹ᵁ (⊤ : U.1.Opens)) t₀ (by trivial)))
            (u.app ⊤ (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))) :=
        AlgebraicGeometry.Scheme.Hom.germ_stalkMap_apply u ⊤ t₀ (by trivial) _
      rw [e1, e2]
      have happ : ∀ a : Γ(U.1, ⊤), u.app ⊤ a =
          (CategoryTheory.ConcreteCategory.hom (Scheme.Γ.map u.op)) a := fun a => rfl
      have hcomp' : u.app ⊤ (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) =
          u.app ⊤ (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
        rw [happ (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))),
          happ (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1)))]
        exact hcomp
      exact congrArg _ hcomp'
    have hfield : IsField (U.1.presheaf.stalk (u t₀)) := by
      rw [hu]
      exact Stacks.AlgebraicGeometry.Tag01YEStalkBridge.isField_stalk_of_genericPoint _
        (IsIrreducible.isGenericPoint_genericPoint (IrreducibleSpace.isIrreducible_univ _) isClosed_univ)
    have hinj : Function.Injective (u.stalkMap t₀).hom := by
      intro a b hab
      by_contra hne
      have hne' : a - b ≠ 0 := sub_ne_zero.mpr hne
      have h1 : (u.stalkMap t₀).hom (a - b) = 0 := by simp [map_sub, hab]
      obtain ⟨c, hc⟩ := hfield.mul_inv_cancel hne'
      have h3 := congrArg (u.stalkMap t₀).hom hc
      simp [h1] at h3
    have h2 := hinj hstalk
    rw [← hu]
    exact h2
  have htop_eq : (U.1.fromSpecStalk (genericPoint ↥U.1)).appTop
        (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) =
      (U.1.fromSpecStalk (genericPoint ↥U.1)).appTop
        (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
    have key : ∀ a : Γ(U.1, ⊤), (U.1.fromSpecStalk (genericPoint ↥U.1)).appTop a =
        (Scheme.ΓSpecIso (U.1.presheaf.stalk (genericPoint ↥U.1))).inv
          ((CategoryTheory.ConcreteCategory.hom
            (U.1.presheaf.germ ⊤ (genericPoint ↥U.1) (by trivial))) a) := by
      intro a
      have h1 := Stacks.AlgebraicGeometry.appTop_fromSpecStalkOfMem_topIso_inv (⊤ : U.1.Opens) (genericPoint ↥U.1)
        (by trivial) a
      have h2 : (⊤ : U.1.Opens).fromSpecStalkOfMem (genericPoint ↥U.1) (by trivial) ≫
          (⊤ : U.1.Opens).ι = U.1.fromSpecStalk (genericPoint ↥U.1) :=
        Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
      have h3 : (⊤ : U.1.Opens).ι.appTop a = (⊤ : U.1.Opens).topIso.inv a := by
        rw [← Stacks.Smooth.map_comp_topIso_inv (⊤ : U.1.Opens)]
        simp
        rfl
      calc (U.1.fromSpecStalk (genericPoint ↥U.1)).appTop a
          = ((⊤ : U.1.Opens).fromSpecStalkOfMem (genericPoint ↥U.1) (by trivial) ≫
              (⊤ : U.1.Opens).ι).appTop a := by rw [h2]
        _ = ((⊤ : U.1.Opens).fromSpecStalkOfMem (genericPoint ↥U.1) (by trivial)).appTop
              ((⊤ : U.1.Opens).ι.appTop a) := by
            rw [Scheme.Hom.comp_appTop]; rfl
        _ = (Scheme.ΓSpecIso (U.1.presheaf.stalk (genericPoint ↥U.1))).inv
              ((CategoryTheory.ConcreteCategory.hom
                (U.1.presheaf.germ ⊤ (genericPoint ↥U.1) (by trivial))) a) := by
          rw [h3]; exact h1
    rw [key (f.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))),
      key (g.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))), hgermU]
  have hid : ∀ s : globalFunctions (yoneda.obj U.1),
      (globalFunctionsMap
          (yoneda.map (U.1.fromSpecStalk (genericPoint ↥U.1))) s).1
        ((yoneda.obj (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))).elementsMk
          (op (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))) (𝟙 _)) =
        (U.1.fromSpecStalk (genericPoint ↥U.1)).appTop
          (s.1 ((yoneda.obj U.1).elementsMk (op U.1) (𝟙 U.1))) := by
    intro s
    rw [globalFunctionsMap_apply_val]
    have hidx : (NatTrans.mapElements
          (yoneda.map (U.1.fromSpecStalk (genericPoint ↥U.1)))).obj
          ((yoneda.obj (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))).elementsMk
            (op (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))) (𝟙 _)) =
        (yoneda.obj U.1).elementsMk (op (Spec (U.1.presheaf.stalk (genericPoint ↥U.1))))
          ((yoneda.obj U.1).map (U.1.fromSpecStalk (genericPoint ↥U.1)).op (𝟙 U.1)) := by
      refine CategoryTheory.Functor.Elements.ext _ _ rfl ?_
      simp
    have h4 : s.1 ((NatTrans.mapElements
          (yoneda.map (U.1.fromSpecStalk (genericPoint ↥U.1)))).obj
          ((yoneda.obj (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))).elementsMk
            (op (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))) (𝟙 _))) =
        s.1 ((yoneda.obj U.1).elementsMk (op (Spec (U.1.presheaf.stalk (genericPoint ↥U.1))))
          ((yoneda.obj U.1).map (U.1.fromSpecStalk (genericPoint ↥U.1)).op (𝟙 U.1))) := by
      congr
    rw [h4, hnat s (U.1.fromSpecStalk (genericPoint ↥U.1))]
    rfl
  apply Subtype.ext
  funext j
  obtain ⟨x⟩ := j
  have hx2 : x = (yoneda.obj (Spec (U.1.presheaf.stalk (genericPoint ↥U.1)))).map
      (x : _ ⟶ Spec (U.1.presheaf.stalk (genericPoint ↥U.1))).op (𝟙 _) := by simp
  rw [hx2, hnat _ (x : _ ⟶ Spec (U.1.presheaf.stalk (genericPoint ↥U.1))),
    hnat _ (x : _ ⟶ Spec (U.1.presheaf.stalk (genericPoint ↥U.1))), hid f, hid g, htop_eq]

end HodgeAtoms.Stack
