module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.FunctionField
import StacksFrontier.AlgebraicGeometry.Curves.LinearSeriesGenericPoint
import StacksFrontier.AlgebraicGeometry.Smooth.CechTorsorAssembly

public section

open CategoryTheory Opposite AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Two global functions on an integral scheme that agree at the generic point are equal. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_injective.regular_germ.global_functions_eq_of_generic_point_agreement"]
theorem globalFunctions_eq_of_genericPointAgreement {U : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
    (f g : globalFunctions (yoneda.obj U))
    (h : globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U (genericPoint ↥U))) f =
      globalFunctionsMap
        (yoneda.map (Scheme.fromSpecStalk U (genericPoint ↥U))) g) :
    f = g := by
  have hnat : ∀ (s : globalFunctions (yoneda.obj U)) {T : Scheme.{u}} (t : T ⟶ U),
      s.1 ((yoneda.obj U).elementsMk (op T) ((yoneda.obj U).map t.op (𝟙 U))) =
        (ConcreteCategory.hom (Scheme.Γ.map t.op))
          (s.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) := by
    intro s T t
    have hα := s.2 (CategoryTheory.Functor.Elements.homMk
      (x := (yoneda.obj U).elementsMk (op U) (𝟙 U))
      (y := (yoneda.obj U).elementsMk (op T) ((yoneda.obj U).map t.op (𝟙 U))) t.op (by rfl))
    exact hα.symm
  have htop_eq : f.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U)) =
      g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U)) := by
    have hcomp := congrArg
      (fun s : globalFunctions (yoneda.obj (Spec (U.presheaf.stalk (genericPoint ↥U)))) =>
        s.1 ((yoneda.obj (Spec (U.presheaf.stalk (genericPoint ↥U)))).elementsMk
          (op (Spec (U.presheaf.stalk (genericPoint ↥U)))) (𝟙 _))) h
    rw [globalFunctionsMap_apply_val, globalFunctionsMap_apply_val] at hcomp
    have hidx : (NatTrans.mapElements (yoneda.map (U.fromSpecStalk (genericPoint ↥U)))).obj
          ((yoneda.obj (Spec (U.presheaf.stalk (genericPoint ↥U)))).elementsMk
            (op (Spec (U.presheaf.stalk (genericPoint ↥U))))
            (𝟙 (Spec (U.presheaf.stalk (genericPoint ↥U))))) =
        (yoneda.obj U).elementsMk (op (Spec (U.presheaf.stalk (genericPoint ↥U))))
          ((yoneda.obj U).map (U.fromSpecStalk (genericPoint ↥U)).op (𝟙 U)) := by
      refine CategoryTheory.Functor.Elements.ext _ _ rfl ?_
      simp
    have happ : (U.fromSpecStalk (genericPoint ↥U)).appTop
          (f.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) =
        (U.fromSpecStalk (genericPoint ↥U)).appTop
          (g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) := by
      have e1 : f.1 ((yoneda.obj U).elementsMk
            (op (Spec (U.presheaf.stalk (genericPoint ↥U))))
            ((yoneda.obj U).map (U.fromSpecStalk (genericPoint ↥U)).op (𝟙 U))) =
          (U.fromSpecStalk (genericPoint ↥U)).appTop
            (f.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) := hnat f _
      have e2 : g.1 ((yoneda.obj U).elementsMk
            (op (Spec (U.presheaf.stalk (genericPoint ↥U))))
            ((yoneda.obj U).map (U.fromSpecStalk (genericPoint ↥U)).op (𝟙 U))) =
          (U.fromSpecStalk (genericPoint ↥U)).appTop
            (g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) := hnat g _
      rw [← e1, ← e2]
      exact hcomp
    have hgerm : (CategoryTheory.ConcreteCategory.hom
          (U.presheaf.germ ⊤ (genericPoint ↥U) (by trivial)))
        (f.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) =
      (CategoryTheory.ConcreteCategory.hom
          (U.presheaf.germ ⊤ (genericPoint ↥U) (by trivial)))
        (g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))) := by
      have key : ∀ a : Γ(U, ⊤), (U.fromSpecStalk (genericPoint ↥U)).appTop a =
          (Scheme.ΓSpecIso (U.presheaf.stalk (genericPoint ↥U))).inv
            ((CategoryTheory.ConcreteCategory.hom
              (U.presheaf.germ ⊤ (genericPoint ↥U) (by trivial))) a) := by
        intro a
        have h1 := Stacks.AlgebraicGeometry.appTop_fromSpecStalkOfMem_topIso_inv (⊤ : U.Opens) (genericPoint ↥U)
          (by trivial) a
        have h2 : (⊤ : U.Opens).fromSpecStalkOfMem (genericPoint ↥U) (by trivial) ≫
            (⊤ : U.Opens).ι = U.fromSpecStalk (genericPoint ↥U) :=
          Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
        have h3 : (⊤ : U.Opens).ι.appTop a = (⊤ : U.Opens).topIso.inv a := by
          rw [← Stacks.Smooth.map_comp_topIso_inv (⊤ : U.Opens)]
          simp
          rfl
        calc (U.fromSpecStalk (genericPoint ↥U)).appTop a
            = ((⊤ : U.Opens).fromSpecStalkOfMem (genericPoint ↥U) (by trivial) ≫
                (⊤ : U.Opens).ι).appTop a := by rw [h2]
          _ = ((⊤ : U.Opens).fromSpecStalkOfMem (genericPoint ↥U) (by trivial)).appTop
                ((⊤ : U.Opens).ι.appTop a) := by
              rw [Scheme.Hom.comp_appTop]; rfl
          _ = (Scheme.ΓSpecIso (U.presheaf.stalk (genericPoint ↥U))).inv
                ((CategoryTheory.ConcreteCategory.hom
                  (U.presheaf.germ ⊤ (genericPoint ↥U) (by trivial))) a) := by
              rw [h3]; exact h1
      rw [key (f.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U))),
        key (g.1 ((yoneda.obj U).elementsMk (op U) (𝟙 U)))] at happ
      have happ2 := congrArg (CategoryTheory.ConcreteCategory.hom
        (Scheme.ΓSpecIso (U.presheaf.stalk (genericPoint ↥U))).hom) happ
      simpa using happ2
    exact germ_injective_of_isIntegral U (genericPoint ↥U) (by trivial) hgerm
  apply Subtype.ext
  funext j
  obtain ⟨x⟩ := j
  have hx : x = (yoneda.obj U).map (x : _ ⟶ U).op (𝟙 U) := by simp
  rw [hx, hnat f (x : _ ⟶ U), hnat g (x : _ ⟶ U), htop_eq]

end HodgeAtoms.Stack
