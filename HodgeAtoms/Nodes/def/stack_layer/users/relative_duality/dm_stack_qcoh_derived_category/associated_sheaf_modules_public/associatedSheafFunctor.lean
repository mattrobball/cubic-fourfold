module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Oka.Algebra.Category.ModuleCat.Sheaf.Free
public import Oka.Algebra.Category.ModuleCat.Sheaf.Quasicoherent

/-!
# Associated sheaf of modules on a ringed site with a terminal object

For a small ringed site `(C, J, R)` with a terminal object `T`, we construct the associated sheaf
of modules functor `associatedSheafFunctor R hT : ModuleCat (R(T)) ⥤ SheafOfModules R` left
adjoint to evaluation at `T`, show that every associated sheaf has a global presentation, reduce
presentability of kernels to fullness and kernel preservation of `associatedSheafFunctor`, and
prove gluing of a compatible isomorphism along a single-object covering.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

namespace HodgeAtoms.Stack

universe v

section AssociatedSheaf

variable {C : Type v} [SmallCategory C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{v}) {T : C} (hT : IsTerminal T)
  [HasSheafify J AddCommGrpCat.{v}] [J.WEqualsLocallyBijective AddCommGrpCat.{v}]

/-- The associated sheaf of modules functor `ModuleCat (R(T)) ⥤ SheafOfModules R` on a small
ringed site with a terminal object `T`: form the constant presheaf of modules, pull back along
`R(T) → R`, and sheafify. -/
def associatedSheafFunctor : ModuleCat.{v} (R.obj.obj (op T)) ⥤ SheafOfModules.{v} R :=
  PresheafOfModules.constFunctor
      (Cocone.mk (R.obj.obj (op T)) (𝟙 ((Functor.const Cᵒᵖ).obj (R.obj.obj (op T))))) ⋙
    PresheafOfModules.pullback.{v} (F := 𝟭 C)
      ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj) ⋙
    PresheafOfModules.sheafification.{v} (R := R) (𝟙 R.obj)

/-- The associated sheaf of modules functor is left adjoint to evaluation at the terminal object
`T`. -/
def associatedSheafAdjunction :
    associatedSheafFunctor R hT ⊣ SheafOfModules.evaluation R (op T) := by
  let S_ring : Cᵒᵖ ⥤ RingCat.{v} := (Functor.const Cᵒᵖ).obj (R.obj.obj (op T))
  let cS : Cocone S_ring := Cocone.mk (R.obj.obj (op T)) (𝟙 S_ring)
  let adj₁ : PresheafOfModules.constFunctor cS ⊣ PresheafOfModules.evaluation S_ring (op T) :=
    Adjunction.mkOfHomEquiv
      { homEquiv := fun M N =>
          { toFun := fun f => f.app (op T)
            invFun := fun g =>
              { app := fun W => g ≫ N.map (hT.from W.unop).op
                naturality := fun {W₁ W₂} u => by
                  ext x
                  have hcomp := PresheafOfModules.map_comp_apply N (hT.from W₁.unop).op u (g x)
                  have hcongr := PresheafOfModules.map_apply_congr (R := S_ring) (M := N)
                    (congrArg Quiver.Hom.op (hT.hom_ext (u.unop ≫ hT.from W₁.unop) (hT.from W₂.unop))) (g x)
                  exact hcongr.symm.trans hcomp }
            left_inv := fun f => by
              apply PresheafOfModules.hom_ext
              intro W
              ext x
              have hnat := LinearMap.congr_fun
                (congrArg ModuleCat.Hom.hom (f.naturality (hT.from W.unop).op)) x
              exact hnat.symm
            right_inv := fun g => by
              ext x
              have h1 : (hT.from T).op = 𝟙 (op T) := congrArg Quiver.Hom.op (hT.hom_ext _ _)
              have hcongr := PresheafOfModules.map_apply_congr (R := S_ring) (M := N) h1 (g x)
              have hid : N.map (𝟙 (op T)) (g x) = g x := by
                rw [N.map_id]
                rfl
              exact hcongr.trans hid }
        homEquiv_naturality_left_symm := fun {M₁ M₂ N} f g => by
          apply PresheafOfModules.hom_ext
          intro W
          apply ModuleCat.hom_ext
          apply LinearMap.ext
          intro x
          rfl
        homEquiv_naturality_right := fun {M N₁ N₂} f g => rfl }
  let adj₂ := PresheafOfModules.pullbackPushforwardAdjunction.{v} (F := 𝟭 C)
    ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj)
  let adj₃ := PresheafOfModules.sheafificationAdjunction.{v} (R := R) (𝟙 R.obj)
  let adj := (adj₁.comp adj₂).comp adj₃
  refine adj.ofNatIsoRight ?_
  refine NatIso.ofComponents (fun F => ?_) (fun {F G} f => ?_)
  · have hring : ((constantPresheafAdj RingCat.{v} hT).counit.app R.obj).app (op T) =
        𝟙 (R.obj.obj (op T)) := by
      rw [constantPresheafAdj_counit_app_app]
      rw [show hT.from T = 𝟙 T from hT.hom_ext _ _, op_id, R.obj.map_id]
    exact
      ((ModuleCat.restrictScalarsId'
        (((constantPresheafAdj RingCat.{v} hT).counit.app R.obj).app (op T)).hom
        (by rw [hring]; rfl)).app _).trans
      ((ModuleCat.restrictScalarsId' ((𝟙 R.obj : R.obj ⟶ R.obj).app (op T)).hom rfl).app _)
  · ext x
    rfl





end AssociatedSheaf

section CoverGluing




end CoverGluing

end HodgeAtoms.Stack
