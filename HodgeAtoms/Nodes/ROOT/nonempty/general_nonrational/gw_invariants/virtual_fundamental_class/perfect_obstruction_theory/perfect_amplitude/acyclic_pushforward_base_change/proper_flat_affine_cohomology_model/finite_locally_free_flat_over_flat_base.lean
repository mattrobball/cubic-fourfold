module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Modules.BaseStalk
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.Modules.Dual
import HodgeAtoms.Nodes.«def».SchemeModuleStalkFlatOfFlat
import Mathlib.CategoryTheory.Sites.Spaces
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Hironaka.Scheme.Smooth.LocalBlowUp

public section

set_option backward.isDefEq.respectTransparency false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed TopologicalSpace

namespace HodgeAtoms

universe u

/-- A finite locally free module on a flat morphism is flat over the base, checked on affine
charts of the base. -/
@[blueprint "finite_locally_free_flat_over_flat_base"]
theorem finiteLocallyFreeFlatOverFlatBase {C S : Scheme.{u}} (π : C ⟶ S) [AlgebraicGeometry.Flat π]
    (E : C.Modules) (hE : Scheme.Modules.isFiniteLocallyFree C E) :
    ∀ (V : S.Opens) (hV : IsAffineOpen V),
      letI : (pullback hV.fromSpec π).Over (Spec (.of Γ(S, V))) :=
        ⟨pullback.fst hV.fromSpec π⟩
      ∀ (x : ↥(pullback hV.fromSpec π)),
        letI : Module (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).presheaf.stalk x) :=
            ((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).stalkBaseModule x
              (Γ(S, V))
        Module.Flat (Γ(S, V))
          (((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).presheaf.stalk x) := by
  intro V hV
  letI : (pullback hV.fromSpec π).Over (Spec (.of Γ(S, V))) :=
    ⟨pullback.fst hV.fromSpec π⟩
  intro x
  letI : Module (Γ(S, V))
      (((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).presheaf.stalk x) :=
    ((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).stalkBaseModule x
      (Γ(S, V))
  haveI : Module.Flat (Γ(S, V))
      ↑((pullback hV.fromSpec π).presheaf.stalk x) := by
    letI : AlgebraicGeometry.Flat ((pullback hV.fromSpec π).fromSpecStalk x) :=
      AlgebraicGeometry.flat_fromSpecStalk x
    letI : AlgebraicGeometry.Flat (pullback.fst hV.fromSpec π) := inferInstance
    letI : AlgebraicGeometry.Flat
        ((pullback hV.fromSpec π) ↘ Spec (.of Γ(S, V))) := by
      change AlgebraicGeometry.Flat (pullback.fst hV.fromSpec π)
      infer_instance
    have hcomp : AlgebraicGeometry.Flat
        ((pullback hV.fromSpec π).fromSpecStalk x ≫
          ((pullback hV.fromSpec π) ↘ Spec (.of Γ(S, V)))) := by
      infer_instance
    have hspec : AlgebraicGeometry.Flat (Spec.map (CommRingCat.ofHom
        (algebraMap (Γ(S, V)) ((pullback hV.fromSpec π).presheaf.stalk x)))) := by
      rw [← AlgebraicGeometry.Scheme.fromSpecStalk_comp_over (k := Γ(S, V))]
      exact hcomp
    have hmap := (AlgebraicGeometry.Flat.SpecMap_iff).mp hspec
    change (algebraMap (Γ(S, V))
      ((pullback hV.fromSpec π).presheaf.stalk x)).Flat at hmap
    exact (RingHom.flat_algebraMap_iff).mp hmap
  haveI : Module.Flat
      ↑((pullback hV.fromSpec π).presheaf.stalk x)
      (((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).presheaf.stalk x) := by
    let X := pullback hV.fromSpec π
    let M := (Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E
    have hM : Scheme.Modules.isFiniteLocallyFree X M := by
      letI : E.IsLocallyFree := hE.1
      letI : E.IsFinitePresentation := hE.2
      exact ⟨Scheme.Modules.isLocallyFree_pullback (pullback.snd hV.fromSpec π) E,
        Scheme.Modules.isFinitePresentation_pullback (pullback.snd hV.fromSpec π) E⟩
    have hflat : _root_.Flat.{u} X.sheaf M := by
      letI := hM.1
      letI := hM.2
      letI : Closed M := (Scheme.Modules.instMonoidalClosed X).closed M
      let D : X.Modules := (ihom M).obj (𝟙_ X.Modules)
      letI : ExactPairing D M := TauCeti.exactPairingOfIsIsoDualTensorIhom (Y := M)
      letI : ExactPairing M D := BraidedCategory.exactPairing_swap D M
      letI : (tensorLeft M).IsRightAdjoint := (tensorLeftAdjunction M D).isRightAdjoint
      exact (exactFunctor_iff (C := X.Modules) (D := X.Modules) (tensorLeft M)).2
        ⟨inferInstance, inferInstance⟩
    exact AlgebraicGeometry.Scheme.Modules.schemeModuleStalkFlatOfFlat M hflat x
  exact Module.Flat.trans (Γ(S, V))
    (↑((pullback hV.fromSpec π).presheaf.stalk x))
    (((Scheme.Modules.pullback (pullback.snd hV.fromSpec π)).obj E).presheaf.stalk x)

end HodgeAtoms
