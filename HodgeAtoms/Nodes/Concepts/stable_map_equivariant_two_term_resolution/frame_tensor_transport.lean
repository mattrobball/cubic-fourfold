module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_coordinate_data
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.associated_local_data
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits

public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.frame_cartesian
import Mathlib.Tactic.Choose

public noncomputable section
open CategoryTheory.Limits CategoryTheory.MonoidalCategory
open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans TensorProduct
namespace HodgeAtoms

/-- A morphism of modules commutes with classifying transport when its pullbacks intertwine the induced maps for every cell between classifying maps. -/
def FrameTransportMorphism {X : StackInGroupoids.{0}} {B : SchPseudofunctor.{0}}
    {hX : IsDeligneMumford X} {z : X.toSchPseudofunctor ⟶ B}
    {F G : DifferentialStackModules X}
    (c : FrameCartesianTransport hX z F) (d : FrameCartesianTransport hX z G) (u : F ⟶ G) : Prop :=
  ∀ {Y : StackInGroupoids.{0}} (hY : IsDeligneMumford Y) (i j : StackInGroupoids.Hom Y X)
    (α : Quiver.Hom (V := Y.toSchPseudofunctor ⟶ B) (i.vcomp z) (j.vcomp z)),
    (dmModulePullback j hX hY).map u ≫ d.map hY i j α =
      c.map hY i j α ≫ (dmModulePullback i hX hY).map u

set_option backward.isDefEq.respectTransparency false in
/-- Classifying transport natural in vector spaces and preserving the coaction yields linearizations compatible with the tensor functor and its coaction. -/
theorem frameTransportTensorLinearization
    {M : StackOver (Spec (CommRingCat.of ℂ))} (hM : IsDeligneMumford M.X)
    {T : Over (Spec (CommRingCat.of ℂ))} [GrpObj T]
    (a : DmStackGroupAction (G := T) M.X M.toBase)
    (hG : IsDeligneMumford (groupSchemeActionProduct T M).X)
    (ht : IsDeligneMumford (tripDom (G := T) M.toBase))
    {p : SmoothAtlas M.X.toSchPseudofunctor}
    (fr : EquivariantFrameClassifyingMap (M := M) a p)
    {H : Type} [AddCommGroup H] [Module ℂ H]
    (N : ModuleCat.{0} ℂ ⥤ DifferentialStackModules M.X)
    (δ : N ⟶ tensorRight (ModuleCat.of ℂ H) ⋙ N)
    (c : ∀ Z, FrameCartesianTransport hM fr.g.left (N.obj Z))
    (hn : ∀ {Z Z'} (g : Z ⟶ Z'), FrameTransportMorphism (c Z) (c Z') (N.map g))
    (hd : ∀ Z, FrameTransportMorphism (c Z) (c ((tensorRight (ModuleCat.of ℂ H)).obj Z))
      (δ.app Z)) :
    ∃ (lin : ∀ Z, DmStackModuleLinearization (Spec (CommRingCat.of ℂ)) T hM a hG ht (N.obj Z)),
    (∀ {Z Z'} (g : Z ⟶ Z'),
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (N.map g) ≫
      (lin Z').lin.hom = (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (N.map g)) ∧
    (∀ Z,
    (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map (δ.app Z) ≫
      (lin ((tensorRight (ModuleCat.of ℂ H)).obj Z)).lin.hom =
      (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map (δ.app Z)) := by
  choose lin hl using fun Z => frameTransportLinearization hM a hG ht fr (c Z)
  have comm (Z W : ModuleCat.{0} ℂ) (f : N.obj Z ⟶ N.obj W)
      (hf : FrameTransportMorphism (c Z) (c W) f) :
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor T M) hM hG).map f ≫
        (lin W).lin.hom = (lin Z).lin.hom ≫ (dmModulePullback a.smul hM hG).map f := by
    rw [hl W,hl Z]
    exact hf hG a.smul (groupSchemeActionProjectionPseudofunctor T M) fr.lin.inv
  exact ⟨lin,fun {Z W} g => comm Z W (N.map g) (hn g),
    fun Z => comm Z ((tensorRight (ModuleCat.of ℂ H)).obj Z) (δ.app Z) (hd Z)⟩

end HodgeAtoms
