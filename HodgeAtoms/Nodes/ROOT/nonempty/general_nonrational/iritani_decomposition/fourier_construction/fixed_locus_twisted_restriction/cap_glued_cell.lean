module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.nocut_cell
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public section

set_option autoImplicit false
set_option cleanup.letToHave false

open CategoryTheory CategoryTheory.Sheaf
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

namespace HodgeAtoms.Stack


local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g
set_option quotPrecheck false
open CategoryTheory.Limits
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "base" => Spec (CommRingCat.of ℂ)

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
attribute [local instance] degreeStableMapProperty_isClosed
local notation "MX(" Y "," k "," degA ")" =>
    (
      ⟨(degreeStableMapProperty Y k degA).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA⟩ : FppfSliceStack base)


open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

local notation "ic(" T "," F "," X "," A "," inc ")" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A inc


open scoped MonObj
attribute [local instance] instModObjOverSchemeSpecOfMkId_hodgeAtoms
local notation "T₁" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))
local notation "cmp" => @CategoryStruct.comp (Over (schemeStack base)) inferInstance _ _ _

/-- Paste the component square and the ordered gluing map on the degree slice. -/
theorem bigJFixed_cap_glued_cell (Y : SmoothProjectiveComplexVariety)
    (hTor : IsSplitTorusOver T₁) [ModObj (T₁).X Y.over] (k : ℕ) (degA : H₂(Y)) :
    let U := stableMapEquivariantChowStack Y T₁ hTor k degA (𝟙 T₁)
    ∀ {D : StackOver base} (ev : StackOver.Hom D U.toStackOver)
      {c : ConnectedComponents (StackPoints D.X)} (I : FixedComponentLocalizationInclusion U ev c)
      {Q : StackOver base} (w : StackOver.Hom Q (OnBase I.stack))
      {X : FppfSliceStack base} (inc : StackOver.Hom Q (OnBase X))
      (ψ : StackOver.Hom (OnBase X) D)
      (gl : X.val ⟶ (degreeStableMapProperty Y k degA).fullsubcategory)
      (sq : Cell(Q.X,D.X; w.left.vcomp I.component.left, inc.left.vcomp ψ.left))
      (cmpGl : Cell((OnBase X).X,U.toStackOver.X; ψ.left.vcomp ev.left,
        (StackOver.ofSliceMap X.property.1 U.stack.property.1 X.property.2 U.stack.property.2 gl).left)),
    let i₀ := ic(T₁,I.stack,MX(Y,k,degA),U.action,I.equivariant).left
    let x : StackOver.Hom Q M(Y,k,degA) := cmp inc
      (StackOver.ofSliceMap X.property.1 (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k degA)
        X.property.2 (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k degA) gl)
    Nonempty Cell(Q.X,M(Y,k,degA).X; w.left.vcomp i₀, x.left) := by
  intro U D ev c I Q w X inc ψ gl sq cmpGl i₀ x
  exact ⟨(bigJFixed_nocut_cell Y hTor k degA ev I w).some ≪≫
    (Bicategory.associator (B := SchPseudofunctor.{0}) w.left I.component.left ev.left).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) sq ev.left ≪≫
    Bicategory.associator (B := SchPseudofunctor.{0}) inc.left ψ.left ev.left ≪≫
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) inc.left cmpGl⟩

end HodgeAtoms.Stack
