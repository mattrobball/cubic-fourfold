module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api

import all HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- Unfolding equation for `derivedWeightProjector`: it is the composite of the derived
coaction, the derived projection-formula isomorphism, the `χ`-coordinate projection of the group
algebra, and the right unitor. -/
theorem derivedWeightProjector_def {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    derivedWeightProjector r Y hY K desc χ =
      (let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
       let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
       derivedWeightCoaction r Y hY K desc ≫
         (splitTorusDerivedProjectionIso r Y' hY K desc.quasicoherent).hom ≫
         (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules YOver.X) 0).map
           (groupAlgebraCoordProj YOver.X r χ) ≫
           (HodgeAtoms.Stack.etaleDerivedTensorUnitIso YOver.X).inv)) ≫
         (ρ_ K).hom) := by
  dsimp only [derivedWeightProjector]

/-- Unfolding equation for `derivedWeightCoaction`: it is the adjoint, under the derived
pullback/direct-image adjunction of the split torus projection, of the descent automorphism
obtained from the descent isomorphism and the identification of the action map with the
projection. -/
theorem derivedWeightCoaction_def {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    derivedWeightCoaction r Y hY K desc =
      (let T := splitTorusOver S (ULift.{u} (Fin r))
       let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
       let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
       let hTY := private_decl% (groupSchemeActionProduct_isDeligneMumford T Y' hY)
       let p := groupSchemeActionProjectionPseudofunctor T.X Y'
       let φp := inducedEtaleRingedToposMorphism p hY hTY
       let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
       let RTY := structureSheafCommRing (groupSchemeActionProduct T.X Y').X.toSchPseudofunctor
       let adj := (Sheaf.derivedPullbackDirectImageAdjunction RY RTY φp).derivedAdj
       adj.homEquiv K ((dmStackDerivedPullback p hY hTY).obj K)
         (trivialActionDescentAut r Y hY K desc).hom) := by
  dsimp only [derivedWeightCoaction]

/-- Unfolding equation for `trivialActionDescentAut`: it is the descent isomorphism composed
with the comparison of the action pullback with the projection pullback. -/
theorem trivialActionDescentAut_def {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X))
    (desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S) (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    trivialActionDescentAut r Y hY K desc =
      (let T := splitTorusOver S (ULift.{u} (Fin r))
       let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
       let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
       let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
       let p := groupSchemeActionProjectionPseudofunctor T.X Y'
       desc.descentIso ≪≫
         dmStackDerivedPullbackEqualityAppIso (trivialDmStackGroupAction T Y).smul p
           (trivialDmStackGroupAction_smul_eq_proj T Y) hY hTY K) := by
  dsimp only [trivialActionDescentAut]

end HodgeAtoms
