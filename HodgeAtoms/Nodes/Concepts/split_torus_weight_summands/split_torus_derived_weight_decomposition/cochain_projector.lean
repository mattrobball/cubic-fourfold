module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.cochain_trivial_action
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.compatible_transfer
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.module_endomorphism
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

/-- A compatible presentation intertwines the degreewise and derived weight projectors. -/
theorem cochain_derivedWeightProjector_eq {S : Scheme.{u}} (r : ℕ)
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
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase)))
    (C : CochainComplex (DifferentialStackModules
      (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ)
    (lin : ∀ n : ℤ, DmStackModuleLinearization S
      (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (C.X n))
    (diff_eq : ∀ n : ℤ,
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor
          (splitTorusOver S (ULift.{u} (Fin r))).X
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
          ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
           (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map
          (C.d n (n + 1)) ≫ (lin (n + 1)).lin.hom =
        (lin n).lin.hom ≫
          (dmModulePullback (trivialDmStackGroupAction
            (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY
            (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
              ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
               (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)).map
            (C.d n (n + 1)))
    (iso : DerivedCategory.Q.obj C ≅ K)
    (hCompat : CochainPresentationCompatSquare (K := K) (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (toBase := (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase) hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      desc C lin diff_eq iso)
    (hQc : ∀ n : ℤ, SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor)) (C.X n))
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (e : C ⟶ C)
    (he : ∀ n, e.f n = moduleWeightProjector r Y hY (C.X n) (hQc n) (lin n) χ) :
    DerivedCategory.Q.map e ≫ iso.hom = iso.hom ≫ derivedWeightProjector r Y hY K desc χ := by
  classical
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let Z₀ := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Z : StackOver S := ⟨Z₀.X, Z₀.toBase⟩
  let hT := groupSchemeActionTriple_isDeligneMumford T Z hY
  have ht := splitTorus_cochain_transfer_of_compat r Z hY hT
    (trivialDmStackGroupAction T Y) (trivialDmStackGroupAction_smul_eq_proj T Y)
    K desc C lin diff_eq iso hCompat hQc χ e
    (fun n => (he n).trans (moduleWeightProjector_eq_of_endomorphism r Y hY (C.X n)
      (hQc n) (lin n) χ _ rfl))
  rw [derivedWeightProjector_def r Y hY K desc χ, derivedWeightCoaction_def r Y hY K desc,
    trivialActionDescentAut_def r Y hY K desc]
  exact ht

end HodgeAtoms
