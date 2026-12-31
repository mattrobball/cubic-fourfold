module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.EquivariantVectorBundlePresentation
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.moduleWeightSubsheafMap_comp

@[expose] public noncomputable section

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








/-- Let `T` be the rank-`r` split torus over `S`, acting trivially on the Deligne–Mumford
stack `Y`. Given an equivariant vector bundle presentation `V` of an object `K` with descent
data for this action, and a character `χ` of `T`, this is the cochain complex whose terms are
the `χ`-weight subsheaves of the terms of `V`, with the induced differentials. -/
def EquivariantVectorBundlePresentation.weightSubbundleComplex {S : Scheme.{u}} {r : ℕ}
    {Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    {desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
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
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))}
    (V : EquivariantVectorBundlePresentation hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    CochainComplex
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) ℤ :=
  CochainComplex.of
    (fun n => moduleWeightSubsheaf r Y hY (V.complex.X n) (V.quasicoherent n) (V.lin n) χ)
    (fun n => moduleWeightSubsheafMap r Y hY (V.quasicoherent n) (V.quasicoherent (n + 1))
      (V.lin n) (V.lin (n + 1)) (V.complex.d n (n + 1)) χ)
    (fun n => by
      apply (cancel_mono (Limits.image.ι
        (moduleWeightProjector r Y hY (V.complex.X (n + 1 + 1))
          (V.quasicoherent (n + 1 + 1)) (V.lin (n + 1 + 1)) χ))).1
      rw [Category.assoc, moduleWeightSubsheafMap_comp_ι r Y hY _ _ _ _ _ (V.diff_equivariant (n + 1)),
        ← Category.assoc, moduleWeightSubsheafMap_comp_ι r Y hY _ _ _ _ _ (V.diff_equivariant n),
        Category.assoc, V.complex.d_comp_d, comp_zero, zero_comp])

/-- Let `T` be the rank-`r` split torus over `S`, acting trivially on the Deligne–Mumford
stack `Y`. Given an equivariant vector bundle presentation `V` with descent data for this
action, and a character `χ` of `T`, this is the map of cochain complexes from the weight-`χ`
subbundle complex to `V`, given in each degree by the canonical image inclusion. -/
def EquivariantVectorBundlePresentation.weightSubbundleInclusion {S : Scheme.{u}} {r : ℕ}
    {Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S)}
    {hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X}
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    {desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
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
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))}
    (V : EquivariantVectorBundlePresentation hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    V.weightSubbundleComplex χ ⟶ V.complex where
  f n := Limits.image.ι
    (moduleWeightProjector r Y hY (V.complex.X n) (V.quasicoherent n) (V.lin n) χ)
  comm' i j hij := by
    have hj : j = i + 1 := by
      change i + 1 = j at hij
      exact hij.symm
    subst hj
    dsimp only [EquivariantVectorBundlePresentation.weightSubbundleComplex]
    rw [CochainComplex.of_d]
    exact (moduleWeightSubsheafMap_comp_ι r Y hY
      (V.quasicoherent i) (V.quasicoherent (i + 1))
      (V.lin i) (V.lin (i + 1)) (V.complex.d i (i + 1))
      (V.diff_equivariant i) χ).symm



end HodgeAtoms
