module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.weightSubbundleComplex
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.bundle_splitting
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projector_comp
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.derived_sheaf_modules_coproducts_idempotent_complete
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.weight_zero.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

variable {S : Scheme.{u}} {r : ℕ}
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

/-- For two equivariant bundle presentations of one object with one descent datum, the complexes
of weight subbundles of a given character are isomorphic in the derived category. -/
theorem weightSubbundleComplex_derivedIso
    (V V' : EquivariantVectorBundlePresentation hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) :
    Nonempty (DerivedCategory.Q.obj (V.weightSubbundleComplex χ) ≅
      DerivedCategory.Q.obj (V'.weightSubbundleComplex χ)) := by
  classical
  have : IsIdempotentComplete (DerivedCategory.{u + 1} (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)) :=
    (derivedSheafModules_hasCoproducts_and_isIdempotentComplete
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X.toSchPseudofunctor))).2
  obtain ⟨L, i, p, hi, hp⟩ := IsIdempotentComplete.idempotents_split K
    (derivedWeightProjector r Y hY K desc χ)
    ((derivedWeightProjector_comp r Y hY desc χ χ).trans (ite_eq_left rfl))
  obtain ⟨a, -⟩ := V.exists_weightSubbundleIso χ L i p hi hp
  obtain ⟨b, -⟩ := V'.exists_weightSubbundleIso χ L i p hi hp
  exact ⟨a ≪≫ b.symm⟩

/-- A weight subbundle complex vanishes in every degree where the presentation vanishes. -/
theorem weightSubbundleComplex_isZero
    (V : EquivariantVectorBundlePresentation hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      K desc)
    (χ : TauCeti.SplitTorus.characterGroup (Fin r)) (l : ℤ)
    (h : Limits.IsZero (V.complex.X l)) : Limits.IsZero ((V.weightSubbundleComplex χ).X l) :=
  moduleWeightSubsheaf_isZero_of_projector_eq_zero r Y hY (V.complex.X l) (V.quasicoherent l)
    (V.lin l) χ (h.eq_of_src _ _)

end HodgeAtoms
