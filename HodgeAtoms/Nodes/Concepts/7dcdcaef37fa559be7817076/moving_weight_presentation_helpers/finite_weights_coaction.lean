module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_fixed_diagram
public import HodgeAtoms.Nodes.«def».chow.stack_points
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs

import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.GeneratingSections
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ULiftUnit

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2

/-- On any finite family of affine étale charts, the weight projectors of a linearized module
agree with the weight projections of chartwise comodule structures. -/
theorem exists_chart_comodule_and_projector
    {k : Type u} [Field k] {r : ℕ} {F : FppfSliceStack (Spec (CommRingCat.of k))}
    (hF : IsSeparatedDMFiniteType (OnBase F))
    (H : DifferentialStackModules (OnBase F).X)
    (hH : (SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor))) H)
    (lin : DmStackModuleLinearization (Spec (CommRingCat.of k))
      (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))).X hF.1
      (trivialDmStackGroupAction (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) F)
      (groupSchemeActionProduct_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford
        (splitTorusOver (Spec (CommRingCat.of k)) (ULift.{u} (Fin r))) (OnBase F) hF.1)
      H)
    (m : ℕ) (C : Fin m → AffineEtaleChart (OnBase F).X) :
    ∃ (coact : ∀ k : Fin m,
        letI : Module (C k).A (H.val.obj (op (C k).object)) :=
          Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
        TauCeti.Comodule (C k).A
          (MonoidAlgebra (C k).A (TauCeti.SplitTorus.characterGroup (Fin r)))
          (H.val.obj (op (C k).object))),
      ∀ (k : Fin m) (χ : TauCeti.SplitTorus.characterGroup (Fin r))
        (s : H.val.obj (op (C k).object)),
        letI : Module (C k).A (H.val.obj (op (C k).object)) :=
          Module.compHom (H.val.obj (op (C k).object)) (C k).ringHom
        letI : TauCeti.Comodule (C k).A
            (MonoidAlgebra (C k).A (TauCeti.SplitTorus.characterGroup (Fin r)))
            (H.val.obj (op (C k).object)) := coact k
        ((moduleWeightProjector r F hF.1 H hH lin χ).val.app (op (C k).object)) s =
          TauCeti.Comodule.weightProj (C k).A
            (TauCeti.SplitTorus.characterGroup (Fin r))
            (H.val.obj (op (C k).object)) (Multiplicative.ofAdd χ) s := by
  classical
  obtain ⟨coact, hproj⟩ :=
    moduleWeightChartCompat_exists_comodule r F hF.1
      (splitTorus_moduleWeightProjectors r F hF.1).2.2.2.2.2.2 H hH lin
  exact ⟨fun k => coact (C k), fun k χ s => hproj (C k) χ s⟩

end HodgeAtoms
