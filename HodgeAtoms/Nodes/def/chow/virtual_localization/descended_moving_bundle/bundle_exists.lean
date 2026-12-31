module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_dual
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.differential
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.lin_transport
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.product_finite_type
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_filtered.split_torus_power_isogeny

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2
local notation "Pt[" k "]" => Spec (CommRingCat.of k)
local notation "Triv[" T ", " F "]" => trivialCoherentAction (yonedaGrp.obj T) (F).val

/-- The points of a split torus commute. -/
private theorem splitTorusOver_points_comm {S : Scheme.{u}} (r : ℕ) (U : Over S)
    (a b : (yonedaGrp.obj (splitTorusOver S (ULift.{u} (Fin r)))).obj (op U)) : a * b = b * a := by
  have : IsCommMonObj (splitTorusOver S (ULift.{u} (Fin r))).X :=
    IsSplitTorusOver.isCommMonObj ⟨_, inferInstance, ⟨Iso.refl _⟩⟩
  let := Hom.commGroup (G := (splitTorusOver S (ULift.{u} (Fin r))).X) (X := U)
  exact mul_comm (G := U ⟶ (splitTorusOver S (ULift.{u} (Fin r))).X) a b

/-- A finite locally free module on `F` with a linearization for the trivial action of the
one-dimensional split torus is the pullback of the dual of a finite locally free module on the
quotient stack, and the linearization is the one given by the labelled cell of the quotient. -/
theorem exists_descendedBundle_of_linearization {k : Type u} [Field k]
    (F : FppfSliceStack Pt[k]) (hF : IsSeparatedDMFiniteType (OnBase F))
    (M : DifferentialStackModules (OnBase F).X)
    (hM : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M)
    (L : DmStackModuleLinearization Pt[k] (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X hF.1 (trivialDmStackGroupAction (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) F)
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1) M) :
    ∃ (N : StackFiniteLocallyFreeModule (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).X)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F Triv[(TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))), F]).left
          (stackFiniteLocallyFree_dual N))) ≅ M),
      IsLabelledQuotientModuleLinearization (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) hF.1
        (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1)
        (stackFiniteLocallyFree_dual N) M ε L.lin := by
  refine (stackActionQuotientLabelledCell_exists (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
    (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (splitTorusOverSpecIso k (ULift.{u} (Fin 1)))
    _ _ rfl rfl).elim fun w => ?_
  refine (groupSchemeActionProduct_finiteType (splitTorusOver Pt[k] (ULift.{u} (Fin 1))).X (OnBase F) hF).elim
    fun b hb => ?_
  refine (exists_labelledDescent (TauCeti.SplitTorus.groupScheme k (ULift.{u} (Fin 1))) F
    (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (splitTorusOverSpecIso k (ULift.{u} (Fin 1))) w
    (splitTorus_labelledCell_cartesian F _ _ w) (splitTorusOver_points_comm 1) hF.1
    (groupSchemeActionProduct_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    (groupSchemeActionTriple_isDeligneMumford (splitTorusOver Pt[k] (ULift.{u} (Fin 1))) (OnBase F) hF.1)
    hF.2.2 b hb (stackActionQuotientAtlasMap_fppf_cover F _) M hM L).elim fun B hB => ?_
  refine hB.elim fun ε hε => ?_
  exact ⟨stackFiniteLocallyFree_dual B, _,
    isLabelledQuotientModuleLinearization_dual_dual _ F _ _ hF.1 _ B M ε L.lin hε⟩

end HodgeAtoms
