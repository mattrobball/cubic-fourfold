module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_bundle_resolution
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.is_labelled_quotient_module_linearization
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent_public.groupSchemeActionTriple_isDeligneMumford
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.cell_cartesian
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.labelled_descent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.product_finite_type
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.quotient_cover
import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_action_quotient_labelled_cell

/-! # Descent of a split torus linearization through the trivial quotient -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "OnBase" X:max => StackOver.ofSlice (X).val (X).property.1 (X).property.2

/-- A linearized finite locally free module for the trivial action of the split torus descends to
a bundle on the quotient which induces its linearization. -/
@[blueprint "HodgeAtoms.exists_labelledCarrier_splitTorus"]
theorem exists_labelledCarrier_splitTorus {k : Type} [Field k]
    (F : FppfSliceStack (Spec (CommRingCat.of k)))
    (T : Grp (Over (Spec (CommRingCat.of k))))
    (e : T ≅ TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1)))
    (comm : ∀ (U : Over (Spec (CommRingCat.of k))) (a b : (yonedaGrp.obj T).obj (op U)),
      a * b = b * a)
    [IsSeparated T.X.hom] [LocallyOfFiniteType T.X.hom] [QuasiCompact T.X.hom]
    (h : IsSeparatedDMFiniteType (OnBase F))
    (M : DifferentialStackModules (OnBase F).X)
    (hM : SheafOfModules.isFiniteLocallyFree (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing (OnBase F).X.toSchPseudofunctor)) M)
    (L : DmStackModuleLinearization (Spec (CommRingCat.of k))
      T.X h.1
      (trivialDmStackGroupAction T F)
      (groupSchemeActionProduct_isDeligneMumford
        T (OnBase F) h.1)
      (groupSchemeActionTriple_isDeligneMumford
        T (OnBase F) h.1) M) :
    ∃ (B : StackFiniteLocallyFreeModule
        (stackActionQuotient (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
          (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))))
            F.val)).X)
      (ε : (SheafOfModules.restrictScalars (structureSheafComparison (OnBase F).X).hom).obj
        (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback
          (stackActionQuotientAtlasMap (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
            (trivialCoherentAction (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))))
              F.val)).left B)) ≅ M),
      IsLabelledQuotientModuleLinearization (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F
        T
        e h.1
        (groupSchemeActionProduct_isDeligneMumford
          T (OnBase F) h.1) B M ε L.lin := by
  -- `.elim`, not `obtain`: destructuring the witness this way is very slow here.
  refine (stackActionQuotientLabelledCell_exists (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e
    (groupSchemeActionProjectionPseudofunctor T.X (OnBase F))
    (trivialDmStackGroupAction T F).smul rfl rfl).elim fun w => ?_
  refine (groupSchemeActionProduct_finiteType T.X (OnBase F) h).elim fun b hb => ?_
  exact exists_labelledDescent (TauCeti.SplitTorus.groupScheme k (ULift.{0} (Fin 1))) F T e w
    (splitTorus_labelledCell_cartesian F T e w) comm h.1
    (groupSchemeActionProduct_isDeligneMumford T (OnBase F) h.1)
    (groupSchemeActionTriple_isDeligneMumford T (OnBase F) h.1) h.2.2 b hb
    (stackActionQuotientAtlasMap_fppf_cover F _) M hM L

end HodgeAtoms
