module

public import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.lift_with_cells
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.groupSchemeActionProduct
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.label_fibre
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares

public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- For a trivial action the two projections coincide. The quotient atlas
square is Cartesian precisely when labelling the arrows gives bijections
on the Hom sets in every fibre. -/
theorem isTwoCartesianWithCell_iff_label_bijective {S : Scheme.{u}} (G : Over S)
    (F : StackOver S) {Q : StackInGroupoids.{u}} (t : StackInGroupoids.Hom F.X Q)
    (cell : (groupSchemeActionProjectionPseudofunctor G F ≫ t :
      (groupSchemeActionProduct G F).X.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅
        groupSchemeActionProjectionPseudofunctor G F ≫ t) :
    IsTwoCartesianWithCell (F := F.X) (X := Q) (X' := F.X) (F' := (groupSchemeActionProduct G F).X)
      t t (groupSchemeActionProjectionPseudofunctor G F)
      (groupSchemeActionProjectionPseudofunctor G F) cell ↔
    ∀ (U : Scheme.{u}) (x y : F.X.toSchPseudofunctor.obj ⟨op U⟩),
      Function.Bijective (fun v : (Σ g, ((schemeOverStack G).toBase.app ⟨op U⟩).toFunctor.obj g ≅
          (F.toBase.app ⟨op U⟩).toFunctor.obj x) × (x ⟶ y) =>
        (show (t.app ⟨op U⟩).toFunctor.obj x ⟶ (t.app ⟨op U⟩).toFunctor.obj x from
          cellAt cell.hom ⟨op U⟩ ⟨v.1.1, x, v.1.2⟩) ≫ (t.app ⟨op U⟩).toFunctor.map v.2) := by
  have key (U : Scheme.{u}) :=
    letI : Quiver.IsThin ((schemeStack S).toSchPseudofunctor.obj ⟨op U⟩) :=
      fun _ _ => ⟨HodgeAtoms.schemeStack_hom_subsingleton (S := S) ⟨op U⟩⟩
    letI := F.X.isGroupoid U
    label_bijective_iff_fibre_square
      (A := (schemeOverStack G).X.toSchPseudofunctor.obj ⟨op U⟩)
      (fun {_ _} h => ULift.ext (Discrete.ext (Discrete.eq_of_hom h)))
      ((schemeOverStack G).toBase.app ⟨op U⟩).toFunctor (F.toBase.app ⟨op U⟩).toFunctor
      (t.app ⟨op U⟩).toFunctor (fun z => cellAt cell.hom ⟨op U⟩ z)
      (fun {_ _} f => (cell.hom.as.app ⟨op U⟩).toNatTrans.naturality f)
  rw [isTwoCartesianWithCell_iff_points]
  constructor
  · rintro ⟨_, full, ess⟩ U
    exact (key U).mpr ⟨full ⟨op U⟩, ess ⟨op U⟩⟩
  · intro h
    refine ⟨?_, fun V => ((key V.as.unop).mp (h V.as.unop)).1,
      fun V => ((key V.as.unop).mp (h V.as.unop)).2⟩
    intro V x y f g hf _
    exact CategoricalPullback.Hom.ext (show f.fst = g.fst from Discrete.hom_eq) hf

end HodgeAtoms.Stack
