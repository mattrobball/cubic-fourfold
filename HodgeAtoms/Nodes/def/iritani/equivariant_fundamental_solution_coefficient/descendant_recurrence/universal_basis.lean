module

public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.Rank
import TauCeti.AlgebraicGeometry.LineBundle.TensorProduct
public import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_stack.three_pointed_line_trivial
import HodgeAtoms.Nodes.«def».chow.vector_bundle_flat_pullback_injective.chart_hyperplane_section.coord_b_section

public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

variable {Q : StackInGroupoids.{u}}
/-- A basis at a field object of a stack line remains a basis along every
arrow, including those from non-field objects. -/
theorem stackLine_universal_basis (P : StackFiniteLocallyFreeModule Q)
    {K : Type u} [Field K] (x : Q.toSchPseudofunctor.obj ⟨op (Spec (CommRingCat.of K))⟩)
    (hP : ∀ t, (P.pullback ⟨Spec (CommRingCat.of K),x⟩).rank t = 1) :
    let y : Q.toSchPseudofunctor.CoGrothendieck := ⟨Spec (CommRingCat.of K),x⟩
    ∃ s : P.carrier.val.obj (op y), ∀ (z : Q.toSchPseudofunctor.CoGrothendieck)
      (f : z ⟶ y), ∃ e : 𝟙_ z.base.Modules ≅ (P.pullback z).obj,
      P.carrier.val.map f.op s =
        (P.pullbackIso z).inv.app (op (Over.mk (𝟙 z)))
          (((Scheme.Modules.pullbackId z.base).inv.app (P.pullback z).obj).val.app (op ⊤)
            (Scheme.Modules.unitHomEquivTop _ e.hom)) := by
  intro y
  obtain ⟨e'⟩ := nonempty_trivial_iso_of_rank_one_spec_field (P.pullback y) hP
  let e : 𝟙_ y.base.Modules ≅ (P.pullback y).obj :=
    (InvertibleSheaf.trivialObjIsoUnit y.base).symm ≪≫
      (Scheme.Modules.isFiniteLocallyFree y.base).ι.mapIso e'
  refine ⟨(P.pullbackIso y).inv.app (op (Over.mk (𝟙 y)))
    (((Scheme.Modules.pullbackId y.base).inv.app (P.pullback y).obj).val.app (op ⊤)
      (Scheme.Modules.unitHomEquivTop _ e.hom)), ?_⟩
  intro z f
  let t := (Scheme.Modules.isFiniteLocallyFree z.base).ι.mapIso
    (stackFiniteLocallyFree_trans P f)
  refine ⟨(Scheme.Modules.pullbackObjUnitIso f.base).symm ≪≫
    (Scheme.Modules.pullback f.base).mapIso e ≪≫
    eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj f.base (P.pullback y)).symm ≪≫ t, ?_⟩
  exact stackFiniteLocallyFree_carrier_map_unitHom P f e.hom

end HodgeAtoms.Stack
