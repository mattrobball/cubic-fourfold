module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.connecting_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.connecting_naturality
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

open CategoryTheory
namespace HodgeAtoms.Stack

/-- A natural evaluation into a second coefficient functor carries
a boundary to the boundary of the evaluated map when the second
coefficient sequence is exact and pullback is right t-exact. -/
public theorem affineObstruction_boundary_evaluation
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (P : DerivedCategory A ⥤ DerivedCategory B)
    [P.CommShift ℤ] [P.IsTriangulated]
    (α : DerivedCategory.Q ⋙ P ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) [NatTrans.CommShift α ℤ]
    (G : A ⥤ B) [G.PreservesZeroMorphisms] (v : F ⟶ G)
    {E : ShortComplex A} (hE : E.ShortExact) (hN : (E.map G).ShortExact)
    (hP : (P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁)).IsLE 0)
    {L : DerivedCategory A} {T : DerivedCategory B}
    (d : L ⟶ (DerivedCategory.singleFunctor A 0).obj E.X₃)
    (z : P.obj L ⟶ T) (ω : T ⟶ (DerivedCategory.singleFunctor B 0).obj (G.obj E.X₃))
    (hd : P.map d ≫ derivedSingleCochainComparison F P α 0 E.X₃ ≫
      (DerivedCategory.singleFunctor B 0).map (v.app E.X₃) = z ≫ ω) :
    P.map ((d ≫ hE.singleδ) ≫ ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app E.X₁) ≫
        derivedSingleCochainComparison F P α (-1) E.X₁ ≫
        (DerivedCategory.singleFunctor B (-1)).map (v.app E.X₁) =
      z ≫ (ω ≫ hN.singleδ) ≫
        ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app (G.obj E.X₁) := by
  let D := DerivedCategory.singleFunctor A 0
  let D' := DerivedCategory.singleFunctor B 0
  let c := fun X => derivedSingleCochainComparison F P α 0 X ≫ D'.map (v.app X)
  have hc {X Y : A} (f : X ⟶ Y) : P.map (D.map f) ≫ c Y = c X ≫ D'.map (G.map f) := by
    dsimp only [c]
    rw [← Category.assoc, derivedSingleCochainComparison_naturality_public F P α 0 f,
      Category.assoc, Category.assoc, ← D'.map_comp, ← D'.map_comp, v.naturality]
  have hle : (P.obj (D.obj E.X₁)⟦(1 : ℤ)⟧).IsLE (-1) :=
    DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by decide)
  have : Subsingleton (P.obj (D.obj E.X₁)⟦(1 : ℤ)⟧ ⟶ D'.obj (E.map G).X₃) := by
    constructor
    intro a b
    exact (DerivedCategory.TStructure.t.zero a (-1) 0 (by decide)).trans
      (DerivedCategory.TStructure.t.zero b (-1) 0 (by decide)).symm
  have hn := affineObstruction_connecting_naturality P hE hN
    (a := c E.X₁) (b := c E.X₂) (c := c E.X₃) (hc E.f) (hc E.g)
  have he := affineObstruction_connecting_glue F P α (v.app E.X₁) (v.app E.X₃)
    (Iso.refl _) d z (ω ≫ hN.singleδ) hE.singleδ hN.singleδ ω hn hd
    (by rw [Iso.refl_hom, D'.map_id, CategoryTheory.Functor.map_id, Category.comp_id])
  simpa only [Iso.refl_inv, Category.comp_id] using he

end HodgeAtoms.Stack
