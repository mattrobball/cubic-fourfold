module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.connecting_glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.connecting_naturality
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

open CategoryTheory
namespace HodgeAtoms.Stack

/-- Pull a boundary to a specified extension. Only its two squares must
commute, so the middle term need not be flat and the coefficient map may
be the counit of extension of scalars. -/
public theorem traceKernel_boundary_of_square
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B]
    (F : A ⥤ B) [F.Additive] (P : DerivedCategory A ⥤ DerivedCategory B)
    [P.CommShift ℤ] [P.IsTriangulated]
    (α : DerivedCategory.Q ⋙ P ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q) [NatTrans.CommShift α ℤ]
    {E : ShortComplex A} {N : ShortComplex B} (hE : E.ShortExact) (hN : N.ShortExact)
    (a : F.obj E.X₁ ⟶ N.X₁) (b : F.obj E.X₂ ⟶ N.X₂) (c : F.obj E.X₃ ⟶ N.X₃)
    (hf : F.map E.f ≫ b = a ≫ N.f) (hg : F.map E.g ≫ c = b ≫ N.g)
    (hP : (P.obj ((DerivedCategory.singleFunctor A 0).obj E.X₁)).IsLE 0)
    {L : DerivedCategory A} (d : L ⟶ (DerivedCategory.singleFunctor A 0).obj E.X₃) :
    P.map ((d ≫ hE.singleδ) ≫ ((DerivedCategory.singleFunctors A).shiftIso 1 (-1) 0 (by decide)).hom.app E.X₁) ≫
        derivedSingleCochainComparison F P α (-1) E.X₁ ≫
        (DerivedCategory.singleFunctor B (-1)).map a =
      (P.map d ≫ derivedSingleCochainComparison F P α 0 E.X₃ ≫
        (DerivedCategory.singleFunctor B 0).map c) ≫ hN.singleδ ≫
        ((DerivedCategory.singleFunctors B).shiftIso 1 (-1) 0 (by decide)).hom.app N.X₁ := by
  let D := DerivedCategory.singleFunctor A 0
  let D' := DerivedCategory.singleFunctor B 0
  let e := fun {X : A} {Y : B} (u : F.obj X ⟶ Y) =>
    derivedSingleCochainComparison F P α 0 X ≫ D'.map u
  have hc {X Y : A} {U V : B} (f : X ⟶ Y) (g : U ⟶ V)
      (s : F.obj X ⟶ U) (t : F.obj Y ⟶ V) (h : F.map f ≫ t = s ≫ g) :
      P.map (D.map f) ≫ e t = e s ≫ D'.map g := by
    dsimp only [e]
    rw [← Category.assoc, derivedSingleCochainComparison_naturality_public F P α 0 f,
      Category.assoc, Category.assoc, ← D'.map_comp, ← D'.map_comp, h]
  have hle : (P.obj (D.obj E.X₁)⟦(1 : ℤ)⟧).IsLE (-1) :=
    DerivedCategory.TStructure.t.isLE_shift _ 0 1 (-1) (by decide)
  have : Subsingleton (P.obj (D.obj E.X₁)⟦(1 : ℤ)⟧ ⟶ D'.obj N.X₃) := by
    constructor
    intro u v
    exact (DerivedCategory.TStructure.t.zero u (-1) 0 (by decide)).trans
      (DerivedCategory.TStructure.t.zero v (-1) 0 (by decide)).symm
  have hn := affineObstruction_connecting_naturality P hE hN
    (a := e a) (b := e b) (c := e c) (hc E.f N.f a b hf) (hc E.g N.g b c hg)
  have he := affineObstruction_connecting_glue F P α a c
    (Iso.refl _) d (P.map d) (e c ≫ hN.singleδ) hE.singleδ hN.singleδ (e c) hn rfl
    (by rw [Iso.refl_hom, D'.map_id, CategoryTheory.Functor.map_id, Category.comp_id])
  simpa only [Iso.refl_inv, Category.comp_id, e, D', Category.assoc] using he

end HodgeAtoms.Stack
