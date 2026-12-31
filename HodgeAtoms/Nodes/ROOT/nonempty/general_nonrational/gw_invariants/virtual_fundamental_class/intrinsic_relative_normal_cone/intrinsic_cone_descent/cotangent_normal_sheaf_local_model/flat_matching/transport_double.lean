module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport_inclusion
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.flat_matching.transport_projection
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.cochain_double_functor_map_complex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.derived_single_cochain_comparison.api

public section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
open DerivedCategory (Q)
namespace HodgeAtoms.Stack
universe w
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]

/-- Any comparison on complexes respects the inclusion and projection
of the localized conormal double via its restrictions to single terms. -/
theorem conormalDouble_derivedTransport [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    (F : A ⥤ B) [F.Additive] (L : DerivedCategory A ⥤ DerivedCategory B)
    (α : Q ⋙ L ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q)
    {M G : A} (d : M ⟶ G) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    let K := (cochainDoubleFunctor A (-1)).obj (Arrow.mk d)
    let K' := (cochainDoubleFunctor B (-1)).obj (Arrow.mk (F.map d))
    let D := (cochainDoubleFunctor_mapComplex F (-1)).choose.inv.app (Arrow.mk d)
    ∀
      (i : (CochainComplex.singleFunctor A 0).obj G ⟶ K)
      (i' : (CochainComplex.singleFunctor B 0).obj (F.obj G) ⟶ K')
      (p : K ⟶ (CochainComplex.singleFunctor A (-1)).obj M)
      (p' : K' ⟶ (CochainComplex.singleFunctor B (-1)).obj (F.obj M)),
      i.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 G).hom ≫
        (doubleXIso₁ d h (by decide)).inv →
      i'.f 0 = (singleObjXSelf (ComplexShape.up ℤ) 0 (F.obj G)).hom ≫
        (doubleXIso₁ (F.map d) h (by decide)).inv →
      p.f (-1) = (doubleXIso₀ d h).hom ≫ (singleObjXSelf (ComplexShape.up ℤ) (-1) M).inv →
      p'.f (-1) = (doubleXIso₀ (F.map d) h).hom ≫
        (singleObjXSelf (ComplexShape.up ℤ) (-1) (F.obj M)).inv →
      L.map (Q.map i) ≫ α.app K ≫ Q.map D =
          derivedSingleCochainComparison F L α 0 G ≫ Q.map i' ∧
      L.map (Q.map p) ≫ derivedSingleCochainComparison F L α (-1) M =
          α.app K ≫ Q.map D ≫ Q.map p' := by
  intro h K K' D i i' p p' hi hi' hp hp'
  let C := F.mapHomologicalComplex (ComplexShape.up ℤ)
  have hn {X Y : CochainComplex A ℤ} (f : X ⟶ Y) :
      L.map (Q.map f) ≫ α.app Y = α.app X ≫ Q.map (C.map f) := α.naturality f
  constructor
  · have he : C.map i ≫ D = _ := conormalInclusion_mapCochain F d i i' hi hi'
    rw [derivedSingleCochainComparison_eq_public, ← Category.assoc, hn, Category.assoc,
      ← Q.map_comp, he, Q.map_comp, Category.assoc]
  · have he : C.map p ≫ _ = D ≫ p' := conormalProjection_mapCochain F d p p' hp hp'
    rw [derivedSingleCochainComparison_eq_public, ← Category.assoc, hn, Category.assoc,
      ← Q.map_comp, he, Q.map_comp]

end HodgeAtoms.Stack
