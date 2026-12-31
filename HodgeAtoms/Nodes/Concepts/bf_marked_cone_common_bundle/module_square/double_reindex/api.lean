module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.double_projection
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.dual_arrow_pullback
public section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace HodgeAtoms.Stack

/-- A conormal identification determines a comparison of the two complexes
with zero ambient terms, normalized on degree minus one. -/
theorem markedDoubleReindex {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] [HasZeroObject C] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms] {M P : C} {N Q : D}
    (d : M ⟶ P) (g : N ⟶ Q) (hp : IsZero P) (hq : IsZero Q) (e : F.obj M ≅ N) :
    let h : (ComplexShape.up ℤ).Rel (-1) 0 := rfl
    ∃ q : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((cochainDoubleFunctor C (-1)).obj (Arrow.mk d)) ≅
          (cochainDoubleFunctor D (-1)).obj (Arrow.mk g),
      q.hom.f (-1) ≫ (doubleXIso₀ g h).hom = F.map (doubleXIso₀ d h).hom ≫ e.hom := by
  intro h
  let s : Arrow.mk (F.map d) ≅ Arrow.mk g :=
    Arrow.isoMk e ((F.map_isZero hp).iso hq) (hq.eq_of_tgt _ _)
  refine ⟨((cochainDoubleFunctorMapComplexIso F (-1)).app (Arrow.mk d)).symm ≪≫
    (cochainDoubleFunctor D (-1)).mapIso s, ?_⟩
  change (((cochainDoubleFunctorMapComplexIso F (-1)).inv.app (Arrow.mk d)).f (-1) ≫
    ((cochainDoubleFunctor D (-1)).map s.hom).f (-1)) ≫ _ = _
  rw [(cochainDoubleFunctorMapComplexIso_inv_f F (-1) (Arrow.mk d)).1,
    cochainDoubleFunctor_map_f0_mk]
  change ((F.map (doubleXIso₀ d h).hom ≫ (doubleXIso₀ (F.map d) h).inv) ≫
    (doubleXIso₀ (F.map d) h).hom ≫ e.hom ≫ (doubleXIso₀ g h).inv) ≫ (doubleXIso₀ g h).hom = _
  rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, Iso.inv_hom_id_assoc]

end HodgeAtoms.Stack
