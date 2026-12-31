module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.cochain_representative.api
public section
open CategoryTheory HomologicalComplex DerivedCategory
namespace HodgeAtoms.Stack

/-- A representative on an isomorphic complex gives a cochain map on the
chosen resolution, with prescribed derived class and component. -/
theorem coneSpecialization_representedMap {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]
    {F : A ⥤ B} [F.Additive] {G : DerivedCategory A ⥤ DerivedCategory B}
    {α : Q ⋙ G ⟶ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q}
    {n : ℤ} {K L : CochainComplex A ℤ} {M : B}
    (κ : K ≅ L) {P : DerivedCategory A} (ψ : Q.obj L ⟶ P)
    (b : G.obj P ⟶ (DerivedCategory.singleFunctor B n).obj M)
    {γ : F.obj (K.X n) ⟶ M}
    (h : RepresentsInDegree F G α n K M (G.map (Q.map κ.hom ≫ ψ) ≫ b) γ)
    (ι : Q ⋙ G ≅ F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q) (hι : ι.hom = α) :
    ∃ v : (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L ⟶
        (CochainComplex.singleFunctor B n).obj M,
      Q.map v = (ι.app L).inv ≫ G.map ψ ≫ b ≫ (singleFunctorIsoCompQ B n).hom.app M ∧
      F.map (κ.inv.f n) ≫ γ = v.f n ≫ (singleObjXSelf (ComplexShape.up ℤ) n M).hom := by
  rw [Functor.map_comp, Category.assoc] at h
  have h' := h.of_iso_source κ
  obtain ⟨v, hv, he⟩ := (representsInDegree_iff _ _ _ _ _ _ _ _).mp h'
  refine ⟨v, ?_, he⟩
  rw [← hι] at hv
  rw [← Category.assoc (G.map ψ), hv, Category.assoc, Category.assoc, Iso.inv_hom_id_app]
  exact ((Iso.inv_hom_id_app_assoc ι L (Q.map v ≫ 𝟙 _)).trans (Category.comp_id _)).symm

end HodgeAtoms.Stack
