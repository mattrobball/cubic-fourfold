module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.chart_flat_realization_from_etale.slice_diagrams

public section

open CategoryTheory
namespace HodgeAtoms.Stack.CotangentLocal

/-- Comparison of relative representables across two slices follows from
the formula for the transition on absolute inverse images. -/
theorem chartSliceComparison_change
    {A B C D E F : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* E] [Category* F] {L : A ⥤ B} {U : C ⥤ D} {V : E ⥤ F}
    {P : C ⥤ E} {Q : D ⥤ F}
    {r s : A ⥤ C} {t u : B ⥤ D} {r' : A ⥤ E} {t' : B ⥤ F}
    (e : r ≅ s) (f : t ≅ u) (e' : r' ≅ s ⋙ P) (f' : t' ≅ u ⋙ Q)
    (α : r ⋙ U ≅ L ⋙ t) (β : r' ⋙ V ≅ L ⋙ t')
    (ν : P ⋙ V ⟶ U ⋙ Q)
    {X X' : A} {Y Y' : B} (a : L.obj X ⟶ Y) (a' : L.obj X' ⟶ Y')
    (m : X' ⟶ X) (n : Y' ⟶ Y) (hmn : L.map m ≫ a = a' ≫ n)
    {G : C} {H : D} {G' : E} {H' : F}
    (π : G ⟶ s.obj X) (π' : G' ⟶ P.obj (s.obj X'))
    (κ : H ⟶ u.obj Y) (κ' : H' ⟶ Q.obj (u.obj Y'))
    (ρ : U.obj G ⟶ H) (ρ' : V.obj G' ⟶ H')
    (hρ : ρ ≫ κ = U.map (π ≫ e.inv.app X) ≫ α.hom.app X ≫ t.map a ≫ f.hom.app Y)
    (hρ' : ρ' ≫ κ' = V.map (π' ≫ e'.inv.app X') ≫ β.hom.app X' ≫ t'.map a' ≫ f'.hom.app Y')
    (k : G' ⟶ P.obj G) (l : H' ⟶ Q.obj H)
    (hk : k ≫ P.map π = π' ≫ P.map (s.map m))
    (hl : l ≫ Q.map κ = κ' ≫ Q.map (u.map n))
    (hν : ν.app (r.obj X) = V.map (P.map (e.hom.app X) ≫ e'.inv.app X) ≫
      β.hom.app X ≫ f'.hom.app (L.obj X) ≫ Q.map (f.inv.app (L.obj X)) ≫ Q.map (α.inv.app X)) :
    (V.map k ≫ ν.app G ≫ Q.map ρ) ≫ Q.map κ = (ρ' ≫ l) ≫ Q.map κ := by
  refine slice_comparison_natural e' f' β a a' m n hmn (P.map π) π' (Q.map κ) κ'
    (ν.app G ≫ Q.map ρ) ρ' ?_ hρ' k l hk hl
  have hn : ν.app G ≫ Q.map (U.map (π ≫ e.inv.app X)) =
      V.map (P.map (π ≫ e.inv.app X)) ≫ ν.app (r.obj X) := (ν.naturality _).symm
  rw [Category.assoc, ← Q.map_comp, hρ, Q.map_comp, ← Category.assoc, hn, hν]
  have hf : t'.map a ≫ f'.hom.app Y = f'.hom.app (L.obj X) ≫ Q.map (u.map a) :=
    f'.hom.naturality a
  simp only [Category.assoc]
  rw [← V.map_comp_assoc, ← Q.map_comp, ← Q.map_comp, ← P.map_comp_assoc,
    Category.assoc π, e.inv_hom_id_app, Category.comp_id, α.inv_hom_id_app_assoc,
    f.hom.naturality, f.inv_hom_id_app_assoc, hf]

end HodgeAtoms.Stack.CotangentLocal
