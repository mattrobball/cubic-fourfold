module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_restriction_cochain_comparison_iso
public section
open CategoryTheory CategoryTheory.Limits
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack
universe u

/-- To invert the pullback of a two-term vector bundle endomorphism in
the derived category it suffices to invert the two pulled-back components. -/
theorem bigJFixed_product_complex
    {C D : Type u} [SmallCategory.{u} C] [SmallCategory.{u} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (R : Sheaf J CommRingCat.{u}) (S : Sheaf K CommRingCat.{u})
    (φ : Sheaf.RingedToposMorphism R S)
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf R))]
    [HasDerivedCategory.{u} (SheafOfModules.{u} (ringCatSheaf S))]
    (P : CochainComplex (SheafOfModules.{u} (ringCatSheaf R)) ℤ)
    (hz : ∀ n : ℤ, n ≠ -1 → n ≠ 0 → IsZero (P.X n))
    (hf : ∀ n : ℤ, n = -1 ∨ n = 0 →
      SheafOfModules.isFiniteLocallyFree (ringCatSheaf R) (P.X n))
    (f : P ⟶ P) (l : ℤ)
    (hi : ∀ n : ℤ, n = -1 ∨ n = 0 → IsIso ((Sheaf.modulePullback R S φ).map
      (𝟙 (P.X n) + l • f.f n))) :
    IsIso ((Sheaf.ringedToposTotalLeftPullback R S φ).map
      (𝟙 (DerivedCategory.Q.obj P) + l • DerivedCategory.Q.map f)) := by
  let F := Sheaf.modulePullback R S φ
  have : F.Additive := (Sheaf.modulePullback_preserves_kflat_and_quasi_iso R S φ).choose
  let G := F.mapHomologicalComplex (ComplexShape.up ℤ)
  let g := 𝟙 P + l • f
  have hi' (n : ℤ) : IsIso ((G.map g).f n) := by
    change IsIso (F.map (g.f n))
    by_cases h : n = -1 ∨ n = 0
    · let E := HomologicalComplex.eval (SheafOfModules.{u} (ringCatSheaf R)) (ComplexShape.up ℤ) n
      change IsIso (F.map (E.map (𝟙 P + l • f)))
      rw [E.map_add, E.map_id, E.map_zsmul]
      exact hi n h
    · have he := hz n (fun h' => h (.inl h')) (fun h' => h (.inr h'))
      rw [he.eq_of_src (g.f n) (𝟙 _), F.map_id]
      infer_instance
  have hg := HomologicalComplex.Hom.isIso_of_components (G.map g)
  let c := Sheaf.ringedToposPullbackCochainComparison R S φ
  have hc : IsIso (c.app P) := localPresentation_restriction_cochain_comparison_iso R S φ P hz hf
  have h := c.naturality g
  rw [Functor.comp_map, Functor.comp_map, show DerivedCategory.Q.map g =
      𝟙 _ + l • DerivedCategory.Q.map f by simp [g]] at h
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ (c.app P) _ ?_
  rw [h]
  change IsIso (c.app P ≫ DerivedCategory.Q.map (G.map g))
  infer_instance
end HodgeAtoms.Stack
