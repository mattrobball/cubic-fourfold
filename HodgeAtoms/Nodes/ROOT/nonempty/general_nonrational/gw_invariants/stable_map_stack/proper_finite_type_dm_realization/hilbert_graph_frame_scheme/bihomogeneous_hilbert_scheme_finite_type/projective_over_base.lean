module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_projective_bundle_geometry.exceptional_divisor_bundle.projective_bundle_base_change
public import StacksFrontier.AlgebraicGeometry.Spaces.RelativeMorphism
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Map
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- A Grothendieck-projective morphism stays Grothendieck-projective after base change:
present the morphism as a closed subscheme of the projective bundle of a finite-type
quasi-coherent module, and base-change the presentation. -/
theorem isGrothendieckProjective_pullback_snd {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S)
    [IsGrothendieckProjective f] :
    IsGrothendieckProjective (pullback.snd f g) := by
  obtain ⟨E, _hE1, _hE2, i, _hi1, hi2⟩ := IsGrothendieckProjective.exists_isClosedImmersion (f := f)
  obtain ⟨hG, e, he⟩ := HodgeAtoms.projective_bundle_base_change g E
    ((Scheme.Modules.pullback g).obj E) (Iso.refl _)
  have hft : SheafOfModules.IsFiniteType.{u} ((Scheme.Modules.pullback g).obj E) := inferInstance
  set m := pullback.map f g E.projectiveBundleπ g i (𝟙 T) (𝟙 S)
    (by simp [hi2]) (by simp) with hmdef
  have heqFst : ∀ {u v : X ⟶ S} (h : u = v),
      eqToHom (congrArg (fun w => pullback g w) h) ≫ pullback.fst g v =
        pullback.fst g u := by
    intro u v h
    cases h
    simp
  have heqSnd : ∀ {u v : X ⟶ S} (h : u = v),
      eqToHom (congrArg (fun w => pullback g w) h) ≫ pullback.snd g v =
        pullback.snd g u := by
    intro u v h
    cases h
    simp
  have hmapEq2 : pullback.mapSnd g E.projectiveBundleπ f i hi2 =
      eqToHom (congrArg (fun u => pullback g u) hi2.symm) ≫
        pullback.mapSnd g E.projectiveBundleπ (i ≫ E.projectiveBundleπ) i rfl := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.mapSnd_fst]
      rw [heqFst hi2.symm]
    · calc pullback.mapSnd g E.projectiveBundleπ f i hi2 ≫ pullback.snd g E.projectiveBundleπ
          = pullback.snd g f ≫ i := pullback.mapSnd_snd ..
        _ = eqToHom (congrArg (fun u => pullback g u) hi2.symm) ≫
            pullback.mapSnd g E.projectiveBundleπ (i ≫ E.projectiveBundleπ) i rfl ≫
              pullback.snd g E.projectiveBundleπ := by
            rw [pullback.mapSnd_snd, ← Category.assoc, heqSnd hi2.symm]
  have hmapEq : m = (pullbackSymmetry f g).hom ≫ pullback.mapSnd g E.projectiveBundleπ f i hi2 ≫
      (pullbackSymmetry E.projectiveBundleπ g).inv := by
    apply pullback.hom_ext
    · rw [hmdef, Stacks.CategoryTheory.Limits.pullback.map_fst]
      simp [pullbackSymmetry_inv_comp_fst, pullback.mapSnd_snd, Category.assoc]
    · rw [hmdef, Stacks.CategoryTheory.Limits.pullback.map_snd]
      simp [pullbackSymmetry_inv_comp_snd, pullback.mapSnd_fst,
        pullbackSymmetry_hom_comp_fst, Category.assoc]
  haveI : IsClosedImmersion (pullback.mapSnd g E.projectiveBundleπ f i hi2) := by
    rw [hmapEq2]
    infer_instance
  haveI : IsClosedImmersion m := by
    rw [hmapEq]
    infer_instance
  set i' := m ≫ e.inv with hi'def
  have hi'closed : IsClosedImmersion i' := by
    haveI : IsClosedImmersion e.inv := inferInstance
    rw [hi'def]
    infer_instance
  have hfac : i' ≫ @Scheme.Modules.projectiveBundleπ T _ hG = pullback.snd f g := by
    have hπG : e.inv ≫ @Scheme.Modules.projectiveBundleπ T _ hG =
        pullback.snd E.projectiveBundleπ g := by
      rw [← he, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
    rw [hi'def, Category.assoc, hπG, hmdef, Stacks.CategoryTheory.Limits.pullback.map_snd]
    simp
  exact ⟨⟨(Scheme.Modules.pullback g).obj E, hG, hft, i', hi'closed, hfac⟩⟩

end HodgeAtoms.BihomogeneousHilbert
