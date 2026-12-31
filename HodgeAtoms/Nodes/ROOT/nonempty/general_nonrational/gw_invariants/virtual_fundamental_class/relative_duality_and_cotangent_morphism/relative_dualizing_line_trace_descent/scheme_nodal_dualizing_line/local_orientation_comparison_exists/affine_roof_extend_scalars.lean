module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_two_term_det_iso_base_change_roof
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_orientation_comparison_exists.affine_orientation_comparison.affine_surjective_det_base_change

public section

open CategoryTheory

universe u

namespace HodgeAtoms

/-- Transport of a roof along a flat ring map `R → B`. Let `K ← T → L` be a roof of
quasi-isomorphisms of integer cochain complexes of `R`-modules, with legs surjective
in degrees `0` and `-1`, completing a quasi-isomorphism `f : K → L` up to homotopy, and
let `W`, `V` identify the scalar extensions of `K`, `L` with complexes `K'`, `L'`.
Then the roof `K' ← B ⊗ T → L'` (scalar extension followed by `W`, `V`) consists of
quasi-isomorphisms with legs surjective in degrees `0` and `-1`, the map
`W⁻¹ ≫ (B ⊗ f) ≫ V` is a quasi-isomorphism, and the roof completes it up to
homotopy. -/
@[blueprint "affine_roof_extend_scalars"]
theorem roof_extendScalars_transport
    {R B : Type u} [CommRing R] [CommRing B] [Algebra R B] [Module.Flat R B]
    {K L T : CochainComplex (ModuleCat.{u} R) ℤ} {K' L' : CochainComplex (ModuleCat.{u} B) ℤ}
    (W : (cochainComplexExtendScalars R B).obj K ≅ K')
    (V : (cochainComplexExtendScalars R B).obj L ≅ L')
    (b : T ⟶ K) (c : T ⟶ L) (f : K ⟶ L) [QuasiIso b] [QuasiIso c] [QuasiIso f]
    (hb₀ : Function.Surjective (b.f 0).hom) (hb₁ : Function.Surjective (b.f (-1)).hom)
    (hc₀ : Function.Surjective (c.f 0).hom) (hc₁ : Function.Surjective (c.f (-1)).hom)
    (H : Homotopy (b ≫ f) c) :
    QuasiIso ((cochainComplexExtendScalars R B).map b ≫ W.hom) ∧
    QuasiIso ((cochainComplexExtendScalars R B).map c ≫ V.hom) ∧
    QuasiIso (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom) ∧
    Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f 0).hom ∧
    Function.Surjective (((cochainComplexExtendScalars R B).map b ≫ W.hom).f (-1)).hom ∧
    Function.Surjective (((cochainComplexExtendScalars R B).map c ≫ V.hom).f 0).hom ∧
    Function.Surjective (((cochainComplexExtendScalars R B).map c ≫ V.hom).f (-1)).hom ∧
    Nonempty (Homotopy (((cochainComplexExtendScalars R B).map b ≫ W.hom) ≫
      (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom))
      ((cochainComplexExtendScalars R B).map c ≫ V.hom)) := by
  have := quasiIso_cochainComplexExtendScalars_map (B := B) b
  have := quasiIso_cochainComplexExtendScalars_map (B := B) c
  have := quasiIso_cochainComplexExtendScalars_map (B := B) f
  have hsurj : ∀ {X Y : CochainComplex (ModuleCat.{u} B) ℤ} (m : X ≅ Y) (i : ℤ),
      Function.Surjective (m.hom.f i).hom := by
    intro X Y m i y
    refine ⟨(m.inv.f i).hom y, ?_⟩
    have h := LinearMap.congr_fun (congrArg (fun φ : Y ⟶ Y => (φ.f i).hom) m.inv_hom_id) y
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_comp,
      ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply] at h
    exact h
  have hcomp : ∀ {X Y Z : CochainComplex (ModuleCat.{u} B) ℤ} (g : X ⟶ Y) (m : Y ≅ Z) (i : ℤ),
      Function.Surjective (g.f i).hom → Function.Surjective ((g ≫ m.hom).f i).hom := by
    intro X Y Z g m i hg
    rw [HomologicalComplex.comp_f, ModuleCat.hom_comp]
    exact (hsurj m i).comp hg
  refine ⟨inferInstance, inferInstance, inferInstance,
    hcomp _ _ _ (cochainComplex_extendScalars_map_surjective b 0 hb₀),
    hcomp _ _ _ (cochainComplex_extendScalars_map_surjective b (-1) hb₁),
    hcomp _ _ _ (cochainComplex_extendScalars_map_surjective c 0 hc₀),
    hcomp _ _ _ (cochainComplex_extendScalars_map_surjective c (-1) hc₁), ⟨?_⟩⟩
  have e : ((cochainComplexExtendScalars R B).map b ≫ W.hom) ≫
      (W.inv ≫ (cochainComplexExtendScalars R B).map f ≫ V.hom) =
      (cochainComplexExtendScalars R B).map (b ≫ f) ≫ V.hom := by
    simp [Functor.map_comp]
  rw [e]
  exact Homotopy.compRight ((ModuleCat.extendScalars (algebraMap R B)).mapHomotopy H) V.hom

end HodgeAtoms
