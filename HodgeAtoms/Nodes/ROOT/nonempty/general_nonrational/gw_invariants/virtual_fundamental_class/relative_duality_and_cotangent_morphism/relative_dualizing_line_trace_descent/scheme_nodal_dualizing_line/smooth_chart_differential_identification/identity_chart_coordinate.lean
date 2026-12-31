module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.smooth_source
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.smooth_chart_differential_identification.identity_affine

public section

open CategoryTheory AlgebraicGeometry Opposite
open scoped AlgebraicGeometry TensorProduct

universe u

namespace HodgeAtoms

/-- The affine cotangent coordinate on the identity chart sends a pulled
back differential to the associated section of the corresponding generator. -/
theorem identity_chart_coordinate
    {R K : Type u} [CommRing R] [CommRing K] [Algebra R K]
    {W S : Scheme.{u}} (p : W ⟶ S)
    (v : Spec (CommRingCat.of K) ⟶ W) [IsOpenImmersion v]
    (e : (Scheme.Modules.pullback v).obj
      ((Scheme.Modules.pullback (𝟙 W)).obj (schemeDifferentialPair p).1) ≅
      tilde (R := CommRingCat.of K) (ModuleCat.of K (Algebra.Extension.self R K).CotangentSpace)) :
    let M := (schemeDifferentialPair p).1
    let U := v ''ᵁ (⊤ : (Spec (CommRingCat.of K)).Opens)
    let hv : ⊤ ≤ v ⁻¹ᵁ U := (v.preimage_image_eq ⊤).ge
    let g := v ≫ 𝟙 W
    let hg : ⊤ ≤ g ⁻¹ᵁ U := by simpa only [g, Category.comp_id] using hv
    let κ := (v.appIso ⊤ ≪≫ Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv
    let N := ModuleCat.of K (Algebra.Extension.self R K).CotangentSpace
    let d := fun x : K => (schemeDifferentialPair p).2.d (κ.symm x)
    let gen := fun x : K => tilde.toOpen (R := CommRingCat.of K) N ⊤
      (((1 : K) ⊗ₜ[K] (KaehlerDifferential.D R K x : Ω[K⁄R])) : K ⊗[K] Ω[K⁄R])
    (∀ x : K, e.hom.app ⊤ (((Scheme.Modules.pullbackComp v (𝟙 W)).inv.app M).app ⊤
        (((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hg).op
          (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).app U (d x)))) =
      gen x) →
    ∀ x : K,
      ((Scheme.Modules.pullback v).map ((Scheme.Modules.pullbackId W).inv.app M) ≫
        e.hom).app ⊤ (v.pullbackSectionsLE M U ⊤ hv (d x)) = gen x := by
  intro M U hv g hg κ N d gen he x
  have ht := identity_pullbackSectionsLE_comp v M U ⊤ hv (d x)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  refine (congrArg (fun z => e.hom.app ⊤ z) ht).trans ?_
  have hsec := (Scheme.Hom.pullbackSectionsLE_apply g M U ⊤ hg (d x)).trans
    (congrArg (fun z => ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hg).op z)
      (Scheme.Hom.pullbackSections_apply g M U (d x)))
  exact (congrArg (fun z => e.hom.app ⊤
    (((Scheme.Modules.pullbackComp v (𝟙 W)).inv.app M).app ⊤ z)) hsec).trans (he x)

end HodgeAtoms
