module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_chart_pencil
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.etale_detect
import StacksFrontier.CategoryTheory.Abelian.ExactOnHom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_pullback_direct_image_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- On a chart carrying a presentation, the polynomial certificate obtained
from the presentation controls the original derived endomorphism. -/
theorem bigJFixed_product_presented {Q : StackInGroupoids.{0}} (hq : IsDeligneMumford Q)
    {A : D[Q]} (d : A ⟶ A) {V : Scheme.{0}} [IsAffine V]
    (v : StackInGroupoids.Hom (schemeStack V) Q) (pres : HasLocalPresentation hq A v)
    (scalar : ∀ (hv : IsDeligneMumford (schemeStack V))
      (M : DifferentialStackModules (schemeStack V)) (t : Γ(V,⊤)),
      ∃ σ : M ⟶ M, (∀ x : M.val.obj (op (schemeEtaleObj V (𝟙 V))),
        σ.val.app (op (schemeEtaleObj V (𝟙 V))) x = schemeEtaleRingEquiv V (𝟙 V) t • x) ∧
        ∀ {W : Scheme.{0}} (r : W ⟶ V) (hw : IsDeligneMumford (schemeStack W)),
          IsUnit (r.appTop t) → IsIso ((dmModulePullback (schemeStackMap r) hv hw).map σ)) :
    ∃ p : Polynomial Γ(V,⊤), p.eval 0 = 1 ∧ ∀ (l : ℤ) {W : Scheme.{0}} (r : W ⟶ V)
      (hw : IsDeligneMumford (schemeStack W)), IsUnit (r.appTop (p.eval l)) →
      IsIso ((dmStackDerivedPullback ((schemeStackMap r).vcomp v) hq hw).map (𝟙 A + l • d)) := by
  obtain ⟨hv,inst,P,hz,hf,⟨i⟩⟩ := pres
  let : HasDerivedCategory.{1} (DifferentialStackModules (schemeStack V)) := inst
  let F := dmStackDerivedPullback v hq hv
  have : F.Additive := Stacks.CategoryTheory.ExactOnHom.additive_of_adjunction
    (CategoryTheory.Sheaf.derivedPullbackDirectImageAdjunction _ _
      (inducedEtaleRingedToposMorphism v hq hv)).derivedAdj
  obtain ⟨p,hp,h⟩ := bigJFixed_product_chart hv P hz hf (i.inv ≫ F.map d ≫ i.hom) (scalar hv)
  refine ⟨p,hp,?_⟩
  intro l W r hw hu
  let G := dmStackDerivedPullback (schemeStackMap r) hv hw
  let e := dmDerivedPullbackCompIso v (schemeStackMap r) hq hv hw
  let j := e.app A ≪≫ G.mapIso i
  let u := 𝟙 A + l • d
  have hh : F.map u ≫ i.hom = i.hom ≫ (𝟙 _ + l • (i.inv ≫ F.map d ≫ i.hom)) := by
    simp [u, Preadditive.add_comp, Preadditive.comp_add]
  have H := h l r hw hu
  refine @IsIso.of_isIso_comp_right _ _ _ _ _ _ j.hom _ ?_
  change IsIso (_ ≫ e.hom.app A ≫ G.map i.hom)
  rw [← Category.assoc, e.hom.naturality u, Functor.comp_map, Category.assoc,
    ← G.map_comp, hh, G.map_comp]
  exact inferInstance
end HodgeAtoms.Stack
