module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.product_polynomial
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
namespace HodgeAtoms.Stack

/-- A pencil of endomorphisms of a vector bundle over an affine étale chart
has a two-sided inverse up to a polynomial scalar with constant term one. -/
theorem bigJFixed_product_local {V : Scheme.{0}} [IsAffine V]
    (hv : IsDeligneMumford (schemeStack V))
    (M : SheafOfModules.{1} (ringCatSheaf
      (structureSheafCommRing (schemeStack V).toSchPseudofunctor)))
    (hm : SheafOfModules.isFiniteLocallyFree (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) M) (f : M ⟶ M) :
    ∃ p : Polynomial Γ(V, ⊤), p.eval 0 = 1 ∧ ∀ l : ℤ, ∀ σ : M ⟶ M,
      (∀ x : M.val.obj (op (schemeEtaleObj V (𝟙 V))),
        σ.val.app (op (schemeEtaleObj V (𝟙 V))) x =
          schemeEtaleRingEquiv V (𝟙 V) (p.eval l) • x) →
      ∃ g : M ⟶ M, (𝟙 M + l • f) ≫ g = σ ∧ g ≫ (𝟙 M + l • f) = σ := by
  let T := schemeEtaleObj V (𝟙 V)
  have ht : IsAffineEtaleObject T := (isAffineEtaleObject_iff T).2 ⟨V, ‹_›, ⟨Iso.refl _⟩⟩
  have hf := (etaleAffineSectionsFiniteProjectiveCommRing hv M hm T ht).1
  have : M.IsFinitePresentation := hm.2
  have h := bigJFixed_product_sections M inferInstance
  let e := schemeEtaleRingEquiv V (𝟙 V)
  obtain ⟨p,hp,H⟩ := bigJFixed_product_polynomial
    (R := (structureSheafCommRing (schemeStack V).toSchPseudofunctor).obj.obj (op T))
    (M := M.val.obj (op T)) (f.val.app (op T)).hom
  refine ⟨p.map e.symm.toRingHom, ?_, ?_⟩
  · rw [← map_zero e.symm.toRingHom, Polynomial.eval_map_apply, hp, map_one]
  intro l σ hσ
  obtain ⟨g,ha,hb⟩ := H l
  obtain ⟨u,hu⟩ := h.2 (ModuleCat.ofHom g)
  have hs (x : M.val.obj (op T)) : σ.val.app (op T) x =
      p.eval (l : (structureSheafCommRing (schemeStack V).toSchPseudofunctor).obj.obj (op T)) • x := by
    rw [hσ, ← map_intCast e.symm.toRingHom, Polynomial.eval_map_apply]
    rw [RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, e.apply_symm_apply]
  change u.val.app (op T) = ModuleCat.ofHom g at hu
  have hk : (𝟙 M + l • f).val.app (op T) =
      ModuleCat.ofHom (1 + l • (f.val.app (op T)).hom) := by
    let F := SheafOfModules.evaluation (ringCatSheaf (structureSheafCommRing (schemeStack V).toSchPseudofunctor)) (op T)
    have : F.Additive := ⟨by intros; rfl⟩
    change F.map (𝟙 M + l • f) = _
    rw [F.map_add, F.map_id, F.map_zsmul]
    rfl
  refine ⟨u,h.1 ?_,h.1 ?_⟩
  · change (𝟙 M + l • f).val.app (op T) ≫ u.val.app (op T) = σ.val.app (op T)
    rw [hu,hk]
    ext x
    rw [hs]
    exact LinearMap.congr_fun hb x
  · change u.val.app (op T) ≫ (𝟙 M + l • f).val.app (op T) = σ.val.app (op T)
    rw [hu,hk]
    ext x
    rw [hs]
    exact LinearMap.congr_fun ha x
end HodgeAtoms.Stack
