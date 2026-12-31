module

public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle

/-!
Transport lemmas used to compare the pointwise tautological-line identifications at test
points whose fibers agree only propositionally. Fibers, families and arrows are variables, so each
proof is a substitution.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

namespace HodgeAtoms.Stack

universe u

/-- Arrows of a contravariant Grothendieck construction that are heterogeneously equal over equal
endpoints have heterogeneously equal fiber components. -/
theorem coGrothendieckHom_fiber_heq {𝒮 : Type*} [Category 𝒮]
    {F : Pseudofunctor (LocallyDiscrete 𝒮ᵒᵖ) Cat}
    {z' z x' x : F.CoGrothendieck} (h : z = x) (h' : z' = x') (c : z' ⟶ z) (m : x' ⟶ x)
    (hc : HEq c m) : HEq c.fiber m.fiber := by
  subst h h'
  cases eq_of_heq hc
  rfl

/-- The transition isomorphisms of a Cartesian finite locally free module along two arrows with
the same base map and heterogeneously equal fiber components, over propositionally equal fibers,
differ by the transports of those fibers. -/
theorem stackFiniteLocallyFree_trans_fiberCast {Z : StackInGroupoids.{u}}
    (M : StackFiniteLocallyFreeModule Z) {T' T : Scheme.{u}} (fb : T' ⟶ T)
    {fx fz : Z.toSchPseudofunctor.obj ⟨op T⟩} {fx' fz' : Z.toSchPseudofunctor.obj ⟨op T'⟩}
    (hfz : fx = fz) (hfz' : fx' = fz')
    (mf : fx' ⟶ (Z.toSchPseudofunctor.map fb.op.toLoc).toFunctor.obj fx)
    (cf : fz' ⟶ (Z.toSchPseudofunctor.map fb.op.toLoc).toFunctor.obj fz)
    (hcf : HEq mf cf) :
    (FiniteLocallyFreeSheaf.pullback fb).map
        (eqToHom (congrArg (fun (φ : Z.toSchPseudofunctor.obj ⟨op T⟩) =>
          M.pullback (⟨T, φ⟩ : Z.toSchPseudofunctor.CoGrothendieck))
          hfz)) ≫
      (stackFiniteLocallyFree_trans M
        (⟨fb, cf⟩ : (⟨T', fz'⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, fz⟩)).hom =
    (stackFiniteLocallyFree_trans M
        (⟨fb, mf⟩ : (⟨T', fx'⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨T, fx⟩)).hom ≫
      eqToHom (by rw [hfz']) := by
  subst hfz hfz'
  cases eq_of_heq hcf
  simp

/-- A square of isomorphisms built from two triangles and a middle square. -/
theorem iso_square_of_triangles {C D : Type*} [Category C] [Category D] (P : C ⥤ D)
    {A₁ A₂ A₃ B₄ : C} {A₁' A₂' A₃' B₄' : D}
    (ψ : A₁ ≅ A₂) (X : A₂ ≅ A₃) (φ : B₄ ≅ A₃)
    (ψ' : A₁' ≅ A₂') (X' : A₂' ≅ A₃') (φ' : B₄' ≅ A₃')
    (na : P.obj A₁ ≅ A₁') (nc : P.obj B₄ ≅ B₄')
    (tG : P.obj A₂ ≅ A₂') (tF : P.obj A₃ ≅ A₃')
    (hψ : na ≪≫ ψ' = P.mapIso ψ ≪≫ tG) (hφ : nc ≪≫ φ' = P.mapIso φ ≪≫ tF)
    (hX : P.map X.hom ≫ tF.hom = tG.hom ≫ X'.hom) :
    P.map (ψ ≪≫ X ≪≫ φ.symm).hom ≫ nc.hom = na.hom ≫ (ψ' ≪≫ X' ≪≫ φ'.symm).hom := by
  have h1 := congrArg Iso.hom hφ
  have h2 := congrArg Iso.hom hψ
  simp only [Iso.trans_hom, Functor.mapIso_hom] at h1 h2
  have e1 : nc.hom = P.map φ.hom ≫ tF.hom ≫ φ'.inv := by
    rw [← Category.assoc, ← h1, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.map_comp, Category.assoc, e1]
  rw [← Functor.map_comp_assoc P φ.inv φ.hom, Iso.inv_hom_id, P.map_id, Category.id_comp,
    reassoc_of% hX, ← reassoc_of% h2]

/-- A section relation through the identification `ψ ≪≫ (Φ i)⁻¹` at one index transports to the
same relation at a propositionally equal index. -/
theorem projectiveBundleSection_indexCast {T : Scheme.{u}} {ι : Type*}
    (𝓔 𝓕 : ι → FiniteLocallyFreeSheaf T) (Φ : ∀ i, 𝓔 i ≅ 𝓕 i)
    {E₁ : FiniteLocallyFreeSheaf T} {i j : ι} (hij : i = j) (ψ : E₁ ≅ 𝓕 i)
    (sz : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent (𝓔 j)).obj : T.Modules))
    (sb : T ⟶ Scheme.Modules.projectiveBundle ((dualQuasicoherent E₁).obj : T.Modules))
    (h : HEq sz (sb ≫ @Scheme.Modules.projectiveBundleMap.{u} _ _ (𝟙 T)
      (dualQuasicoherent (𝓔 i)).obj (dualQuasicoherent E₁).obj
      (dualQuasicoherent (𝓔 i)).property (dualQuasicoherent E₁).property
      ((Scheme.Modules.pullbackId T).app (dualQuasicoherent (𝓔 i)).obj ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso (ψ ≪≫ (Φ i).symm).op)).hom
      (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)))) :
    sz = sb ≫ @Scheme.Modules.projectiveBundleMap.{u} _ _ (𝟙 T)
      (dualQuasicoherent (𝓔 j)).obj (dualQuasicoherent E₁).obj
      (dualQuasicoherent (𝓔 j)).property (dualQuasicoherent E₁).property
      ((Scheme.Modules.pullbackId T).app (dualQuasicoherent (𝓔 j)).obj ≪≫
        (Scheme.Modules.isFiniteLocallyFree T).ι.mapIso
          (FiniteLocallyFreeSheaf.dualFunctor.mapIso
            (ψ ≪≫ eqToIso (congrArg 𝓕 hij) ≪≫ (Φ j).symm).op)).hom
      (@IsIso.epi_of_iso _ _ _ _ _ (Iso.isIso_hom _)) := by
  subst hij
  simpa only [eqToIso_refl, Iso.refl_trans] using eq_of_heq h

end HodgeAtoms.Stack
