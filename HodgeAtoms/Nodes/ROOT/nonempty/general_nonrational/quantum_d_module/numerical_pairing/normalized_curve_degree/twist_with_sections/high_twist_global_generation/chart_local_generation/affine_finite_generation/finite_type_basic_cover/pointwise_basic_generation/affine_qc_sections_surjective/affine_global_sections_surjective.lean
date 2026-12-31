module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.LocalProperties.Exactness

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation.affine_qc_sections_surjective.affine_global_sections_surjective"]
theorem affine_global_sections_surjective
    (B : CommRingCat.{u}) (G H : (Spec B).Modules)
    [G.IsQuasicoherent] [H.IsQuasicoherent] (α : G ⟶ H)
    (hα : ∀ x : Spec B,
      Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map α.mapPresheaf)) :
    Function.Surjective (α.app ⊤) := by
  -- Reconstruct the sheaf morphism from its map on global sections.
  let f := (moduleSpecΓFunctor (R := B)).map α
  have hs : ∀ x : Spec B,
      Function.Surjective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        (tilde.map f).mapPresheaf) := by
    intro x
    let S := Scheme.Modules.toPresheaf (Spec B) ⋙
      TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
    have hn := congrArg (fun β => S.map β)
      (Scheme.Modules.fromTildeΓNatTrans.naturality α)
    dsimp only [Functor.comp_map, Functor.id_map] at hn
    rw [S.map_comp, S.map_comp] at hn
    change S.map (tilde.map f) ≫ S.map H.fromTildeΓ =
      S.map G.fromTildeΓ ≫ S.map α at hn
    have hcomp : Function.Surjective (S.map (G.fromTildeΓ ≫ α)) := by
      rw [S.map_comp]
      exact (hα x).comp (ConcreteCategory.bijective_of_isIso (S.map G.fromTildeΓ)).2
    rw [S.map_comp, ← hn] at hcomp
    exact Function.Surjective.of_comp_left hcomp
      ((ConcreteCategory.bijective_of_isIso (S.map H.fromTildeΓ)).1)
  change Function.Surjective f
  let M := (moduleSpecΓFunctor (R := B)).obj G
  let N := (moduleSpecΓFunctor (R := B)).obj H
  -- Mathlib identifies the stalks of the reconstructed sheaves with localizations.
  have hM (P : Ideal B) [P.IsMaximal] : IsLocalizedModule.AtPrime P
      (tilde.toStalk M (⟨P, inferInstance⟩ : PrimeSpectrum B)).hom :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      M (⟨P, inferInstance⟩ : PrimeSpectrum B)
  have hN (P : Ideal B) [P.IsMaximal] : IsLocalizedModule.AtPrime P
      (tilde.toStalk N (⟨P, inferInstance⟩ : PrimeSpectrum B)).hom :=
    tilde.instIsLocalizedModuleCarrierCarrierOfCarrierStalkAbPresheafPrimeComplAsIdealHomToStalk
      N (⟨P, inferInstance⟩ : PrimeSpectrum B)
  apply @surjective_of_isLocalized_maximal B M N _ _ _ _ _
    (fun P _ => ((tilde M).presheaf.stalk
      (⟨P, inferInstance⟩ : PrimeSpectrum B))) _ _
    (fun P _ => (tilde.toStalk M
      (⟨P, inferInstance⟩ : PrimeSpectrum B)).hom) hM
    (fun P _ => ((tilde N).presheaf.stalk
      (⟨P, inferInstance⟩ : PrimeSpectrum B))) _ _
    (fun P _ => (tilde.toStalk N
      (⟨P, inferInstance⟩ : PrimeSpectrum B)).hom) hN
    f.hom
  intro P hP
  let x : Spec B := ⟨P, inferInstance⟩
  -- Identify the actual stalk map with the localized linear map using germs.
  let k : (tilde M).presheaf.stalk x ⟶ (tilde N).presheaf.stalk x :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (tilde.map f).mapPresheaf
  have hk_smul : ∀ (r : B) (z : (tilde M).presheaf.stalk x), k (r • z) = r • k z := by
    intro r z
    obtain ⟨U, hxU, s, rfl⟩ := (tilde M).presheaf.exists_germ_eq z
    have hg (L : ModuleCat B) (t : Γ(tilde L, U)) :
        (tilde L).presheaf.germ U x hxU (r • t) =
          r • (tilde L).presheaf.germ U x hxU t := by
      change _ = StructureSheaf.toStalk B x r •
        TopCat.Presheaf.germ (moduleStructurePresheaf B L).presheaf U x hxU t
      erw [← StructureSheaf.algebraMap_germ_apply U x hxU]
      refine Eq.trans ?_ (PresheafOfModules.germ_smul (moduleStructurePresheaf B L) x U hxU
        (algebraMap B Γ(Spec B, U) r) t)
      congr 1
    rw [← hg M s]
    change ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (tilde.map f).mapPresheaf)
      ((tilde M).presheaf.germ U x hxU (r • s)) = _
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    change (tilde N).presheaf.germ U x hxU
      (((modulesSpecToSheaf.map (tilde.map f)).hom.app (op U)) (r • s)) = _
    erw [map_smul, hg N]
    congr 1
    exact (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU
      (tilde.map f).mapPresheaf s).symm
  let kₗ : (tilde M).presheaf.stalk x →ₗ[B] (tilde N).presheaf.stalk x :=
    { __ := k.hom, map_smul' := hk_smul }
  have heq : IsLocalizedModule.map P.primeCompl
      (tilde.toStalk M x).hom (tilde.toStalk N x).hom f.hom = kₗ := by
    apply IsLocalizedModule.linearMap_ext P.primeCompl (tilde.toStalk M x).hom
      (tilde.toStalk N x).hom
    ext m
    dsimp only [LinearMap.comp_apply]
    rw [IsLocalizedModule.map_apply]
    change StructureSheaf.toStalkₗ B N x (f m) =
      k (StructureSheaf.toStalkₗ B M x m)
    change (tilde N).presheaf.germ ⊤ x trivial
        (StructureSheaf.toOpenₗ B N ⊤ (f m)) =
      ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map (tilde.map f).mapPresheaf)
        ((tilde M).presheaf.germ ⊤ x trivial (StructureSheaf.toOpenₗ B M ⊤ m))
    erw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
    have ht := congrArg (fun q => q m) (tilde.toOpen_map_app f ⊤)
    exact congrArg ((tilde N).presheaf.germ ⊤ x trivial) ht.symm
  rw [heq]
  exact hs x

end HodgeAtoms
