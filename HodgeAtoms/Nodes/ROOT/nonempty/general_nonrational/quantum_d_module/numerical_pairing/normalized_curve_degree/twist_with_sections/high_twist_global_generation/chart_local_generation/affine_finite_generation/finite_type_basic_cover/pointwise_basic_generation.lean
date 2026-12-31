module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation.affine_qc_sections_surjective
public import Mathlib.AlgebraicGeometry.Modules.Tilde

public section

universe u

open CategoryTheory AlgebraicGeometry Opposite AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.normalized_curve_degree.twist_with_sections.high_twist_global_generation.chart_local_generation.affine_finite_generation.finite_type_basic_cover.pointwise_basic_generation"]
theorem pointwise_basic_generation
    (X : Scheme.{u}) (U : X.Opens) (hU : IsAffineOpen U)
    (F : X.Modules) [F.IsQuasicoherent]
    (hF : ∀ y : X, ∃ (W : X.Opens) (_hy : (y : X) ∈ W) (r : ℕ)
      (s : Fin r → (F.restrict W.ι).sections),
      ∀ z : W,
        Function.Surjective
          ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} z).map
            (AlgebraicGeometry.Scheme.Modules.Hom.mapPresheaf
              ((SheafOfModules.freeHomEquiv (F.restrict W.ι) (I := ULift.{u} (Fin r))).symm
                (fun i => s i.down))))) :
    ∀ x : U, ∃ f : Γ(X, U),
      (x : X) ∈ X.basicOpen f ∧
        Module.Finite Γ(X, X.basicOpen f) Γ(F, X.basicOpen f) := by
  intro x
  obtain ⟨W, hxW, r, s, hs⟩ := hF (x : X)
  have hxIntersect : (x : X) ∈ W ⊓ U := ⟨hxW, x.2⟩
  obtain ⟨f, hf, hxf⟩ :=
    hU.exists_basicOpen_le (V := W ⊓ U) ⟨(x : X), hxIntersect⟩ x.2
  let V : X.Opens := X.basicOpen f
  have hVW : V ≤ W := hf.trans inf_le_left
  have hVU : V ≤ U := hf.trans inf_le_right
  have hVaff : IsAffineOpen V := by
    dsimp [V]
    exact hU.basicOpen f
  let B : CommRingCat.{u} := Γ(X, V)
  let e : V.toScheme ≅ Spec B := hVaff.isoSpec
  let k : Spec B ⟶ W.toScheme := e.inv ≫ X.homOfLE hVW
  have : IsOpenImmersion k := by
    dsimp [k]
    infer_instance
  let SW : W.toScheme.Modules :=
    SheafOfModules.free (R := W.toScheme.ringCatSheaf) (ULift.{u} (Fin r))
  let αW : SW ⟶ F.restrict W.ι :=
    (SheafOfModules.freeHomEquiv (F.restrict W.ι) (I := ULift.{u} (Fin r))).symm
      (fun i => s i.down)
  let G : (Spec B).Modules :=
    SheafOfModules.free (R := (Spec B).ringCatSheaf) (ULift.{u} (Fin r))
  let H : (Spec B).Modules :=
    (Scheme.Modules.restrictFunctor k).obj (F.restrict W.ι)
  have hFW : (F.restrict W.ι).IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor W.ι F
  let := hFW
  have hH : H.IsQuasicoherent := by
    dsimp [H]
    exact Scheme.Modules.isQuasicoherent_restrictFunctor k (F.restrict W.ι)
  let := hH
  have hG : G.IsQuasicoherent := by
    dsimp [G]
    exact (SheafOfModules.isQuasicoherent (Spec B).ringCatSheaf).prop_of_iso
      (AlgebraicGeometry.tildeFinsupp (R := B) (ULift.{u} (Fin r))) inferInstance
  let := hG
  let αR : (Scheme.Modules.restrictFunctor k).obj SW ⟶ H :=
    (Scheme.Modules.restrictFunctor k).map αW
  have hpres : CategoryTheory.Limits.PreservesColimitsOfShape.{u, u, u, u, u + 1, u + 1}
      (Discrete (ULift.{u} (Fin r))) (Scheme.Modules.restrictFunctor k) :=
    (Scheme.Modules.restrictAdjunction k).leftAdjoint_preservesColimits.preservesColimitsOfShape
  let eFree : G ≅ (Scheme.Modules.restrictFunctor k).obj SW :=
    @SheafOfModules.mapFreeIso _ _ _ _ _ _ _ _ _ _ _ _
      (Scheme.Modules.restrictFunctor k) (ULift.{u} (Fin r)) hpres
      (Scheme.Modules.restrictUnitIso k).symm
  let α : G ⟶ H := eFree.hom ≫ αR
  have hαR : ∀ p : Spec B,
      Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p).map
          (Scheme.Modules.Hom.mapPresheaf αR)) := by
    intro p
    let η := Scheme.Modules.restrictStalkNatIso (f := k) p
    let sα := (toPresheaf W.toScheme ⋙ TopCat.Presheaf.stalkFunctor _ (k p)).map αW
    let sα' := ((restrictFunctor k) ⋙ toPresheaf (Spec B) ⋙
      TopCat.Presheaf.stalkFunctor _ p).map αW
    have horig : Function.Surjective (sα : _ → _) := hs (k p)
    have hcomp : Function.Surjective (η.hom.app SW ≫ sα : _ → _) := by
      change Function.Surjective (sα ∘ η.hom.app SW)
      exact horig.comp (ConcreteCategory.bijective_of_isIso (η.hom.app SW)).2
    have hcomp' : Function.Surjective (sα' ≫ η.hom.app (F.restrict W.ι) : _ → _) := by
      rw [η.hom.naturality αW]
      exact hcomp
    have hs' : Function.Surjective (sα' : _ → _) :=
      Function.Surjective.of_comp_left hcomp'
        (ConcreteCategory.bijective_of_isIso (η.hom.app (F.restrict W.ι))).1
    change Function.Surjective (sα' : _ → _)
    exact hs'
  have hα : ∀ p : Spec B,
      Function.Surjective
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p).map
          (Scheme.Modules.Hom.mapPresheaf α)) := by
    intro p
    let stalk := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} p
    let : IsIso eFree.hom := Iso.isIso_hom eFree
    let : IsIso (eFree.hom.mapPresheaf) :=
      Functor.map_isIso (toPresheaf (Spec B)) eFree.hom
    let : IsIso (stalk.map eFree.hom.mapPresheaf) :=
      Functor.map_isIso stalk eFree.hom.mapPresheaf
    have he : Function.Bijective (stalk.map eFree.hom.mapPresheaf) :=
      ConcreteCategory.bijective_of_isIso _
    have hαeq : α.mapPresheaf = eFree.hom.mapPresheaf ≫ αR.mapPresheaf := by
      dsimp only [α, Scheme.Modules.Hom.mapPresheaf]
      rw [Functor.map_comp]
      rfl
    rw [hαeq, stalk.map_comp]
    exact (hαR p).comp he.2
  have hsections := affine_qc_sections_surjective B G H α hα (1 : B)
  let M : ModuleCat B := ModuleCat.of B (ULift.{u} (Fin r) →₀ B)
  let eGtilde : G ≅ AlgebraicGeometry.tilde M :=
    (AlgebraicGeometry.tildeFinsupp (R := B) (ULift.{u} (Fin r))).symm
  let eGsections : (AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj G ≅ M :=
    (AlgebraicGeometry.moduleSpecΓFunctor (R := B)).mapIso eGtilde ≪≫
      ((AlgebraicGeometry.tilde.toTildeΓNatIso (R := B)).app M).symm
  have hGsectionsFinite : Module.Finite B Γ(G, ⊤) := by
    change Module.Finite B ↑((AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj G)
    exact Module.Finite.of_surjective (ModuleCat.homEquiv eGsections.inv)
      (ConcreteCategory.bijective_of_isIso eGsections.inv).2
  let : Module.Finite B ↑((AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj G) :=
    hGsectionsFinite
  have hHsectionsFinite : Module.Finite B Γ(H, ⊤) := by
    let αΓ := (AlgebraicGeometry.moduleSpecΓFunctor (R := B)).map α
    have htop : Function.Surjective (ModuleCat.homEquiv αΓ) := by
      change Function.Surjective (α.app (⊤ : (Spec B).Opens))
      rw [PrimeSpectrum.basicOpen_one (R := B)] at hsections
      exact hsections
    change Module.Finite B ↑((AlgebraicGeometry.moduleSpecΓFunctor (R := B)).obj H)
    exact Module.Finite.of_surjective (ModuleCat.homEquiv αΓ) htop
  refine ⟨f, hxf, ?_⟩
  let T : W.toScheme.Opens := k ''ᵁ ⊤
  let σ : B →+* Γ(W.toScheme, T) :=
    (k.appIso ⊤).inv.hom.comp (Scheme.ΓSpecIso B).inv.hom
  let φ : Γ(H, ⊤) →ₛₗ[σ] Γ(F.restrict W.ι, T) :=
    { toFun := (F.restrict W.ι).restrictAppIso k ⊤ |>.hom
      map_add' := map_add _
      map_smul' := fun _ _ => rfl }
  have := hHsectionsFinite
  have hTfinite : Module.Finite Γ(W.toScheme, T) Γ(F.restrict W.ι, T) :=
    Module.Finite.of_surjective φ
      (ConcreteCategory.bijective_of_isIso ((F.restrict W.ι).restrictAppIso k ⊤).hom).2
  let τ : Γ(W.toScheme, T) →+* Γ(X, W.ι ''ᵁ T) := (W.ι.appIso T).inv.hom
  let ψ : Γ(F.restrict W.ι, T) →ₛₗ[τ] Γ(F, W.ι ''ᵁ T) :=
    { toFun := (F.restrictAppIso W.ι T).hom
      map_add' := map_add _
      map_smul' := fun _ _ => rfl }
  have := hTfinite
  have hfinite : Module.Finite Γ(X, W.ι ''ᵁ T) Γ(F, W.ι ''ᵁ T) :=
    Module.Finite.of_surjective ψ
      (ConcreteCategory.bijective_of_isIso (F.restrictAppIso W.ι T).hom).2
  have hImage : W.ι ''ᵁ T = V := by
    dsimp only [T]
    rw [← Scheme.Hom.comp_image]
    have hk : k ≫ W.ι = e.inv ≫ V.ι := by
      simp [k, Category.assoc]
    rw [Scheme.Hom.image_top_eq_opensRange]
    simp only [hk, Scheme.Hom.opensRange_comp_of_isIso]
    simp
  change Module.Finite Γ(X, V) Γ(F, V)
  exact hImage ▸ hfinite

end HodgeAtoms
