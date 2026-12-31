module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2
import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.lax_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.scalar_extension_oplax_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso.geometric_inverse_image_oplax_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_triangles

@[expose] public section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

attribute [local irreducible] SheafOfModules.pullback SheafOfModules.pushforward
  moduleDirectImage moduleInverseImage

private theorem isIso_oplax_mates_of_obj_eq :
    ∀ {A B : Type (w + 1)} [Category.{w} A] [Category.{w} B]
      [MonoidalCategory A] [MonoidalCategory B]
      {F : A ⥤ B} {G G' : B ⥤ A} (a : F ⊣ G) (a' : F ⊣ G')
      [G.LaxMonoidal] [G'.LaxMonoidal]
      (h : ∀ X, G.obj X = G'.obj X)
      (_ : (∀ M, a'.unit.app M = a.unit.app M ≫ eqToHom (h (F.obj M))) ∧
        ∀ N, a'.counit.app N = F.map (eqToHom (h N).symm) ≫ a.counit.app N)
      (_ : Functor.LaxMonoidal.ε G' = Functor.LaxMonoidal.ε G ≫ eqToHom (h (𝟙_ B)) ∧
        ∀ X Y, Functor.LaxMonoidal.μ G' X Y =
        (eqToHom (h X).symm ⊗ₘ eqToHom (h Y).symm) ≫
          Functor.LaxMonoidal.μ G X Y ≫ eqToHom (h (X ⊗ Y)))
      (_ : IsIso (a.leftAdjointOplaxMonoidal).η ∧
        ∀ M N, IsIso ((a.leftAdjointOplaxMonoidal).δ M N)),
      IsIso (a'.leftAdjointOplaxMonoidal).η ∧
        ∀ M N, IsIso ((a'.leftAdjointOplaxMonoidal).δ M N) := by
  intro A B _ _ _ _ F G G' a a' _ _ h ⟨hu, hc⟩ ⟨he, hμ⟩ ⟨hη, hδ⟩
  refine ⟨?_, ?_⟩
  · have hη_tr : (a'.leftAdjointOplaxMonoidal).η = (a.leftAdjointOplaxMonoidal).η := by
      simp only [Adjunction.leftAdjointOplaxMonoidal_η, Adjunction.homEquiv_counit]
      rw [he, hc, Functor.map_comp, Category.assoc,
        ← Category.assoc (F.map (eqToHom _)), ← Functor.map_comp,
        eqToHom_trans, eqToHom_refl, Functor.map_id, Category.id_comp]
    rw [hη_tr]
    exact hη
  · intro M N
    have hδ_tr : (a'.leftAdjointOplaxMonoidal).δ M N = (a.leftAdjointOplaxMonoidal).δ M N := by
      simp only [Adjunction.leftAdjointOplaxMonoidal_δ, Adjunction.homEquiv_counit]
      rw [hu, hu, hμ, hc]
      have hten :
          ((a.unit.app M ≫ eqToHom (h (F.obj M))) ⊗ₘ
            (a.unit.app N ≫ eqToHom (h (F.obj N)))) ≫
          (eqToHom (h (F.obj M)).symm ⊗ₘ eqToHom (h (F.obj N)).symm) =
          a.unit.app M ⊗ₘ a.unit.app N := by
        rw [← tensorHom_comp_tensorHom]
        simp
      rw [← Category.assoc ((_ ≫ _) ⊗ₘ (_ ≫ _)), hten, ← Category.assoc, ← Functor.map_comp]
      simp
    rw [hδ_tr]
    exact hδ M N

private theorem isIso_oplax_mates_of_comp :
    ∀ {A B E : Type (w + 1)} [Category.{w} A] [Category.{w} B] [Category.{w} E]
      [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory E]
      {F : A ⥤ E} {F₁ : A ⥤ B} {G₁ : B ⥤ A} {F₂ : B ⥤ E} {G₂ : E ⥤ B}
      (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (a : F ⊣ (G₂ ⋙ G₁))
      [G₁.LaxMonoidal] [G₂.LaxMonoidal]
      (_ : F = F₁ ⋙ F₂)
      (_ : HEq a (a₁.comp a₂))
      (_ : IsIso (a₁.leftAdjointOplaxMonoidal).η)
      (_ : ∀ M N, IsIso ((a₁.leftAdjointOplaxMonoidal).δ M N))
      (_ : IsIso (a₂.leftAdjointOplaxMonoidal).η)
      (_ : ∀ M N, IsIso ((a₂.leftAdjointOplaxMonoidal).δ M N)),
      IsIso (a.leftAdjointOplaxMonoidal).η ∧
        ∀ M N, IsIso ((a.leftAdjointOplaxMonoidal).δ M N) := by
  intro A B E _ _ _ _ _ _ F F₁ G₁ F₂ G₂ a₁ a₂ a _ _ hF ha h₁η h₁δ h₂η h₂δ
  subst hF
  cases ha
  let _ := a₁.leftAdjointOplaxMonoidal
  let _ := a₂.leftAdjointOplaxMonoidal
  refine ⟨?_, ?_⟩
  · have hη_comp : ((a₁.comp a₂).leftAdjointOplaxMonoidal).η =
        Functor.OplaxMonoidal.η (F₁ ⋙ F₂) := by
      rw [Adjunction.leftAdjointOplaxMonoidal_η, Adjunction.homEquiv_counit]
      exact (a₁.comp a₂).map_ε_comp_counit_app_unit
    rw [hη_comp, Functor.OplaxMonoidal.comp_η]
    exact IsIso.comp_isIso
  · intro X Y
    have hδ_comp : ((a₁.comp a₂).leftAdjointOplaxMonoidal).δ X Y =
        Functor.OplaxMonoidal.δ (F₁ ⋙ F₂) X Y := by
      apply ((a₁.comp a₂).homEquiv _ _).injective
      rw [Adjunction.leftAdjointOplaxMonoidal_δ, Equiv.apply_symm_apply,
        Adjunction.homEquiv_unit, (a₁.comp a₂).unit_app_tensor_comp_map_δ]
    rw [hδ_comp, Functor.OplaxMonoidal.comp_δ]
    have := h₁δ X Y
    have := h₂δ (F₁.obj X) (F₁.obj Y)
    exact IsIso.comp_isIso

private theorem isIso_oplax_mates_pullbackComp
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI := moduleDirectImageLaxMonoidal R ((ringedInverseImage φ.geometric).obj R)
      { geometric := φ.geometric, structureMap := 𝟙 _ }
    let a := modulePullbackCompAdjunction R S φ
    IsIso a.leftAdjointOplaxMonoidal.η ∧
      ∀ M N, IsIso (a.leftAdjointOplaxMonoidal.δ M N) := by
  set_option linter.style.haveILetI false in
  letI : (PresheafOfModules.pushforward.{w} (F := 𝟭 D) (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D) (modulePullbackRingMap φ).hom)
  letI : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  letI : (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) }).LaxMonoidal :=
    moduleDirectImageLaxMonoidal R ((ringedInverseImage φ.geometric).obj R)
      { geometric := φ.geometric, structureMap := 𝟙 _ }
  let φ₀ : RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R) :=
    { geometric := φ.geometric, structureMap := 𝟙 _ }
  have hgeom := moduleInverseImageOplaxMonoidalIsIso R S φ
  refine isIso_oplax_mates_of_comp (moduleInverseImageDirectImageAdjunction φ₀)
    (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))
    (modulePullbackCompAdjunction R S φ) rfl HEq.rfl hgeom.1 hgeom.2 ?_ ?_
  · haveI : (𝟭 D).IsRightAdjoint := (Adjunction.id (C := D)).isRightAdjoint
    haveI : (𝟭 D).Final := Functor.final_of_isRightAdjoint (𝟭 D)
    change IsIso (Functor.OplaxMonoidal.η (SheafOfModules.pullback.{w} (modulePullbackRingMap φ)))
    rw [SheafOfModules.pullback_η]
    infer_instance
  · intro M N
    exact sheafScalarExtensionOplaxTensorIsIso
      ((ringedInverseImage φ.geometric).obj R) S (modulePullbackRingMap φ) M N

private theorem modulePullbackAdjunctionComponents
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    let a := modulePullbackCompAdjunction R S φ
    let a' := modulePullbackDirectImageAdjunction R S φ
    let h := modulePullbackDirectImageComparisonObj φ
    (∀ M, a'.unit.app M = a.unit.app M ≫ eqToHom (h ((modulePullback R S φ).obj M))) ∧
      ∀ N, a'.counit.app N =
        (modulePullback R S φ).map (eqToHom (h N).symm) ≫ a.counit.app N := by
  refine ⟨fun M => ?_, fun N => ?_⟩
  · dsimp only [modulePullbackDirectImageAdjunction]
    rw [Adjunction.mkOfUnitCounit_unit]
    exact modulePullbackDirectImageUnitApp_eq R S φ M
  · dsimp only [modulePullbackDirectImageAdjunction]
    rw [Adjunction.mkOfUnitCounit_counit]
    exact modulePullbackDirectImageCounitApp_eq R S φ N

/-- For every morphism of small ringed topoi φ : (Sh(D,K),S) → (Sh(C,J),R), the oplax monoidal unit morphism η and tensor comparison morphisms δ M N on modulePullback R S φ obtained as the mate of moduleDirectImageLaxMonoidal under modulePullbackDirectImageAdjunction are isomorphisms. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child3_oplax_is_iso"]
theorem modulePullbackOplaxMonoidalIsIso
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S) :
    letI := moduleDirectImageLaxMonoidal R S φ
    letI : (modulePullback R S φ).OplaxMonoidal :=
      (modulePullbackDirectImageAdjunction R S φ).leftAdjointOplaxMonoidal
    IsIso (Functor.OplaxMonoidal.η (modulePullback R S φ)) ∧
      ∀ M N : SheafOfModules.{w} (ringCatSheaf R),
        IsIso (Functor.OplaxMonoidal.δ (modulePullback R S φ) M N) := by
  refine @isIso_oplax_mates_of_obj_eq _ _ _ _ _ _
    (modulePullback R S φ) _ (moduleDirectImage φ)
    (modulePullbackCompAdjunction R S φ) (modulePullbackDirectImageAdjunction R S φ)
    (@Functor.LaxMonoidal.comp _ _ _ _ _ _ _ _ _
      (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ))
      (moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ })
      (SheafOfModules.pushforwardLaxMonoidal (modulePullbackRingMap φ))
      (moduleDirectImageLaxMonoidal R ((ringedInverseImage φ.geometric).obj R)
        { geometric := φ.geometric, structureMap := 𝟙 _ }))
    (moduleDirectImageLaxMonoidal R S φ)
    (modulePullbackDirectImageComparisonObj φ)
    (modulePullbackAdjunctionComponents R S φ) ?_ ?_
  · as_aux_lemma =>
      exact moduleDirectImageLaxComparison R S φ
  · as_aux_lemma =>
      exact isIso_oplax_mates_pullbackComp R S φ

end CategoryTheory.Sheaf
