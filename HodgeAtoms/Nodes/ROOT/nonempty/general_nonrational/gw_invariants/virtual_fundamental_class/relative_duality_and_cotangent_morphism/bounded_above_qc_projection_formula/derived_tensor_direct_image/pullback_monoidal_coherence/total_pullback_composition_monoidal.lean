module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child4_totalPullbackCompositionComparison_tensor_flatKFlatImage
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import TauCeti.CategoryTheory.Monoidal.NaturalTransformation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_monoidal_coherence.child3_public.totalPullbackCompositionComparison

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

attribute [local instance]
  derived_monoidal_structure
  derived_symmetric_monoidal_tensor
  flatCochainLocalization
  flatKFlatCochainPullbackMonoidal
  totalLeftPullbackFlatKFlatLifting

/-- Let C, D, and B be categories with Grothendieck topologies J, K, and H. Assume J, K, and H satisfy HasSheafCompose for the forgetful functor from commutative rings to rings, and assume HasWeakSheafify and WEqualsLocallyBijective for additive commutative groups. Let R, S, and T be sheaves of commutative rings on these sites, and let f : R -> S and g : S -> T be composable ringed-topos morphisms. Assume the derived categories of module sheaves over R, S, and T exist, and that each of the ordinary pullbacks along f, g, and the composite RingedToposMorphism.comp f g is additive and has a left derived functor. Then the selected total derived pullback comparison from pullback along the composite to the composite of the pullbacks is a monoidal natural isomorphism. The composite functor carries the induced composite monoidal structure. -/
@[blueprint "total_pullback_composition_monoidal"]
theorem totalPullbackCompositionComparison_monoidal_naturality :
    ∀ {C D B : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} B]
        {J : GrothendieckTopology C} {K : GrothendieckTopology D} {H : GrothendieckTopology B}
        [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [H.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
        [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
        [HasWeakSheafify H AddCommGrpCat.{w}] [H.WEqualsLocallyBijective AddCommGrpCat.{w}]
        {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}} {T : Sheaf H CommRingCat.{w}}
        (f : RingedToposMorphism R S) (g : RingedToposMorphism S T)
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf S))]
        [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
        [(modulePullback R S f).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R S f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback S T g).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback S T g).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))]
        [(modulePullback R T (RingedToposMorphism.comp f g)).Additive]
        [Functor.HasLeftDerivedFunctor
          ((modulePullback R T (RingedToposMorphism.comp f g)).mapHomotopyCategory
            (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
          (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))],
        letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
          (pullback_symmetric_monoidal R S f).toLaxMonoidal;
        letI : (ringedToposTotalLeftPullback S T g).LaxMonoidal :=
          (pullback_symmetric_monoidal S T g).toLaxMonoidal;
        @NatTrans.IsMonoidal
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))) inferInstance inferInstance
          (ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g))
          ((ringedToposTotalLeftPullback R S f) ⋙ (ringedToposTotalLeftPullback S T g))
          (totalPullbackCompositionComparison f g).hom
          (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
        inferInstance := by
  intro C D B instC instD instB J K H hasComposeJ hasComposeK hasComposeH
    weakJ locallyBijJ weakK locallyBijK weakH locallyBijH R S T f g
    derivedR derivedS derivedT additiveRS leftDerivedRS additiveST leftDerivedST
    additiveRT leftDerivedRT
  letI : (ringedToposTotalLeftPullback R S f).LaxMonoidal :=
    (pullback_symmetric_monoidal R S f).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback S T g).LaxMonoidal :=
    (pullback_symmetric_monoidal S T g).toLaxMonoidal
  letI : (ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g)).LaxMonoidal :=
    (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
  have hMonoidal :
      @NatTrans.IsMonoidal
        (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
        (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))) inferInstance inferInstance
        (ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g))
        ((ringedToposTotalLeftPullback R S f) ⋙ (ringedToposTotalLeftPullback S T g))
        (totalPullbackCompositionComparison f g).hom
        (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
        inferInstance := by
    letI : IsIso ((totalPullbackCompositionComparison f g).hom.app
        (MonoidalCategoryStruct.tensorUnit
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))))) :=
      NatIso.hom_app_isIso (totalPullbackCompositionComparison f g) _
    have hEpi : Epi ((totalPullbackCompositionComparison f g).hom.app
        (MonoidalCategoryStruct.tensorUnit
          (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))))) := by
      infer_instance
    refine @NatTrans.IsMonoidal.of_tensor
      (DerivedCategory (SheafOfModules.{w} (ringCatSheaf R))) inferInstance inferInstance
      (DerivedCategory (SheafOfModules.{w} (ringCatSheaf T))) inferInstance inferInstance
      (ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g))
      ((ringedToposTotalLeftPullback R S f) ⋙ (ringedToposTotalLeftPullback S T g))
      (pullback_symmetric_monoidal R T (RingedToposMorphism.comp f g)).toLaxMonoidal
      inferInstance (totalPullbackCompositionComparison f g).hom hEpi ?_
    let AR := SheafOfModules.{w} (ringCatSheaf R)
    let PR : ObjectProperty (HomotopyCategory AR (ComplexShape.up ℤ)) :=
      fun X => CochainComplex.IsKFlat X.as ∧ ∀ n, Flat R (X.as.X n)
    let qR : CochainComplex AR ℤ ⥤ HomotopyCategory AR (ComplexShape.up ℤ) :=
      HomotopyCategory.quotient AR (ComplexShape.up ℤ)
    let PcR := PR.inverseImage qR
    let qpR : PcR.FullSubcategory ⥤ PR.FullSubcategory :=
      PR.lift (PcR.ι ⋙ qR) (fun X => X.property)
    let LR := qpR ⋙ PR.ι ⋙ DerivedCategory.Qh
    let WR := (HomologicalComplex.quasiIso AR (ComplexShape.up ℤ)).inverseImage PcR.ι
    haveI : LR.IsLocalization WR := flatCochainLocalization R
    let F := ringedToposTotalLeftPullback R T (RingedToposMorphism.comp f g)
    let G := (ringedToposTotalLeftPullback R S f) ⋙
      (ringedToposTotalLeftPullback S T g)
    let τ : F ⟶ G := (totalPullbackCompositionComparison f g).hom
    have hImage : ∀ x y : PcR.FullSubcategory,
        Functor.LaxMonoidal.μ F (LR.obj x) (LR.obj y) ≫
            τ.app ((LR.obj x) ⊗ (LR.obj y)) =
          (τ.app (LR.obj x) ⊗ₘ τ.app (LR.obj y)) ≫
            Functor.LaxMonoidal.μ G (LR.obj x) (LR.obj y) :=
      totalPullbackCompositionComparison_tensor_flatKFlatImage f g
    have hRedLeft : ∀ (Y : DerivedCategory AR)
        (m : ∀ x : PcR.FullSubcategory,
          Functor.LaxMonoidal.μ F (LR.obj x) Y ≫
              τ.app (LR.obj x ⊗ Y) =
            (τ.app (LR.obj x) ⊗ₘ τ.app Y) ≫
              Functor.LaxMonoidal.μ G (LR.obj x) Y),
        ∀ X : DerivedCategory AR,
          Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y) =
            (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y := by
      intro Y m X
      let α : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ G :=
        { app := fun X => Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)
          naturality := by
            intro X X' u
            change (F.map u ▷ F.obj Y) ≫ Functor.LaxMonoidal.μ F X' Y ≫
                τ.app (X' ⊗ Y) =
              (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫ G.map (u ▷ Y)
            have hμ := Functor.LaxMonoidal.μ_natural_left (F := F) u Y
            have hτ := τ.naturality (u ▷ Y)
            calc
              (F.map u ▷ F.obj Y) ≫ Functor.LaxMonoidal.μ F X' Y ≫
                  τ.app (X' ⊗ Y) =
                Functor.LaxMonoidal.μ F X Y ≫ F.map (u ▷ Y) ≫
                  τ.app (X' ⊗ Y) := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => t ≫ τ.app (X' ⊗ Y)) hμ
              _ = (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫
                  G.map (u ▷ Y) := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => Functor.LaxMonoidal.μ F X Y ≫ t) hτ }
      let β : F ⋙ tensorRight (F.obj Y) ⟶ tensorRight Y ⋙ G :=
        { app := fun X => (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y
          naturality := by
            intro X X' u
            change (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) ≫
                Functor.LaxMonoidal.μ G X' Y =
              ((τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y) ≫
                G.map (u ▷ Y)
            have hTensor : (F.map u ▷ F.obj Y) ≫
                  (τ.app X' ⊗ₘ τ.app Y) =
                (τ.app X ⊗ₘ τ.app Y) ≫ (G.map u ▷ G.obj Y) := by
              have hF : F.map u ▷ F.obj Y = F.map u ⊗ₘ 𝟙 (F.obj Y) := by
                simp [MonoidalCategory.tensorHom_def]
              have hG : G.map u ▷ G.obj Y = G.map u ⊗ₘ 𝟙 (G.obj Y) := by
                simp [MonoidalCategory.tensorHom_def]
              have htensor : (F.map u ⊗ₘ 𝟙 (F.obj Y)) ≫
                  (τ.app X' ⊗ₘ τ.app Y) =
                (τ.app X ⊗ₘ τ.app Y) ≫
                  (G.map u ⊗ₘ 𝟙 (G.obj Y)) := by
                simp only [MonoidalCategory.tensorHom_comp_tensorHom,
                  τ.naturality, Category.id_comp, Category.comp_id]
              rw [hF, hG]
              exact htensor
            have hμ := Functor.LaxMonoidal.μ_natural_left (F := G) u Y
            calc
              (F.map u ▷ F.obj Y) ≫ (τ.app X' ⊗ₘ τ.app Y) ≫
                  Functor.LaxMonoidal.μ G X' Y =
                (τ.app X ⊗ₘ τ.app Y) ≫ (G.map u ▷ G.obj Y) ≫
                  Functor.LaxMonoidal.μ G X' Y := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => t ≫ Functor.LaxMonoidal.μ G X' Y) hTensor
              _ = ((τ.app X ⊗ₘ τ.app Y) ≫
                  Functor.LaxMonoidal.μ G X Y) ≫ G.map (u ▷ Y) := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => (τ.app X ⊗ₘ τ.app Y) ≫ t) hμ }
      have hαβ : α = β := Localization.natTrans_ext LR WR (fun x => m x)
      exact NatTrans.congr_app hαβ X
    have hRedRight : ∀ (X : DerivedCategory AR)
        (m : ∀ y : PcR.FullSubcategory,
          Functor.LaxMonoidal.μ F X (LR.obj y) ≫
              τ.app (X ⊗ LR.obj y) =
            (τ.app X ⊗ₘ τ.app (LR.obj y)) ≫
              Functor.LaxMonoidal.μ G X (LR.obj y)),
        ∀ Y : DerivedCategory AR,
          Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y) =
            (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y := by
      intro X m Y
      let α : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
        { app := fun Y => Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)
          naturality := by
            intro Y Y' u
            change (F.obj X ◁ F.map u) ≫ Functor.LaxMonoidal.μ F X Y' ≫
                τ.app (X ⊗ Y') =
              (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫ G.map (X ◁ u)
            have hμ := Functor.LaxMonoidal.μ_natural_right (F := F) X u
            have hτ := τ.naturality (X ◁ u)
            calc
              (F.obj X ◁ F.map u) ≫ Functor.LaxMonoidal.μ F X Y' ≫
                  τ.app (X ⊗ Y') =
                Functor.LaxMonoidal.μ F X Y ≫ F.map (X ◁ u) ≫
                  τ.app (X ⊗ Y') := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => t ≫ τ.app (X ⊗ Y')) hμ
              _ = (Functor.LaxMonoidal.μ F X Y ≫ τ.app (X ⊗ Y)) ≫
                  G.map (X ◁ u) := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => Functor.LaxMonoidal.μ F X Y ≫ t) hτ }
      let β : F ⋙ tensorLeft (F.obj X) ⟶ tensorLeft X ⋙ G :=
        { app := fun Y => (τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y
          naturality := by
            intro Y Y' u
            change (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') ≫
                Functor.LaxMonoidal.μ G X Y' =
              ((τ.app X ⊗ₘ τ.app Y) ≫ Functor.LaxMonoidal.μ G X Y) ≫
                G.map (X ◁ u)
            have hTensor : (F.obj X ◁ F.map u) ≫
                  (τ.app X ⊗ₘ τ.app Y') =
                (τ.app X ⊗ₘ τ.app Y) ≫ (G.obj X ◁ G.map u) := by
              have hF : F.obj X ◁ F.map u = 𝟙 (F.obj X) ⊗ₘ F.map u := by
                simp [MonoidalCategory.tensorHom_def]
              have hG : G.obj X ◁ G.map u = 𝟙 (G.obj X) ⊗ₘ G.map u := by
                simp [MonoidalCategory.tensorHom_def]
              have htensor : (𝟙 (F.obj X) ⊗ₘ F.map u) ≫
                  (τ.app X ⊗ₘ τ.app Y') =
                (τ.app X ⊗ₘ τ.app Y) ≫
                  (𝟙 (G.obj X) ⊗ₘ G.map u) := by
                simp only [MonoidalCategory.tensorHom_comp_tensorHom,
                  τ.naturality, Category.id_comp, Category.comp_id]
              rw [hF, hG]
              exact htensor
            have hμ := Functor.LaxMonoidal.μ_natural_right (F := G) X u
            calc
              (F.obj X ◁ F.map u) ≫ (τ.app X ⊗ₘ τ.app Y') ≫
                  Functor.LaxMonoidal.μ G X Y' =
                (τ.app X ⊗ₘ τ.app Y) ≫ (G.obj X ◁ G.map u) ≫
                  Functor.LaxMonoidal.μ G X Y' := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => t ≫ Functor.LaxMonoidal.μ G X Y') hTensor
              _ = ((τ.app X ⊗ₘ τ.app Y) ≫
                  Functor.LaxMonoidal.μ G X Y) ≫ G.map (X ◁ u) := by
                    simpa only [Category.assoc] using
                      congrArg (fun t => (τ.app X ⊗ₘ τ.app Y) ≫ t) hμ }
      have hαβ : α = β := Localization.natTrans_ext LR WR (fun y => m y)
      exact NatTrans.congr_app hαβ Y
    intro X Y
    exact hRedLeft Y (fun x => hRedRight (LR.obj x) (fun y => hImage x y) Y) X
  exact hMonoidal

end CategoryTheory.Sheaf
