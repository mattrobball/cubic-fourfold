module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.IsMonomialNormalized
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula.api

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- There is a canonical family of maps `𝒪_Y[ℤ^r] ⊗ H ⟶ p_*(p^*H)` for the split torus
projection `p : 𝔾_{m,S}^r ×_S Y ⟶ Y`, natural in `H`, whose `χ`-summand component is the
left unitor on `H` followed by the pullback–direct-image adjoint of multiplication by
the Laurent monomial `χ`. No quasi-coherence is assumed on `H`. The family is uniquely
determined by the component formula. -/
@[blueprint "split_torus_module_projection_canonical_map"]
theorem splitTorusModuleProjectionCanonicalMap_exists {S : Scheme.{u}} (r : ℕ)
    (Y : StackOver S) (hY : IsDeligneMumford Y.X) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let P := (groupSchemeActionProduct T.X Y).X
    let hP := groupSchemeActionProduct_isDeligneMumford T Y hY
    let p : StackInGroupoids.Hom P Y.X := groupSchemeActionProjectionPseudofunctor T.X Y
    let RX := structureSheafCommRing Y.X.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism p hY hP
    let L := dmModulePullback p hY hP
    let R := Sheaf.moduleDirectImage φ
    let a : L ⊣ R := dmModulePullbackAdj p hY hP
    ∃ m : ∀ H : DifferentialStackModules Y.X,
        groupAlgebraSheaf Y.X r ⊗ H ⟶ R.obj (L.obj H),
      (∀ (H : DifferentialStackModules Y.X)
          (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ m H =
          (λ_ H).hom ≫ a.homEquiv H (L.obj H)
            ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H) ≫
              (λ_ (L.obj H)).hom)) ∧
      (∀ {H₁ H₂ : DifferentialStackModules Y.X} (f : H₁ ⟶ H₂),
        (groupAlgebraSheaf Y.X r ◁ f) ≫ m H₂ =
          m H₁ ≫ R.map (L.map f)) ∧
      (∀ m' : ∀ H : DifferentialStackModules Y.X,
          groupAlgebraSheaf Y.X r ⊗ H ⟶ R.obj (L.obj H),
        (∀ (H : DifferentialStackModules Y.X)
            (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
          (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ m' H =
            (λ_ H).hom ≫ a.homEquiv H (L.obj H)
              ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H) ≫
                (λ_ (L.obj H)).hom)) → m' = m) := by
  intro T P hP p RX φ L R a
  set m : ∀ H : DifferentialStackModules Y.X,
      groupAlgebraSheaf Y.X r ⊗ H ⟶ R.obj (L.obj H) := fun H =>
    CategoryTheory.inv (Limits.sigmaComparison (MonoidalCategory.tensorRight H)
        (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          SheafOfModules.unit (ringCatSheaf RX))) ≫
      Limits.Sigma.desc
        (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
          (λ_ H).hom ≫ a.homEquiv H (L.obj H)
            ((λ_ (L.obj H)).inv ≫
              (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫
                (λ_ (L.obj H)).hom)) with hm
  have hcomp : ∀ (H : DifferentialStackModules Y.X)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ m H =
        (λ_ H).hom ≫ a.homEquiv H (L.obj H)
          ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H) ≫
            (λ_ (L.obj H)).hom) := by
    intro H χ
    show (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫
        (CategoryTheory.inv (Limits.sigmaComparison (MonoidalCategory.tensorRight H)
            (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
              SheafOfModules.unit (ringCatSheaf RX))) ≫
          Limits.Sigma.desc
            (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
              (λ_ H).hom ≫ a.homEquiv H (L.obj H)
                ((λ_ (L.obj H)).inv ≫
                  (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫
                    (λ_ (L.obj H)).hom))) = _
    rw [groupAlgebraCoordIncl_def]
    change ((MonoidalCategory.tensorRight H).map
        (Limits.Sigma.ι
          (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            SheafOfModules.unit (ringCatSheaf RX)) ⟨χ⟩)) ≫
      (CategoryTheory.inv (Limits.sigmaComparison (MonoidalCategory.tensorRight H)
          (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            SheafOfModules.unit (ringCatSheaf RX))) ≫
        Limits.Sigma.desc
          (fun i : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
            (λ_ H).hom ≫ a.homEquiv H (L.obj H)
              ((λ_ (L.obj H)).inv ≫
                (splitTorusMonomialMultiplication Y i.down ▷ L.obj H) ≫
                  (λ_ (L.obj H)).hom))) = _
    rw [← Category.assoc, Limits.map_ι_comp_inv_sigmaComparison,
      Limits.Sigma.ι_comp_desc]
  have ht : ∀ {H₁ H₂ : DifferentialStackModules Y.X} (f : H₁ ⟶ H₂)
      (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
      ((λ_ (L.obj H₁)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H₁) ≫
          (λ_ (L.obj H₁)).hom) ≫ L.map f =
        L.map f ≫ ((λ_ (L.obj H₂)).inv ≫
          (splitTorusMonomialMultiplication Y χ ▷ L.obj H₂) ≫ (λ_ (L.obj H₂)).hom) := by
    intro H₁ H₂ f χ
    simp only [Category.assoc, ← MonoidalCategory.leftUnitor_naturality]
    change (λ_ (L.obj H₁)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H₁) ≫
      (𝟙_ (DifferentialStackModules P) ◁ L.map f) ≫ (λ_ (L.obj H₂)).hom = _
    have hex : (𝟙_ (DifferentialStackModules P) ◁ L.map f) ≫
        (splitTorusMonomialMultiplication Y χ ▷ L.obj H₂) =
      (splitTorusMonomialMultiplication Y χ ▷ L.obj H₁) ≫
        (𝟙_ (DifferentialStackModules P) ◁ L.map f) :=
      MonoidalCategory.whisker_exchange _ _
    rw [← Category.assoc (splitTorusMonomialMultiplication Y χ ▷ L.obj H₁)
        (𝟙_ (DifferentialStackModules P) ◁ L.map f) (λ_ (L.obj H₂)).hom, ← hex,
      Category.assoc,
      ← Category.assoc (λ_ (L.obj H₁)).inv (𝟙_ (DifferentialStackModules P) ◁ L.map f)
        ((splitTorusMonomialMultiplication Y χ ▷ L.obj H₂) ≫ (λ_ (L.obj H₂)).hom),
      ← MonoidalCategory.leftUnitor_inv_naturality, Category.assoc]
  have huniq : ∀ m' : ∀ H : DifferentialStackModules Y.X,
        groupAlgebraSheaf Y.X r ⊗ H ⟶ R.obj (L.obj H),
      (∀ (H : DifferentialStackModules Y.X)
          (χ : TauCeti.SplitTorus.characterGroup (Fin r)),
        (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ m' H =
          (λ_ H).hom ≫ a.homEquiv H (L.obj H)
            ((λ_ (L.obj H)).inv ≫ (splitTorusMonomialMultiplication Y χ ▷ L.obj H) ≫
              (λ_ (L.obj H)).hom)) → m' = m := by
    intro m' hm'
    funext H
    refine (cancel_epi (Limits.sigmaComparison
      (MonoidalCategory.tensorRight H)
      (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
        SheafOfModules.unit (ringCatSheaf RX)))).mp ?_
    apply Limits.Sigma.hom_ext
    intro i
    obtain ⟨χ⟩ := i
    simp only [Limits.ι_comp_sigmaComparison_assoc]
    rw [← groupAlgebraCoordIncl_def]
    change (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ _ =
      (groupAlgebraCoordIncl Y.X r χ ▷ H) ≫ _
    rw [hm' H χ, hcomp H χ]
  refine ⟨m, hcomp, ?_, huniq⟩
  intro H₁ H₂ f
  refine (cancel_epi (Limits.sigmaComparison
    (MonoidalCategory.tensorRight H₁)
    (fun _ : ULift.{u + 1} (TauCeti.SplitTorus.characterGroup (Fin r)) =>
      SheafOfModules.unit (ringCatSheaf RX)))).mp ?_
  apply Limits.Sigma.hom_ext
  intro i
  obtain ⟨χ⟩ := i
  simp only [Limits.ι_comp_sigmaComparison_assoc]
  rw [← groupAlgebraCoordIncl_def]
  change (groupAlgebraCoordIncl Y.X r χ ▷ H₁) ≫ _ =
    (groupAlgebraCoordIncl Y.X r χ ▷ H₁) ≫ _
  have hL : (groupAlgebraCoordIncl Y.X r χ ▷ H₁) ≫
        ((groupAlgebraSheaf Y.X r ◁ f) ≫ m H₂) =
      (λ_ H₁).hom ≫ a.homEquiv H₁ (L.obj H₂)
        (L.map f ≫ ((λ_ (L.obj H₂)).inv ≫
          (splitTorusMonomialMultiplication Y χ ▷ L.obj H₂) ≫
            (λ_ (L.obj H₂)).hom)) := by
    have hex : (SheafOfModules.unit (ringCatSheaf RX) ◁ f) ≫
        (groupAlgebraCoordIncl Y.X r χ ▷ H₂) =
      (groupAlgebraCoordIncl Y.X r χ ▷ H₁) ≫ (groupAlgebraSheaf Y.X r ◁ f) :=
      MonoidalCategory.whisker_exchange _ _
    have hlam : (SheafOfModules.unit (ringCatSheaf RX) ◁ f) ≫ (λ_ H₂).hom =
        (λ_ H₁).hom ≫ f :=
      MonoidalCategory.leftUnitor_naturality f
    rw [← Category.assoc, ← hex, Category.assoc,
      hcomp H₂ χ, ← Category.assoc, hlam,
      Category.assoc, ← a.homEquiv_naturality_left]
  have hR : (groupAlgebraCoordIncl Y.X r χ ▷ H₁) ≫
        (m H₁ ≫ R.map (L.map f)) =
      (λ_ H₁).hom ≫ a.homEquiv H₁ (L.obj H₂)
        (L.map f ≫ ((λ_ (L.obj H₂)).inv ≫
          (splitTorusMonomialMultiplication Y χ ▷ L.obj H₂) ≫
            (λ_ (L.obj H₂)).hom)) := by
    rw [← Category.assoc, hcomp H₁ χ, Category.assoc,
      ← a.homEquiv_naturality_right, ht f χ]
  rw [hL, hR]

end HodgeAtoms
