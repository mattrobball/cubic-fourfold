module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_leg
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_cancel
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_one
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
public section
open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack Functor.Monoidal
open scoped MonoidalCategory Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "DMs" X:arg => (show IsDeligneMumford (schemeStack X) from algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X))
local notation "QuotAt" t:arg => Ideal.Quotient.mk (Ideal.span ({t} : Set _))
local notation "DivAt" t:arg => Spec (.of (_ ⧸ Ideal.span ({t} : Set _)))
local notation "IncAt" t:arg => Spec.map (CommRingCat.ofHom (QuotAt t))
local notation "Sch" X:arg => (schemeStack X).toSchPseudofunctor
local notation "HAt" X:arg => DerivedCategory.homologyFunctor (DifferentialStackModules X) (-1)
local notation "PB[" f "," h "," h' "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h h')

variable {N B : StackInGroupoids.{0}} (hN : IsDeligneMumford N) (hB : IsAlgebraicStack B)
  (v : St N ⟶ St B) (E : RelativeDmCotangentPresentation v)
  (hK : (E.cotangentObject hN hB).IsLE (-1))
  {R₁ : Type} [CommRing R₁] (t₁ : R₁) (Z₁ : Scheme.{0})
  (n₁ : Sch Z₁ ⟶ St N) (b₁ : Sch (Spec (.of R₁)) ⟶ St B) (l₁ : Z₁ ⟶ DivAt t₁)
  (e₁ : n₁ ≫ v ≅ (show Sch Z₁ ⟶ Sch (Spec (.of R₁)) from schemeStackMap (l₁ ≫ IncAt t₁)) ≫ b₁)
  (w₁ : BigJFixedOriginFrame hN hB v E hK t₁ Z₁ n₁ b₁ l₁ e₁)
local notation "hZ₁" => DMs Z₁
local notation "hB₁" => (DMs (Spec (.of R₁))).isAlgebraicStack
local notation "J₁" => (show Sch Z₁ ⟶ Sch (Spec (.of R₁)) from schemeStackMap (l₁ ≫ IncAt t₁))
local notation "HZ₁" => HAt (schemeStack Z₁)
local notation "gn₁" => inducedEtaleRingedToposMorphism n₁ hN hZ₁
variable {R₂ : Type} [CommRing R₂] (t₂ : R₂) (Z₂ : Scheme.{0})
  (n₂ : Sch Z₂ ⟶ St N) (b₂ : Sch (Spec (.of R₂)) ⟶ St B) (l₂ : Z₂ ⟶ DivAt t₂)
  (e₂ : n₂ ≫ v ≅ (show Sch Z₂ ⟶ Sch (Spec (.of R₂)) from schemeStackMap (l₂ ≫ IncAt t₂)) ≫ b₂)
  (w₂ : BigJFixedOriginFrame hN hB v E hK t₂ Z₂ n₂ b₂ l₂ e₂)
local notation "hZ₂" => DMs Z₂
local notation "hB₂" => (DMs (Spec (.of R₂))).isAlgebraicStack
local notation "J₂" => (show Sch Z₂ ⟶ Sch (Spec (.of R₂)) from schemeStackMap (l₂ ≫ IncAt t₂))
local notation "HZ₂" => HAt (schemeStack Z₂)
local notation "gn₂" => inducedEtaleRingedToposMorphism n₂ hN hZ₂
local notation "L₀" => (HAt N).obj (E.cotangentObject hN hB)
set_option quotPrecheck false in
local notation "IdAt" Y:arg =>
  let F := (schemeStack Y).toSchPseudofunctor
  (⟨AlgSpace.ofScheme.obj Y, 𝟙 F,
    isRepresentableWith_strongTrans_id (U := Y) (P := @Etale) (fun _ => inferInstance)⟩ :
    AlgebraicSpaceEtaleObject F)
open Opposite
variable {R' : Type} [CommRing R'] (t' : R') (W : Scheme.{0}) (l' : W ⟶ DivAt t')
local notation "hW₀" => DMs W
local notation "hU₁" => DMs (DivAt t')
local notation "hP₁" => (DMs (Spec (.of R'))).isAlgebraicStack
local notation "j₁" => (show Sch W ⟶ Sch (Spec (.of R')) from schemeStackMap (l' ≫ IncAt t'))
local notation "i₁" => (show Sch (DivAt t') ⟶ Sch (Spec (.of R')) from schemeStackMap (IncAt t'))
local notation "lW" => (show Sch W ⟶ Sch (DivAt t') from schemeStackMap l')
local notation "HW" => HAt (schemeStack W)
local notation "ga" => inducedEtaleRingedToposMorphism lW hU₁ hW₀
local notation "rh" φ:arg => Spec.map (CommRingCat.ofHom φ)
local notation "mr₁" φ₁:arg => (show Sch (Spec (.of R')) ⟶ Sch (Spec (.of R₁)) from schemeStackMap (rh φ₁))
local notation "mt₁" θ₁:arg => (show Sch W ⟶ Sch Z₁ from schemeStackMap θ₁)
local notation "mr₂" φ₂:arg => (show Sch (Spec (.of R')) ⟶ Sch (Spec (.of R₂)) from schemeStackMap (rh φ₂))
local notation "mt₂" θ₂:arg => (show Sch W ⟶ Sch Z₂ from schemeStackMap θ₂)
set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On a common étale refinement, normalized origin frames differ by
the residue of the second equation multiplier when the first is one. -/
theorem bigJFixed_origin_compare (ht' : IsSMulRegular R' t') (hl' : Etale l') (u : R')
    (φ₁ : R₁ →+* R') (hφ₁ : φ₁ t₁ = t')
    (h₁ : DivAt t' ⟶ DivAt t₁) (hh₁ : h₁ ≫ IncAt t₁ = IncAt t' ≫ rh φ₁)
    (θ₁ : W ⟶ Z₁) (hθ₁ : θ₁ ≫ l₁ = l' ≫ h₁)
    (η₁ : mt₁ θ₁ ≫ J₁ ≅ j₁ ≫ mr₁ φ₁)
    (φ₂ : R₂ →+* R') (hφ₂ : φ₂ t₂ = u * t')
    (h₂ : DivAt t' ⟶ DivAt t₂) (hh₂ : h₂ ≫ IncAt t₂ = IncAt t' ≫ rh φ₂)
    (θ₂ : W ⟶ Z₂) (hθ₂ : θ₂ ≫ l₂ = l' ≫ h₂)
    (η₂ : mt₂ θ₂ ≫ J₂ ≅ j₁ ≫ mr₂ φ₂)
    (hr₂ : Etale (rh φ₂)) (het₂ : Etale θ₂)
    (α : mt₂ θ₂ ≫ n₂ ≅ mt₁ θ₁ ≫ n₁) (β : mr₂ φ₂ ≫ b₂ ≅ mr₁ φ₁ ≫ b₁)
    (_hpt : ∀ T x,
      (v.app T).toFunctor.map ((α.hom.as.app T).toNatTrans.app x) ≫
          (e₁.hom.as.app T).toNatTrans.app (((mt₁ θ₁).app T).toFunctor.obj x) ≫
          (b₁.app T).toFunctor.map ((η₁.hom.as.app T).toNatTrans.app x) =
        (e₂.hom.as.app T).toNatTrans.app (((mt₂ θ₂).app T).toFunctor.obj x) ≫
          (b₂.app T).toFunctor.map ((η₂.hom.as.app T).toNatTrans.app x) ≫
          (β.hom.as.app T).toNatTrans.app (((j₁).app T).toFunctor.obj x)) :
    let s₁ := inducedEtaleRingedToposMorphism (mt₁ θ₁) hZ₁ hW₀
    let s₂ := inducedEtaleRingedToposMorphism (mt₂ θ₂) hZ₂ hW₀
    let P₁ := modulePullback.{1} _ _ s₁
    let P₂ := modulePullback.{1} _ _ s₂
    let A := modulePullback.{1} _ _ ga
    letI := modulePullbackMonoidal _ _ s₁
    letI := modulePullbackMonoidal _ _ s₂
    letI := modulePullbackMonoidal _ _ ga
    let κ := (etaleModuleCompIso n₁ (mt₁ θ₁) hN hZ₁ hW₀).symm ≪≫
      (etaleModuleTwoIso α hN hW₀).symm ≪≫ etaleModuleCompIso n₂ (mt₂ θ₂) hN hZ₂ hW₀
    let U' := DivAt t'
    let V' := IdAt U'
    ∃ δ : 𝟙_ (DifferentialStackModules (schemeStack U')) ⟶ 𝟙_ _,
        δ.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
          (toSheafify (etaleTopology (schemeStack U').toSchPseudofunctor)
            (structurePresheaf (schemeStack U').toSchPseudofunctor)).app (op V')
            ((representedGlobalSectionsEvaluation U').symm
              ((Scheme.ΓSpecIso (.of (R' ⧸ Ideal.span ({t'} : Set R')))).inv ((QuotAt t') u))) ∧
      (εIso P₂).hom ≫ P₂.map w₂.f.hom =
        ((εIso A).hom ≫ A.map δ ≫ (εIso A).inv) ≫ (εIso P₁).hom ≫ P₁.map w₁.f.hom ≫ κ.hom.app L₀ := by
  intro s₁ s₂ P₁ P₂ A κ U' V'
  let := modulePullbackMonoidal _ _ s₁
  let := modulePullbackMonoidal _ _ s₂
  let := modulePullbackMonoidal _ _ ga
  obtain ⟨p⟩ := (hP₁).nonempty_smoothAtlas
  let I : RelativeDmCotangentPresentation i₁ := RelativeDmCotangentPresentation.ofSmoothAtlas hU₁ hP₁ p
  let J : RelativeDmCotangentPresentation j₁ := RelativeDmCotangentPresentation.ofSmoothAtlas hW₀ hP₁ p
  obtain ⟨a⟩ := bigJFixed_principal_data t' ht' I
  let ξ : lW ≫ i₁ ≅ j₁ ≫ 𝟙 (Sch (Spec (.of R'))) :=
    eqToIso (schemeStackMap_comp_eq l' (IncAt t')).symm ≪≫ (Bicategory.rightUnitor j₁).symm
  have hD := verticalEtaleDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ lW (𝟙 _)
    (schemeStackMap_representableEtale l')
    (isRepresentableWith_strongTrans_id (U := Spec (.of R')) (P := @Etale) (fun _ => inferInstance))
    ξ I (RelativeDmCotangentPresentation.ofSmoothAtlas hW₀ hP₁ p) J
  obtain ⟨δ₁,hd₁,hf₁⟩ := bigJFixed_origin_leg hN hB v E hK t₁ Z₁ n₁ b₁ l₁ e₁ t' W l' w₁
    I a J ξ hD 1 φ₁ (hφ₁.trans (one_mul _).symm) h₁ hh₁ θ₁ hθ₁ η₁
  obtain ⟨δ,hd,hf₂⟩ := bigJFixed_origin_leg hN hB v E hK t₂ Z₂ n₂ b₂ l₂ e₂ t' W l' w₂
    I a J ξ hD u φ₂ hφ₂ h₂ hh₂ θ₂ hθ₂ η₂
  refine ⟨δ,hd,?_⟩
  rw [map_one] at hd₁
  have hδ₁ := bigJFixed_origin_one δ₁ hd₁
  subst δ₁
  have hc := bigJFixed_homology_cube hN hZ₁ hZ₂ hW₀ hB hB₁ hB₂ hP₁
    v J₁ b₂ (mr₁ φ₁) n₂ J₂ (mt₁ θ₁) j₁ e₂ η₁ n₁ b₁ (mr₂ φ₂) (mt₂ θ₂) e₁ β α η₂ _hpt
    E w₁.J w₂.J J (-1) hK w₁.hJ w₂.hJ
  obtain ⟨p₂⟩ := (hB₂).nonempty_smoothAtlas
  have hz := verticalEtaleDescent hZ₂ hW₀ hB₂ hP₁ J₂ j₁ (mt₂ θ₂) (mr₂ φ₂)
    (schemeStackMap_representableEtale θ₂) (schemeStackMap_representableEtale (rh φ₂))
    η₂ w₂.J (RelativeDmCotangentPresentation.ofSmoothAtlas hW₀ hB₂ p₂) J
  let D := (RelativeDmCotangentDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ lW (𝟙 _) ξ I J).val
  let G := (derivedPullbackTopHomologyIso ga _ (-1) (isLE_of_conormalTruncation a.closed)).inv ≫ (HW).map D
  let y := homologyToSingleAddEquiv _ (-1) (isLE_of_conormalTruncation a.closed) _ (conormalTruncationMap a.closed)
  let X₁ := (derivedPullbackTopHomologyIso gn₁ _ (-1) hK).inv ≫ (HZ₁).map
      (RelativeDmCotangentDescent hN hZ₁ hB hB₁ v J₁ n₁ b₁ e₁ E w₁.J).val
  let z₁ := (derivedPullbackTopHomologyIso s₁ _ (-1) w₁.hJ).inv ≫ (HW).map
      (RelativeDmCotangentDescent hZ₁ hW₀ hB₁ hP₁ J₁ j₁ (mt₁ θ₁) (mr₁ φ₁) η₁ w₁.J J).val
  let X₂ := (derivedPullbackTopHomologyIso gn₂ _ (-1) hK).inv ≫ (HZ₂).map
      (RelativeDmCotangentDescent hN hZ₂ hB hB₂ v J₂ n₂ b₂ e₂ E w₂.J).val
  let z₂ := (derivedPullbackTopHomologyIso s₂ _ (-1) w₂.hJ).inv ≫ (HW).map
      (RelativeDmCotangentDescent hZ₂ hW₀ hB₂ hP₁ J₂ j₁ (mt₂ θ₂) (mr₂ φ₂) η₂ w₂.J J).val
  have hg : IsIso G := by
    unfold G
    exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HW D hD)
  have hy : IsIso y := isIso_conormalTruncationClass a.closed _
  have hX : IsIso X₂ := by
    unfold X₂
    exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HZ₂ _ w₂.hA)
  have hZ : IsIso z₂ := by
    unfold z₂
    exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HW _ hz)
  refine @bigJFixed_origin_cancel _ _ _ _ _ _ A _ _ _ _ _ ((εIso P₁).hom ≫ P₁.map w₁.f.hom)
    ((εIso P₂).hom ≫ P₂.map w₂.f.hom) (κ.hom.app L₀)
    (P₁.map X₁ ≫ z₁) (P₂.map X₂ ≫ z₂) (inv G ≫ A.map y)
    (IsIso.comp_isIso' (@Functor.map_isIso _ _ _ _ _ _ P₂ X₂ hX) hZ)
    (IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ A y hy))
    ((εIso A).hom ≫ A.map a.f.hom) δ hc ?_ ?_
  · rw [Category.assoc, Category.assoc]
    exact hf₁
  · rw [Category.assoc, Category.assoc]
    exact hf₂

end HodgeAtoms
