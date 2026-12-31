module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_measure
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_bound
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.loop_residue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_test_scalar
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
set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
theorem bigJFixed_loop_local (ht' : IsSMulRegular R' t') (hl' : Etale l') (u : R')
    (φ₁ : R₁ →+* R') (hφ₁ : φ₁ t₁ = t')
    (h₁ : DivAt t' ⟶ DivAt t₁) (hh₁ : h₁ ≫ IncAt t₁ = IncAt t' ≫ rh φ₁)
    (θ₁ : W ⟶ Z₁) (hθ₁ : θ₁ ≫ l₁ = l' ≫ h₁)
    (η₁ : mt₁ θ₁ ≫ J₁ ≅ j₁ ≫ mr₁ φ₁)
    (φ₂ : R₁ →+* R') (hφ₂ : φ₂ t₁ = u * t')
    (h₂ : DivAt t' ⟶ DivAt t₁) (hh₂ : h₂ ≫ IncAt t₁ = IncAt t' ≫ rh φ₂)
    (θ₂ : W ⟶ Z₁) (hθ₂ : θ₂ ≫ l₁ = l' ≫ h₂)
    (η₂ : mt₁ θ₂ ≫ J₁ ≅ j₁ ≫ mr₁ φ₂)
    (T : CommRingCat.{0}) (j : Spec T ⟶ Z₁) (a : Spec T ⟶ W) (k : R' →+* T)
    (hk : (a ≫ l') ≫ IncAt t' = rh k) (ha₁ : a ≫ θ₁ = j) (ha₂ : a ≫ θ₂ = j)
    (s : Sch (Spec T) ⟶ Sch (Spec (.of R')))
    (e : schemeStackMap a ≫ j₁ ≅ s ≫ 𝟙 _)
    (c₁ : schemeStackMap j ≫ J₁ ≅ s ≫ mr₁ φ₁)
    (c₂ : schemeStackMap j ≫ J₁ ≅ s ≫ mr₁ φ₂)
    (R : RelativeDmCotangentPresentation s) :
    let hT := DMs (Spec T)
    let H := HAt (schemeStack (Spec T))
    let V' := IdAt (Spec T)
    ∃ (F : 𝟙_ _ ≅ H.obj ((dmStackDerivedPullback (schemeStackMap j) hZ₁ hT).obj
          (w₁.J.cotangentObject hZ₁ hB₁)))
      (δ : 𝟙_ (DifferentialStackModules (schemeStack (Spec T))) ⟶ 𝟙_ _),
      δ.val.app (op V') (1 : (structureSheafCommRing (Sch (Spec T))).obj.obj (op V')) =
      (toSheafify (etaleTopology (Sch (Spec T))) (structurePresheaf (Sch (Spec T)))).app (op V')
        ((representedGlobalSectionsEvaluation (Spec T)).symm ((Scheme.ΓSpecIso T).inv (k u))) ∧
      F.hom ≫ H.map (RelativeDmCotangentDescent hZ₁ hT hB₁ hP₁ J₁ s (schemeStackMap j) (mr₁ φ₂) c₂ w₁.J R).val =
        δ ≫ F.hom ≫ H.map (RelativeDmCotangentDescent hZ₁ hT hB₁ hP₁ J₁ s (schemeStackMap j) (mr₁ φ₁) c₁ w₁.J R).val := by
  intro hT H V'
  obtain ⟨J,δ,hd,heq⟩ := bigJFixed_loop_measure hN hB v E hK t₁ Z₁ n₁ b₁ l₁ e₁ w₁
    t₁ Z₁ n₁ b₁ l₁ e₁ w₁ t' W l' ht' hl' u φ₁ hφ₁ h₁ hh₁ θ₁ hθ₁ η₁ φ₂ hφ₂ h₂ hh₂ θ₂ hθ₂ η₂
  have hj := bigJFixed_loop_bound t' W l' ht' hl' J
  let X := (derivedPullbackTopHomologyIso gn₁ _ (-1) hK).inv ≫ (HZ₁).map
    (RelativeDmCotangentDescent hN hZ₁ hB hB₁ v J₁ n₁ b₁ e₁ E w₁.J).val
  have hx : IsIso X := by
    unfold X
    exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HZ₁ _ w₁.hA)
  let f := w₁.f ≪≫ @asIso _ _ _ _ X hx
  obtain ⟨F,hF⟩ := bigJFixed_loop_residue hZ₁ hW₀ hT hB₁ hP₁ (schemeStackMap j)
    (schemeStackMap a) e w₁.J J R w₁.hJ hj f (mt₁ θ₁) (mt₁ θ₂) (mr₁ φ₁) (mr₁ φ₂)
    η₁ η₂ c₁ c₂
    (eqToIso ((schemeStackMap_comp_eq a θ₁).symm.trans (congrArg schemeStackMap ha₁)))
    (eqToIso ((schemeStackMap_comp_eq a θ₂).symm.trans (congrArg schemeStackMap ha₂))) _ heq
  exact ⟨F,_,bigJFixed_origin_test_scalar (QuotAt t') u W l' T a k hk δ hd,hF⟩

end HodgeAtoms
