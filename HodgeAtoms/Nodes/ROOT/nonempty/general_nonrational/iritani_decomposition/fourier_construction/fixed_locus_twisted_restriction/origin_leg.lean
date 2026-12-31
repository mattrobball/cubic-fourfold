module
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.two_fibre_action_squares
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_frame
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
  {R : Type} [CommRing R] (t : R) (Z : Scheme.{0})
  (n : Sch Z ⟶ St N) (b : Sch (Spec (.of R)) ⟶ St B) (l : Z ⟶ DivAt t)
  (e : n ≫ v ≅ (show Sch Z ⟶ Sch (Spec (.of R)) from schemeStackMap (l ≫ IncAt t)) ≫ b)

local notation "hZ₀" => DMs Z
local notation "hU₀" => DMs (DivAt t)
local notation "hP₀" => (DMs (Spec (.of R))).isAlgebraicStack
local notation "j₀" => (show Sch Z ⟶ Sch (Spec (.of R)) from schemeStackMap (l ≫ IncAt t))
local notation "i₀" => (show Sch (DivAt t) ⟶ Sch (Spec (.of R)) from schemeStackMap (IncAt t))
local notation "l₀" => (show Sch Z ⟶ Sch (DivAt t) from schemeStackMap l)
local notation "L₀" => (HAt N).obj (E.cotangentObject hN hB)
local notation "A₀" => PB[n,hN,hZ₀]
local notation "B₀" => PB[l₀,hU₀,hZ₀]
local notation "H₀" => HAt (schemeStack Z)
local notation "gn" => inducedEtaleRingedToposMorphism n hN hZ₀
local notation "gl" => inducedEtaleRingedToposMorphism l₀ hU₀ hZ₀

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
local notation "l₁" => (show Sch W ⟶ Sch (DivAt t') from schemeStackMap l')
local notation "HW" => HAt (schemeStack W)
local notation "ga" => inducedEtaleRingedToposMorphism l₁ hU₁ hW₀
local notation "rh" φ:arg => Spec.map (CommRingCat.ofHom φ)
local notation "mr" φ:arg => (show Sch (Spec (.of R')) ⟶ Sch (Spec (.of R)) from schemeStackMap (rh φ))
local notation "mt" θ:arg => (show Sch W ⟶ Sch Z from schemeStackMap θ)

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- Measure a chart frame in the principal frame of an étale refinement.
The comparison at the refinement is shared by both charts. -/
theorem bigJFixed_origin_leg
    (w : BigJFixedOriginFrame hN hB v E hK t Z n b l e)
    (I : RelativeDmCotangentPresentation i₁) (a : BigJFixedPrincipalFrame t' I)
    (J : RelativeDmCotangentPresentation j₁) (ξ : l₁ ≫ i₁ ≅ j₁ ≫ 𝟙 (Sch (Spec (.of R'))))
    (hD : IsIso (RelativeDmCotangentDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ l₁ (𝟙 _) ξ I J).val)
    (u : R') (φ : R →+* R') (hφ : φ t = u * t')
    (h : DivAt t' ⟶ DivAt t) (hh : h ≫ IncAt t = IncAt t' ≫ rh φ)
    (θ : W ⟶ Z) (hθ : θ ≫ l = l' ≫ h)
    (η : mt θ ≫ j₀ ≅ j₁ ≫ mr φ) :
    let gs := inducedEtaleRingedToposMorphism (mt θ) hZ₀ hW₀
    let S := modulePullback.{1} _ _ gs
    let A := modulePullback.{1} _ _ ga
    letI := modulePullbackMonoidal _ _ gs
    letI := modulePullbackMonoidal _ _ ga
    let D := (RelativeDmCotangentDescent hU₁ hW₀ hP₁ hP₁ i₁ j₁ l₁ (𝟙 _) ξ I J).val
    let G := (derivedPullbackTopHomologyIso ga _ (-1) (isLE_of_conormalTruncation a.closed)).inv ≫ (HW).map D
    let y := homologyToSingleAddEquiv _ (-1) (isLE_of_conormalTruncation a.closed) _ (conormalTruncationMap a.closed)
    let X := (derivedPullbackTopHomologyIso gn _ (-1) hK).inv ≫ (H₀).map
      (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E w.J).val
    let z := (derivedPullbackTopHomologyIso gs _ (-1) w.hJ).inv ≫ (HW).map
      (RelativeDmCotangentDescent hZ₀ hW₀ hP₀ hP₁ j₀ j₁ (mt θ) (mr φ) η w.J J).val
    let U' := DivAt t'
    let V' := IdAt U'
    letI : IsIso G := by
      unfold G
      exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HW D hD)
    ∃ δ : 𝟙_ (DifferentialStackModules (schemeStack U')) ⟶ 𝟙_ _,
        δ.val.app (op V') (1 : (structureSheafCommRing (schemeStack U').toSchPseudofunctor).obj.obj (op V')) =
          (toSheafify (etaleTopology (schemeStack U').toSchPseudofunctor)
            (structurePresheaf (schemeStack U').toSchPseudofunctor)).app (op V')
            ((representedGlobalSectionsEvaluation U').symm
              ((Scheme.ΓSpecIso (.of (R' ⧸ Ideal.span ({t'} : Set R')))).inv ((QuotAt t') u))) ∧
      (εIso S).hom ≫ S.map w.f.hom ≫ S.map X ≫ z ≫ inv G ≫ A.map y =
        ((εIso A).hom ≫ A.map δ ≫ (εIso A).inv) ≫ (εIso A).hom ≫ A.map a.f.hom := by
  intro gs S A D G y X z U' V'
  let τ : Sch U' ⟶ Sch (DivAt t) := schemeStackMap h
  let γ : τ ≫ i₀ ≅ i₁ ≫ mr φ :=
    eqToIso ((schemeStackMap_comp_eq h (IncAt t)).symm.trans
      ((congrArg schemeStackMap hh).trans (schemeStackMap_comp_eq (IncAt t') (rh φ))))
  let cell : mt θ ≫ l₀ ≅ l₁ ≫ τ :=
    eqToIso ((schemeStackMap_comp_eq θ l).symm.trans
      ((congrArg schemeStackMap hθ).trans (schemeStackMap_comp_eq l' h)))
  let β := Bicategory.rightUnitor (mr φ) ≪≫ (Bicategory.leftUnitor (mr φ)).symm
  have hA : IsIso (RelativeDmCotangentDescent hN hZ₀ hB hP₀ v j₀ n b e E w.J).val := w.hA
  have hF : IsIso (RelativeDmCotangentDescent hU₀ hZ₀ hP₀ hP₀ i₀ j₀ l₀ (𝟙 _) w.ξ w.I w.J).val := w.hD
  have hX := @Functor.map_isIso _ _ _ _ _ _ H₀ _ hA
  have hx : IsIso X := by
    unfold X
    exact IsIso.comp_isIso' (by infer_instance) hX
  have hY := @Functor.map_isIso _ _ _ _ _ _ H₀ _ hF
  have hF' : IsIso ((derivedPullbackTopHomologyIso gl _ (-1)
      (isLE_of_conormalTruncation w.a.closed)).inv ≫ (H₀).map
        (RelativeDmCotangentDescent hU₀ hZ₀ hP₀ hP₀ i₀ j₀ l₀ (𝟙 _) w.ξ w.I w.J).val) :=
    IsIso.comp_isIso' (by infer_instance) hY
  have hg : IsIso G := by
    unfold G
    exact IsIso.comp_isIso' (by infer_instance) (@Functor.map_isIso _ _ _ _ _ _ HW D hD)
  have hk := w.hk
  have hm := @bigJFixed_quotient_cube R R' _ _ t t' u φ hφ h w.I I γ w.a a
    (schemeStack (Spec (.of R))) (schemeStack (Spec (.of R'))) (schemeStack Z) (schemeStack W)
    hZ₀ hW₀ hP₀ hP₁ (𝟙 _) (𝟙 _) l₀ j₀ l₁ j₁ w.ξ ξ (mr φ) (mt θ) β cell η
    (fun T _ => HodgeAtoms.schemeStack_hom_subsingleton (S := Spec (.of R)) T _ _) w.J J w.hJ ((A₀).obj L₀) X hx hF' hg w.k
    (by
      have hxi : inv X = @inv _ _ _ _ _ hX ≫ (derivedPullbackTopHomologyIso gn _ (-1) hK).hom := by
        exact (@IsIso.inv_comp _ _ _ _ _ (derivedPullbackTopHomologyIso gn _ (-1) hK).inv _
          (by infer_instance) hX).trans (congrArg (fun z => @inv _ _ _ _ _ hX ≫ z)
            (IsIso.Iso.inv_inv _))
      rw [hxi, Category.assoc]
      exact hk)
  obtain ⟨δ,hd,hs⟩ := hm
  refine ⟨δ,hd,?_⟩
  rw [w.hf]
  exact hs

end HodgeAtoms
