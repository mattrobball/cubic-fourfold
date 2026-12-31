module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_compare
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_transfer
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.origin_test_scalar
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_reverse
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
local notation "K[" b "," a "," d "," c "," α ";" X "," Y "," Z "," W "]" =>
  (etaleModuleCompIso b a X Y W).symm ≪≫ etaleModuleTwoIso α X W ≪≫ etaleModuleCompIso d c X Z W

local notation "sh[" X "," Y ";" a "]" => (show Sch X ⟶ Sch Y from schemeStackMap a)

set_option cleanup.letToHave false in
seal Sheaf.modulePullback inducedEtaleRingedToposMorphism in
/-- On an affine test of two normalized origin charts, transport of
the first frame to the second has multiplier given by the ambient test
map applied to the change of equation coefficient. -/
theorem bigJFixed_origin_transfer (ht' : IsSMulRegular R' t') (hl' : Etale l') (u : R')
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
    (hpt : ∀ T x,
      (v.app T).toFunctor.map ((α.hom.as.app T).toNatTrans.app x) ≫
          (e₁.hom.as.app T).toNatTrans.app (((mt₁ θ₁).app T).toFunctor.obj x) ≫
          (b₁.app T).toFunctor.map ((η₁.hom.as.app T).toNatTrans.app x) =
        (e₂.hom.as.app T).toNatTrans.app (((mt₂ θ₂).app T).toFunctor.obj x) ≫
          (b₂.app T).toFunctor.map ((η₂.hom.as.app T).toNatTrans.app x) ≫
          (β.hom.as.app T).toNatTrans.app (((j₁).app T).toFunctor.obj x))
    (Q : StackInGroupoids.{0}) (hQ : IsDeligneMumford Q) (z : St Q ⟶ St N)
    (S₁ S₂ T : CommRingCat.{0}) (a₁ : Spec S₁ ⟶ Z₁) (a₂ : Spec S₂ ⟶ Z₂) (vTest : Spec T ⟶ W)
    (g₁ : Spec T ⟶ Spec S₁) (g₂ : Spec T ⟶ Spec S₂)
    (tTest₁ : Sch (Spec S₁) ⟶ St Q) (tTest₂ : Sch (Spec S₂) ⟶ St Q)
    (ν₁ : sh[Spec S₁,Z₁;a₁] ≫ n₁ ≅ tTest₁ ≫ z) (ν₂ : sh[Spec S₂,Z₂;a₂] ≫ n₂ ≅ tTest₂ ≫ z)
    (βTest : sh[Spec T,Spec S₁;g₁] ≫ tTest₁ ≅ sh[Spec T,Spec S₂;g₂] ≫ tTest₂)
    (ρ₁ : sh[Spec T,W;vTest] ≫ mt₁ θ₁ ≅ sh[Spec T,Spec S₁;g₁] ≫ sh[Spec S₁,Z₁;a₁])
    (ρ₂ : sh[Spec T,W;vTest] ≫ mt₂ θ₂ ≅ sh[Spec T,Spec S₂;g₂] ≫ sh[Spec S₂,Z₂;a₂])
    (hptTest : ∀ V x,
      (n₁.app V).toFunctor.map ((ρ₁.hom.as.app V).toNatTrans.app x) ≫
        (ν₁.hom.as.app V).toNatTrans.app (((schemeStackMap g₁).app V).toFunctor.obj x) ≫
        (z.app V).toFunctor.map ((βTest.hom.as.app V).toNatTrans.app x) =
      (α.inv.as.app V).toNatTrans.app (((schemeStackMap vTest).app V).toFunctor.obj x) ≫
        (n₂.app V).toFunctor.map ((ρ₂.hom.as.app V).toNatTrans.app x) ≫
        (ν₂.hom.as.app V).toNatTrans.app (((schemeStackMap g₂).app V).toFunctor.obj x))
    (k : R' →+* T) (_hk : (vTest ≫ l') ≫ IncAt t' = Spec.map (CommRingCat.ofHom k)) :
    let hR₁ := DMs (Spec S₁)
    let hR₂ := DMs (Spec S₂)
    let hT := DMs (Spec T)
    let a₁ := sh[Spec S₁,Z₁;a₁]
    let a₂ := sh[Spec S₂,Z₂;a₂]
    let g₁ := sh[Spec T,Spec S₁;g₁]
    let g₂ := sh[Spec T,Spec S₂;g₂]
    let A₁ := PB[a₁,hZ₁,hR₁]
    let A₂ := PB[a₂,hZ₂,hR₂]
    let G₁ := PB[g₁,hR₁,hT]
    let G₂ := PB[g₂,hR₂,hT]
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₁ hZ₁ hR₁)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₂ hZ₂ hR₂)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₁ hR₁ hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₂ hR₂ hT)
    let q₁ := (K[n₁,a₁,z,tTest₁,ν₁;hN,hZ₁,hQ,hR₁]).hom.app L₀
    let q₂ := (K[n₂,a₂,z,tTest₂,ν₂;hN,hZ₂,hQ,hR₂]).hom.app L₀
    let s := (K[tTest₁,g₁,tTest₂,g₂,βTest;hQ,hR₁,hR₂,hT]).hom.app (PB[z,hN,hQ].obj L₀)
    let fr₁ := ((εIso A₁).hom ≫ A₁.map w₁.f.hom) ≫ q₁
    let fr₂ := ((εIso A₂).hom ≫ A₂.map w₂.f.hom) ≫ q₂
    let V' := IdAt (Spec T)
    ∃ d : 𝟙_ (DifferentialStackModules (schemeStack (Spec T))) ⟶ 𝟙_ _,
      d.val.app (op V') (1 : (structureSheafCommRing (Sch (Spec T))).obj.obj (op V')) =
        (toSheafify (etaleTopology (Sch (Spec T))) (structurePresheaf (Sch (Spec T)))).app (op V')
          ((representedGlobalSectionsEvaluation (Spec T)).symm ((Scheme.ΓSpecIso T).inv (k u))) ∧
      (εIso G₂).hom ≫ G₂.map fr₂ = d ≫ ((εIso G₁).hom ≫ G₁.map fr₁) ≫ s := by
  intro hR₁ hR₂ hT A₁ A₂ G₁ G₂ P₁ P₂ B₁ B₂ q₁ q₂ s fr₁ fr₂ V'
  obtain ⟨δ,hd,heq⟩ := bigJFixed_origin_compare hN hB v E hK t₁ Z₁ n₁ b₁ l₁ e₁ w₁
    t₂ Z₂ n₂ b₂ l₂ e₂ w₂ t' W l' ht' hl' u φ₁ hφ₁ h₁ hh₁ θ₁ hθ₁ η₁ φ₂ hφ₂ h₂ hh₂ θ₂ hθ₂ η₂
    hr₂ het₂ α β hpt
  let V := sh[Spec T,W;vTest]
  let := modulePullbackMonoidal _ _ ga
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism V hW₀ hT)
  let A := modulePullback.{1} _ _ ga
  let P := PB[V,hW₀,hT]
  let d := (εIso A).hom ≫ A.map δ ≫ (εIso A).inv
  refine ⟨(εIso P).hom ≫ P.map d ≫ (εIso P).inv, ?_, ?_⟩
  · exact bigJFixed_origin_test_scalar (QuotAt t') u W l' T vTest k _hk δ hd
  · have hz₁ := hZ₁
    have hz₂ := hZ₂
    have hw := hW₀
    let M := L₀
    with_reducible_and_instances
      refine bigJFixed_frame_transfer hN hQ hz₁ hz₂ hw hR₁ hR₂ hT n₁ n₂ z tTest₁ tTest₂
        A₁ A₂ (mt₁ θ₁) (mt₂ θ₂) V G₁ G₂ ν₁ ν₂ α.symm βTest ρ₁ ρ₂ ?_ M w₁.f w₂.f d ?_
    · exact hptTest
    rw [bigJFixed_frame_reverse]
    rw [Category.assoc]
    exact heq

end HodgeAtoms
