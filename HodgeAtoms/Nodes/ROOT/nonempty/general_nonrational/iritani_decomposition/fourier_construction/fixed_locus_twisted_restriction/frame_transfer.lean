module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_cube
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_res
public section
open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option quotPrecheck false
local notation "St" X:max => StackInGroupoids.toSchPseudofunctor X
local notation "P[" f "," h "," k "]" => modulePullback.{1} _ _ (inducedEtaleRingedToposMorphism f h k)
local notation "K[" b "," a "," d "," c "," α ";" X "," Y "," Z "," W "]" =>
  (etaleModuleCompIso b a X Y W).symm ≪≫ etaleModuleTwoIso α X W ≪≫ etaleModuleCompIso d c X Z W
open Functor.Monoidal MonoidalCategory

set_option cleanup.letToHave false in
seal modulePullback inducedEtaleRingedToposMorphism in
/-- Transport a transition scalar between two frames through compatible
chart and test squares. The new multiplier is its pullback along v. -/
theorem bigJFixed_frame_transfer
    {N Q Z₁ Z₂ W R₁ R₂ T : StackInGroupoids.{0}}
    (hN : IsDeligneMumford N) (hQ : IsDeligneMumford Q)
    (hZ₁ : IsDeligneMumford Z₁) (hZ₂ : IsDeligneMumford Z₂) (hW : IsDeligneMumford W)
    (hR₁ : IsDeligneMumford R₁) (hR₂ : IsDeligneMumford R₂) (hT : IsDeligneMumford T)
    (n₁ : St Z₁ ⟶ St N) (n₂ : St Z₂ ⟶ St N) (z : St Q ⟶ St N)
    (t₁ : St R₁ ⟶ St Q) (t₂ : St R₂ ⟶ St Q)
    (a₁ : St R₁ ⟶ St Z₁) (a₂ : St R₂ ⟶ St Z₂)
    (θ₁ : St W ⟶ St Z₁) (θ₂ : St W ⟶ St Z₂) (v : St T ⟶ St W)
    (g₁ : St T ⟶ St R₁) (g₂ : St T ⟶ St R₂)
    (ν₁ : a₁ ≫ n₁ ≅ t₁ ≫ z) (ν₂ : a₂ ≫ n₂ ≅ t₂ ≫ z)
    (α : θ₁ ≫ n₁ ≅ θ₂ ≫ n₂) (β : g₁ ≫ t₁ ≅ g₂ ≫ t₂)
    (ρ₁ : v ≫ θ₁ ≅ g₁ ≫ a₁) (ρ₂ : v ≫ θ₂ ≅ g₂ ≫ a₂)
    (hpt : ∀ V x,
      (n₁.app V).toFunctor.map ((ρ₁.hom.as.app V).toNatTrans.app x) ≫
        (ν₁.hom.as.app V).toNatTrans.app ((g₁.app V).toFunctor.obj x) ≫
        (z.app V).toFunctor.map ((β.hom.as.app V).toNatTrans.app x) =
      (α.hom.as.app V).toNatTrans.app ((v.app V).toFunctor.obj x) ≫
        (n₂.app V).toFunctor.map ((ρ₂.hom.as.app V).toNatTrans.app x) ≫
        (ν₂.hom.as.app V).toNatTrans.app ((g₂.app V).toFunctor.obj x))
    (M : DifferentialStackModules N)
    (F₁ : 𝟙_ (DifferentialStackModules Z₁) ≅ P[n₁,hN,hZ₁].obj M)
    (F₂ : 𝟙_ (DifferentialStackModules Z₂) ≅ P[n₂,hN,hZ₂].obj M)
    (d : 𝟙_ (DifferentialStackModules W) ⟶ 𝟙_ _) :
    let L₁ := P[θ₁,hZ₁,hW]
    let L₂ := P[θ₂,hZ₂,hW]
    let A₁ := P[a₁,hZ₁,hR₁]
    let A₂ := P[a₂,hZ₂,hR₂]
    let V := P[v,hW,hT]
    let G₁ := P[g₁,hR₁,hT]
    let G₂ := P[g₂,hR₂,hT]
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₁ hZ₁ hW)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₂ hZ₂ hW)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₁ hZ₁ hR₁)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₂ hZ₂ hR₂)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₁ hR₁ hT)
    letI := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₂ hR₂ hT)
    let q₁ := (K[n₁,a₁,z,t₁,ν₁;hN,hZ₁,hQ,hR₁]).hom.app M
    let q₂ := (K[n₂,a₂,z,t₂,ν₂;hN,hZ₂,hQ,hR₂]).hom.app M
    let r := (K[n₁,θ₁,n₂,θ₂,α;hN,hZ₁,hZ₂,hW]).hom.app M
    let s := (K[t₁,g₁,t₂,g₂,β;hQ,hR₁,hR₂,hT]).hom.app (P[z,hN,hQ].obj M)
    let e₁ := ((εIso A₁).hom ≫ A₁.map F₁.hom) ≫ q₁
    let e₂ := ((εIso A₂).hom ≫ A₂.map F₂.hom) ≫ q₂
    (εIso L₂).hom ≫ L₂.map F₂.hom = d ≫ ((εIso L₁).hom ≫ L₁.map F₁.hom) ≫ r →
    (εIso G₂).hom ≫ G₂.map e₂ =
      ((εIso V).hom ≫ V.map d ≫ (εIso V).inv) ≫ ((εIso G₁).hom ≫ G₁.map e₁) ≫ s := by
  intro L₁ L₂ A₁ A₂ V G₁ G₂ q₁ q₂ r s e₁ e₂ heq
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₁ hZ₁ hW)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism θ₂ hZ₂ hW)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₁ hZ₁ hR₁)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism a₂ hZ₂ hR₂)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism v hW hT)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₁ hR₁ hT)
  let := modulePullbackMonoidal _ _ (inducedEtaleRingedToposMorphism g₂ hR₂ hT)
  let p₁ := (K[θ₁,v,a₁,g₁,ρ₁;hZ₁,hW,hR₁,hT]).hom.app (P[n₁,hN,hZ₁].obj M)
  let p₂ := (K[θ₂,v,a₂,g₂,ρ₂;hZ₂,hW,hR₂,hT]).hom.app (P[n₂,hN,hZ₂].obj M)
  have hc : p₁ ≫ G₁.map q₁ ≫ s = V.map r ≫ p₂ ≫ G₂.map q₂ :=
    bigJFixed_frame_cube hN hQ hZ₁ hZ₂ hW hR₁ hR₂ hT n₁ n₂ z t₁ t₂ a₁ a₂ θ₁ θ₂ v g₁ g₂
      ν₁ ν₂ α β ρ₁ ρ₂ hpt M
  have hf₁ : (εIso G₁).hom ≫ G₁.map ((εIso A₁).hom ≫ A₁.map F₁.hom) =
      (εIso V).hom ≫ V.map ((εIso L₁).hom ≫ L₁.map F₁.hom) ≫ p₁ :=
    bigJFixed_frame_res hZ₁ hW hR₁ hT θ₁ v a₁ g₁ ρ₁ F₁.hom
  have hf₂ : (εIso G₂).hom ≫ G₂.map ((εIso A₂).hom ≫ A₂.map F₂.hom) =
      (εIso V).hom ≫ V.map ((εIso L₂).hom ≫ L₂.map F₂.hom) ≫ p₂ :=
    bigJFixed_frame_res hZ₂ hW hR₂ hT θ₂ v a₂ g₂ ρ₂ F₂.hom
  unfold e₁ e₂
  rw [G₂.map_comp, G₁.map_comp, ← Category.assoc, hf₂, ← Category.assoc (εIso G₁).hom, hf₁,
    heq, V.map_comp, V.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hc]

end HodgeAtoms
