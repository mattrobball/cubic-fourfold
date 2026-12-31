module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_inner
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.frame_outer
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.action_squares_cartesian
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
local notation "Path[" n "," θ "," v ";" X "," Y "," Z "," W ";" M "]" =>
  (etaleModuleCompIso (θ ≫ n) v X Z W).hom.app M ≫
    P[v,Z,W].map ((etaleModuleCompIso n θ X Y Z).hom.app M)

local notation "Out[" v "," θ "," n "," g "," a "," ρ "]" =>
  (Pseudofunctor.StrongTrans.associator v θ n).symm ≪≫
    Bicategory.whiskerRightIso (B := SchPseudofunctor) ρ n ≪≫
      Pseudofunctor.StrongTrans.associator g a n

unseal dmModulePullback in
seal modulePullback inducedEtaleRingedToposMorphism in
/-- The pointwise cube condition makes the two paths of pullback
comparisons on an arbitrary module agree. -/
theorem bigJFixed_frame_cube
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
    :
    let p₁ := (K[θ₁,v,a₁,g₁,ρ₁;hZ₁,hW,hR₁,hT]).hom.app (P[n₁,hN,hZ₁].obj M)
    let p₂ := (K[θ₂,v,a₂,g₂,ρ₂;hZ₂,hW,hR₂,hT]).hom.app (P[n₂,hN,hZ₂].obj M)
    let q₁ := (K[n₁,a₁,z,t₁,ν₁;hN,hZ₁,hQ,hR₁]).hom.app M
    let q₂ := (K[n₂,a₂,z,t₂,ν₂;hN,hZ₂,hQ,hR₂]).hom.app M
    let r := (K[n₁,θ₁,n₂,θ₂,α;hN,hZ₁,hZ₂,hW]).hom.app M
    let s := (K[t₁,g₁,t₂,g₂,β;hQ,hR₁,hR₂,hT]).hom.app (P[z,hN,hQ].obj M)
    p₁ ≫ P[g₁,hR₁,hT].map q₁ ≫ s = P[v,hW,hT].map r ≫ p₂ ≫ P[g₂,hR₂,hT].map q₂ := by
  intro p₁ p₂ q₁ q₂ r s
  have cell :
      (Out[v,θ₁,n₁,g₁,a₁,ρ₁]) ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor) g₁ ν₁ ≪≫
        (Out[g₁,t₁,z,g₂,t₂,β]) =
      Bicategory.whiskerLeftIso (B := SchPseudofunctor) v α ≪≫ (Out[v,θ₂,n₂,g₂,a₂,ρ₂]) ≪≫
        Bicategory.whiskerLeftIso (B := SchPseudofunctor) g₂ ν₂ := by
    apply strongTrans_iso_ext (A := T) (B := N)
    intro V x
    change (𝟙 _ ≫ (n₁.app V).toFunctor.map ((ρ₁.hom.as.app V).toNatTrans.app x) ≫ 𝟙 _) ≫
      (ν₁.hom.as.app V).toNatTrans.app ((g₁.app V).toFunctor.obj x) ≫
      𝟙 _ ≫ (z.app V).toFunctor.map ((β.hom.as.app V).toNatTrans.app x) ≫ 𝟙 _ =
      (α.hom.as.app V).toNatTrans.app ((v.app V).toFunctor.obj x) ≫
      (𝟙 _ ≫ (n₂.app V).toFunctor.map ((ρ₂.hom.as.app V).toNatTrans.app x) ≫ 𝟙 _) ≫
      (ν₂.hom.as.app V).toNatTrans.app ((g₂.app V).toFunctor.obj x)
    simp only [Category.id_comp, Category.comp_id]
    erw [Category.comp_id, Category.comp_id]
    exact hpt V x
  have eq := congrArg (fun k => (etalePullbackTwoIso hN hT k).hom.app M) cell
  simp only [etalePullbackTwoIso_trans, Iso.trans_hom, NatTrans.comp_app] at eq
  have a := bigJFixed_frame_outer hN hZ₁ hW hR₁ hT n₁ θ₁ v a₁ g₁ ρ₁ M
  have b := bigJFixed_frame_inner hN hZ₁ hQ hR₁ hT n₁ z a₁ t₁ g₁ ν₁ M
  have c := bigJFixed_frame_outer hN hQ hR₁ hR₂ hT z t₁ g₁ t₂ g₂ β M
  have d := bigJFixed_frame_inner hN hZ₁ hZ₂ hW hT n₁ n₂ θ₁ θ₂ v α M
  have e := bigJFixed_frame_outer hN hZ₂ hW hR₂ hT n₂ θ₂ v a₂ g₂ ρ₂ M
  have f := bigJFixed_frame_inner hN hZ₂ hQ hR₂ hT n₂ z a₂ t₂ g₂ ν₂ M
  have paste {C : Type 2} [Category.{1} C] {A B C₁ D E F G H : C}
      {u : A ⟶ B} {w : C₁ ⟶ D} {x : E ⟶ F} {y : G ⟶ H}
      {p : B ⟶ D} {q : D ⟶ F} {r : F ⟶ H}
      {p' : A ⟶ C₁} {q' : C₁ ⟶ E} {r' : E ⟶ G}
      (a : u ≫ p = p' ≫ w) (b : w ≫ q = q' ≫ x) (c : x ≫ r = r' ≫ y) :
      u ≫ p ≫ q ≫ r = (p' ≫ q' ≫ r') ≫ y := by
    rw [reassoc_of% a, reassoc_of% b, c, Category.assoc, Category.assoc]
  have habc := paste a b c
  have hdef := paste d e f
  simp only [etalePullbackTwoIso_trans, Iso.trans_hom, NatTrans.comp_app] at habc hdef
  apply (cancel_epi (Path[n₁,θ₁,v;hN,hZ₁,hW,hT;M])).mp
  exact habc.trans ((congrArg (fun k => k ≫ (Path[z,t₂,g₂;hN,hQ,hR₂,hT;M])) eq).trans
    hdef.symm)

end HodgeAtoms
