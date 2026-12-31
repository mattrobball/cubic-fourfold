module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_family_loop
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_point

public section

set_option autoImplicit false
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "F(" f "," V ")" => ((f).app V).toFunctor

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj
local notation "OnBase" Y:max => StackOver.ofSlice (Y).val (Y).property.1 (Y).property.2
local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local infixr:80 " ≫ₛ " => Pseudofunctor.StrongTrans.vcomp

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option cleanup.letToHave false

universe u

local notation "Iu[" T "," F "," X "," A "," α "]" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A α

/-- The coherent fixing cell gives a normalized loop on the family obtained from a unit
section by a change of group and a product map, and this loop restricts, along sections of the
two projections at a group point, to the fixing loop of the base at that point. -/
theorem bigJFixed_fixing_family_point {S : Scheme.{0}} {G₀ G : Grp (Over S)} (T : Grp (Over S))
    (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (s : StrictSliceGroupAction T X.val)
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left,
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul))
    (hθ : IsStrictCoherentActionComparison A s
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul θ)
    (ρ : G.X ⟶ T.X) [IsMonHom ρ] (σ : G₀.X ⟶ G.X) [IsMonHom σ] {Q : StackOver S}
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X)
    (hu : u₀.vcomp (actFst (G := G₀.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G₀.X)).left))
    (z₀ : Over.mk (𝟙 S) ⟶ G₀.X)
    (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X)
    (sF : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
    (hQ : sQ ≫ₛ actFst (G := G₀.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left)
    (hQ' : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G₀.X Q =
      Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)
    (hF : sF ≫ₛ actFst (G := G.X) (OnBase F).toBase =
      (OnBase F).toBase ≫ₛ schemeStackMap (z₀ ≫ σ).left)
    (hF' : sF ≫ₛ groupSchemeActionProjectionPseudofunctor G.X (OnBase F) =
      Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor)
    {τ : St Q.X ⟶ St (OnBase X).X}
    (c : Cell(Q.X, (OnBase X).X;
      Pseudofunctor.StrongTrans.vcomp (w.left : StackInGroupoids.Hom Q.X (OnBase F).X)
        (Iu[T,F,X,A,α].left : StackInGroupoids.Hom (OnBase F).X (OnBase X).X), τ))
    {B : SchPseudofunctor.{0}} {p p' : St (OnBase X).X ⟶ B} (ψ : p ≅ p')
    (hi : Pseudofunctor.StrongTrans.vcomp
        (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul p' =
      Pseudofunctor.StrongTrans.vcomp
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) p') :
    let π : St (groupSchemeActionProduct G₀.X Q).X ⟶ St Q.X :=
      groupSchemeActionProjectionPseudofunctor G₀.X Q
    let r : St (groupSchemeActionProduct G.X (OnBase F)).X ⟶ St (OnBase F).X :=
      groupSchemeActionProjectionPseudofunctor G.X (OnBase F)
    let l : St (groupSchemeActionProduct G₀.X Q).X ⟶ St (groupSchemeActionProduct G.X (OnBase F)).X :=
      (groupSchemeActionProductChangeGroup σ Q).vcomp (groupSchemeActionProductMap G.X w).left
    let w₁ : St Q.X ⟶ St (OnBase F).X := w.left
    let i : St (OnBase F).X ⟶ St (OnBase X).X := Iu[T,F,X,A,α].left
    let h : St (groupSchemeActionProduct G.X (OnBase F)).X ⟶
        St (groupSchemeActionProduct T.X (OnBase X)).X :=
      (groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
        (groupSchemeActionProductMap T.X Iu[T,F,X,A,α]).left
    let pr : St (groupSchemeActionProduct T.X (OnBase X)).X ⟶ St (OnBase X).X :=
      groupSchemeActionProjectionPseudofunctor T.X (OnBase X)
    let act : St (groupSchemeActionProduct T.X (OnBase X)).X ⟶ St (OnBase X).X :=
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul
    let v : l ≫ r ≅ π ≫ w₁ :=
      @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (bigJFixed_family_point_snd σ w)
    let b : r ≫ i ≅ h ≫ pr := changeGroupProjectionCell (G := G) (T := T) ρ F X Iu[T,F,X,A,α]
    let z : r ≫ i ≅ h ≫ act := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k Iu[T,F,X,A,α].left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
      changeGroupActionCell (G := G) (T := T) ρ F X Iu[T,F,X,A,α] (coherentFixingCell T F X A α) θ
    let d := (α_ l r i).symm ≪≫ whiskerRightIso v i ≪≫ (α_ π w₁ i) ≪≫ whiskerLeftIso π c
    let u := whiskerLeftIso pr ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso act ψ.symm
    let ep := (α_ l h pr) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let ea := (α_ l h act) ≪≫ whiskerLeftIso l z.symm ≪≫ d
    let sq : St Q.X ⟶ St (groupSchemeActionProduct G₀.X Q).X := sQ
    let sf : St (OnBase F).X ⟶ St (groupSchemeActionProduct G.X (OnBase F)).X := sF
    let a := (α_ sf r i).symm ≪≫ whiskerRightIso (eqToIso (hF' : sf ≫ r = 𝟙 _)) i ≪≫ (λ_ i)
    let bp := (α_ sf h pr) ≪≫ whiskerLeftIso sf b.symm ≪≫ a
    let ba := (α_ sf h act) ≪≫ whiskerLeftIso sf z.symm ≪≫ a
    let jp := whiskerRightIso (Iso.refl (w₁ ≫ sf ≫ h)) pr ≪≫
      (α_ w₁ (sf ≫ h) pr) ≪≫ whiskerLeftIso w₁ bp ≪≫ c
    let ja := whiskerRightIso (Iso.refl (w₁ ≫ sf ≫ h)) act ≪≫
      (α_ w₁ (sf ≫ h) act) ≪≫ whiskerLeftIso w₁ ba ≪≫ c
    ∃ v₀ : (π ≫ τ) ≫ p ≅ (π ≫ τ) ≫ p,
      bigJFixed_normalized_loop p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ v₀ ∧
      bigJFixed_domain_loop p pr act u (w₁ ≫ sf ≫ h) τ jp ja (τ ≫ p) (𝟙 _) (ρ_ _).symm
        (bigJFixed_section_loop (eqToIso (hQ' : sq ≫ π = 𝟙 _)) (τ ≫ p)
          ((α_ π τ p).symm ≪≫ v₀ ≪≫ (α_ π τ p))) := by
  have key := bigJFixed_fixing_family_loop T F X A α s θ hθ ρ σ w u₀ hu c ψ hi
  exact Exists.imp (fun v₀ hv => ⟨hv, bigJFixed_fixing_point
    (Q := St Q.X) (W := St (groupSchemeActionProduct G₀.X Q).X)
    (U := St (groupSchemeActionProduct G.X (OnBase F)).X) (P := St (OnBase F).X)
    (Z := St (groupSchemeActionProduct T.X (OnBase X)).X) (M := St (OnBase X).X)
    (groupSchemeActionProjectionPseudofunctor G₀.X Q)
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
    ((groupSchemeActionProductChangeGroup σ Q).vcomp (groupSchemeActionProductMap G.X w).left)
    w.left
    (bigJFixed_family_point_snd σ w)
    sQ sF hQ' hF'
    (bigJFixed_family_point σ w z₀ sQ sF hQ hQ' hF hF')
    ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
      (groupSchemeActionProductMap T.X Iu[T,F,X,A,α]).left)
    Iu[T,F,X,A,α].left c
    _ _ _ _ _ _ u₀ v₀ hv⟩) key

end HodgeAtoms.Stack
