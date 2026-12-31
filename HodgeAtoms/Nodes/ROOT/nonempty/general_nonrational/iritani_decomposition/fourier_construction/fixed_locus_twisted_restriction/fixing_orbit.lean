module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_family_point
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.section_realize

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

local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "U(" T ")" => twoFibreProductStack (PrestableTheory.p T) (PrestableTheory.q T)


local notation "base" => Spec (CommRingCat.of ℂ)
local notation "YS(" Y ")" =>
  (⟨schemeStack (SmoothProjectiveComplexVariety.scheme Y),schemeStackMap (SmoothProjectiveComplexVariety.structureMap Y)⟩ : StackOver base)
local notation "fst(" f "," g ")" => TauCeti.Stack.twoFiberProduct.fst.{1,0} f g

/-- The actual fixed point loop lies in the section predicate of the common target action. -/
theorem bigJFixed_fixing_orbit {Y : SmoothProjectiveComplexVariety} {k : ℕ} {β : H₂(Y)}
    (P : PrestableTheory Y k β)
    {G₀ G : Grp (Over base)} (T : Grp (Over base))
    (F : FppfSliceStack base) :
    letI := degreeStableMapProperty_isClosed Y k β
    let X : FppfSliceStack base :=
      ⟨(degreeStableMapProperty Y k β).fullsubcategory,
        HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y k β,
        HilbertGraph.homologicalDegreeComponent_isStack.{0} Y k β⟩
    ∀ (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (s : StrictSliceGroupAction T X.val)
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left,
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul))
    (_hθ : IsStrictCoherentActionComparison A s
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul θ)
    (ρ : G.X ⟶ T.X) [IsMonHom ρ] (σ : G₀.X ⟶ G.X) [IsMonHom σ] {Q : StackOver base}
    (w : StackOver.Hom Q (OnBase F))
    (u₀ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X)
    (_hu : u₀.vcomp (actFst (G := G₀.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G₀.X)).left))
    (z₀ : Over.mk (𝟙 base) ⟶ G₀.X)
    (sQ : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X)
    (sF : StackInGroupoids.Hom (OnBase F).X (groupSchemeActionProduct G.X (OnBase F)).X)
    (_hQ : sQ ≫ₛ actFst (G := G₀.X) Q.toBase = Q.toBase ≫ₛ schemeStackMap z₀.left)
    (hQ' : sQ ≫ₛ groupSchemeActionProjectionPseudofunctor G₀.X Q =
      Pseudofunctor.StrongTrans.id Q.X.toSchPseudofunctor)
    (_hF : sF ≫ₛ actFst (G := G.X) (OnBase F).toBase =
      (OnBase F).toBase ≫ₛ schemeStackMap (z₀ ≫ σ).left)
    (hF' : sF ≫ₛ groupSchemeActionProjectionPseudofunctor G.X (OnBase F) =
      Pseudofunctor.StrongTrans.id (OnBase F).X.toSchPseudofunctor)
    (x : StackOver.Hom Q M(Y,k,β))
    (c : Cell(Q.X, (OnBase X).X;
      Pseudofunctor.StrongTrans.vcomp (w.left : StackInGroupoids.Hom Q.X (OnBase F).X)
        (Iu[T,F,X,A,α].left : StackInGroupoids.Hom (OnBase F).X (OnBase X).X), x.left))
    {p' : St M(Y,k,β).X ⟶ St P.B} (ψ : (show St M(Y,k,β).X ⟶ St P.B from P.p) ≅ p')
    (hi : Pseudofunctor.StrongTrans.vcomp
        (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul p' =
      Pseudofunctor.StrongTrans.vcomp
        (groupSchemeActionProjectionPseudofunctor T.X (OnBase X)) p')
    (K : TwoFiberProductActionPackage (M := M(Y,k,β)) (B := P.B) (C := P.C) P.p p' P.q ψ
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s) hi)
    {L : Over base} [GrpObj L]
    (aY : DmStackGroupAction (G := L) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (bY : DmStackGroupAction (G := T.X) (schemeStack Y.scheme) (schemeStackMap Y.structureMap))
    (δ : T.X ⟶ L)
    (_ha : bY.smul = (groupSchemeActionProductChangeGroup δ YS(Y)).vcomp aY.smul)
    (_mF : EquivariantDmStackMorphism (twoFibreProductStack P.p P.q) (schemeStack Y.scheme)
      (fst(P.p,P.q).vcomp M(Y,k,β).toBase) (schemeStackMap Y.structureMap) P.theory.F K.action bY)
    (t : St (groupSchemeActionProduct G₀.X Q).X ⟶ St (schemeStack L.left)),
    let τ : St Q.X ⟶ St (OnBase X).X := x.left
    let p : St M(Y,k,β).X ⟶ St P.B := P.p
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
    let _ep := (α_ l h pr) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let _ea := (α_ l h act) ≪≫ whiskerLeftIso l z.symm ≪≫ d
    let sq : St Q.X ⟶ St (groupSchemeActionProduct G₀.X Q).X := sQ
    let sf : St (OnBase F).X ⟶ St (groupSchemeActionProduct G.X (OnBase F)).X := sF
    let a := (α_ sf r i).symm ≪≫ whiskerRightIso (eqToIso (hF' : sf ≫ r = 𝟙 _)) i ≪≫ (λ_ i)
    let bp := (α_ sf h pr) ≪≫ whiskerLeftIso sf b.symm ≪≫ a
    let ba := (α_ sf h act) ≪≫ whiskerLeftIso sf z.symm ≪≫ a
    let jp := whiskerRightIso (Iso.refl (w₁ ≫ sf ≫ h)) pr ≪≫
      (α_ w₁ (sf ≫ h) pr) ≪≫ whiskerLeftIso w₁ bp ≪≫ c
    let ja := whiskerRightIso (Iso.refl (w₁ ≫ sf ≫ h)) act ≪≫
      (α_ w₁ (sf ≫ h) act) ≪≫ whiskerLeftIso w₁ ba ≪≫ c
    ((l ≫ h).vcomp (actFst (G := T.X) (OnBase X).toBase)).vcomp (schemeStackMap δ.left) = t →
    let us := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (hQ' : sq ≫ π = 𝟙 _)
    ∃ V, bigJFixed_section_loops π u₀ us aY t x P V ∧
    ∃ ω, V ω ∧ bigJFixed_domain_loop p pr act u (w₁ ≫ sf ≫ h) τ jp ja (τ ≫ p) (𝟙 _) (ρ_ _).symm ω := by
  intro X A α s θ hθ ρ hρ σ hσ Q w u₀ hu z₀ sQ sF hQ hQ' hF hF' x c p' ψ hi K L hL aY bY δ ha mF t
    τ p π r l w₁ i h pr act v b z d u ep ea sq sf a bp ba jp ja hg us
  obtain ⟨v₀,hv,hh⟩ := bigJFixed_fixing_family_point T F X A α s θ hθ ρ σ w u₀ hu z₀ sQ sF
    hQ hQ' hF hF' (τ := τ) c (p := p) ψ hi
  obtain ⟨V,hV,hω⟩ := bigJFixed_section_realize π u₀ us aY t x P T.X bY δ ha p' ψ
    (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s) hi K mF (l ≫ h) ep hg ea v₀ hv
  exact ⟨V,hV,_,hω,hh⟩

end HodgeAtoms.Stack
