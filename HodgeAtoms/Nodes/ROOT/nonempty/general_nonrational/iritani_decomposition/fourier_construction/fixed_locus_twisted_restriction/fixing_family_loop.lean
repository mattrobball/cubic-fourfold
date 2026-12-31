module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_unit_test
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.fixing_normalized
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.normalized_loop.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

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

/-- The composite of two changes of group, each followed by a product map, has the
composite change of group on the group coordinate. -/
theorem bigJFixed_family_point_fst_comp {S : Scheme.{u}} {G₀ G T : Over S} {Q P X : StackOver S}
    (σ : G₀ ⟶ G) (ρ : G ⟶ T) (w : StackOver.Hom Q P) (i : StackOver.Hom P X) :
    ((groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap G w).left) ≫ₛ
      (groupSchemeActionProductChangeGroup ρ P ≫ₛ (groupSchemeActionProductMap T i).left)) ≫ₛ
        actFst (G := T) X.toBase =
      actFst (G := G₀) Q.toBase ≫ₛ schemeStackMap (σ.left ≫ ρ.left) := by
  have va : ∀ {A B C D : StackInGroupoids.{u}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a ≫ₛ b) ≫ₛ c = a ≫ₛ (b ≫ₛ c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{u}) a b c
  exact (va _ _ _).trans ((congrArg
    (fun k => (groupSchemeActionProductChangeGroup σ Q ≫ₛ (groupSchemeActionProductMap G w).left) ≫ₛ k)
    (bigJFixed_family_point_fst ρ i)).trans ((va _ _ _).symm.trans
      ((congrArg (fun k => k ≫ₛ schemeStackMap ρ.left) (bigJFixed_family_point_fst σ w)).trans
        ((va _ _ _).trans (congrArg (fun k => actFst (G := G₀) Q.toBase ≫ₛ k)
          (schemeStackMap_comp_eq σ.left ρ.left).symm)))))

/-- A fixing comparison which is equality transport at the image of a section gives a
normalized loop on the family, in the presentation used to specialize the universal loop. -/
theorem bigJFixed_fixing_normalized_test {Q W U P Z M B W' : SchPseudofunctor.{0}}
    (π : W ⟶ Q) (r : U ⟶ P) (l : W ⟶ U) (w : Q ⟶ P) (v : l ≫ r ≅ π ≫ w)
    (h : U ⟶ Z) (i : P ⟶ M) {τ : Q ⟶ M} (c : w ≫ i ≅ τ)
    {pr act : Z ⟶ M} (b : r ≫ i ≅ h ≫ pr) (z : r ≫ i ≅ h ≫ act)
    {p p' : M ⟶ B} (ψ : p ≅ p') (hi : act ≫ p' = pr ≫ p') (u₀ : W' ⟶ W)
    (test : ∀ (V : Scheme.{0}) (x : W'.obj ⟨op V⟩),
      ∃ c', cellAt b.inv ⟨op V⟩ (F(l,⟨op V⟩).obj (F(u₀,⟨op V⟩).obj x)) =
        eqToHom c' ≫ cellAt z.inv ⟨op V⟩ (F(l,⟨op V⟩).obj (F(u₀,⟨op V⟩).obj x))) :
    let d := (α_ l r i).symm ≪≫ whiskerRightIso v i ≪≫ (α_ π w i) ≪≫ whiskerLeftIso π c
    let u := whiskerLeftIso pr ψ ≪≫ eqToIso hi.symm ≪≫ whiskerLeftIso act ψ.symm
    let ep := (α_ l h pr) ≪≫ whiskerLeftIso l b.symm ≪≫ d
    let ea := (α_ l h act) ≪≫ whiskerLeftIso l z.symm ≪≫ d
    ∃ v₀ : (π ≫ τ) ≫ p ≅ (π ≫ τ) ≫ p,
      bigJFixed_normalized_loop p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ v₀ := by
  intro d u ep ea
  obtain ⟨v₀,h1,h2⟩ := bigJFixed_fixing_normalized ψ hi h b z l d u₀
    (fun V x => test V.as.unop x)
  exact ⟨v₀,(bigJFixed_normalized_loop_iff p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ v₀).mpr ⟨h1,@h2⟩⟩

local notation "Iu[" T "," F "," X "," A "," α "]" =>
  coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) (F).val) X A α

/-- The coherent fixing cell gives a normalized loop on the family obtained from a unit
section by a change of group and a product map. -/
theorem bigJFixed_fixing_family_loop {S : Scheme.{0}} {G₀ G : Grp (Over S)} (T : Grp (Over S))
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
    ∃ v₀ : (π ≫ τ) ≫ p ≅ (π ≫ τ) ≫ p,
      bigJFixed_normalized_loop p pr act u (l ≫ h) (π ≫ τ) ep ea u₀ v₀ := by
  -- The two cells are left to be found from the test: given outright, Lean unfolds them.
  have key := bigJFixed_fixing_normalized_test
    (Q := St Q.X) (W := St (groupSchemeActionProduct G₀.X Q).X)
    (U := St (groupSchemeActionProduct G.X (OnBase F)).X) (P := St (OnBase F).X)
    (Z := St (groupSchemeActionProduct T.X (OnBase X)).X) (M := St (OnBase X).X)
    (W' := St Q.X)
    (groupSchemeActionProjectionPseudofunctor G₀.X Q)
    (groupSchemeActionProjectionPseudofunctor G.X (OnBase F))
    ((groupSchemeActionProductChangeGroup σ Q).vcomp (groupSchemeActionProductMap G.X w).left)
    w.left
    (@eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _ (bigJFixed_family_point_snd σ w))
    ((groupSchemeActionProductChangeGroup ρ (OnBase F)).vcomp
      (groupSchemeActionProductMap T.X Iu[T,F,X,A,α]).left)
    Iu[T,F,X,A,α].left c
    _ _
    ψ hi u₀
    (fun V x => bigJFixed_fixing_family_test T F X A α s θ hθ ρ σ w u₀ hu V x)
  exact key

end HodgeAtoms.Stack
