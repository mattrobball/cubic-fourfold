module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.changed_fixing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.change_group_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.family_point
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

attribute [local irreducible] groupSchemeActionProjectionPseudofunctor
set_option cleanup.letToHave false

/-- At a point whose group coordinate is the unit, the projection cell and the action cell
of a change of group differ by equality transport. -/
theorem bigJFixed_fixing_unit_test {S : Scheme.{0}} {G : Grp (Over S)} (T : Grp (Over S))
    (F X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj T) X.val)
    (α : (trivialCoherentAction (yonedaGrp.obj T) F.val).action ⟶ A.action)
    (s : StrictSliceGroupAction T X.val)
    (θ : Cell((groupSchemeActionProduct T.X (OnBase X)).X, (OnBase X).X;
      (coherentActionMorphism A).left,
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul))
    (hθ : IsStrictCoherentActionComparison A s
      (sliceExtensionDmStackGroupAction X.property.1 X.property.2 s).smul θ)
    (ρ : G.X ⟶ T.X) [IsMonHom ρ] {Q : StackOver S}
    (r : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G.X (OnBase F)).X)
    (hr : r.vcomp (actFst (G := G.X) (OnBase F).toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left))
    (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩) :
    let i := coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val) X A α
    let fix := coherentFixingCell T F X A α
    let b := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let z := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i.left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
      changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    ∃ c, cellAt b.inv ⟨op V⟩ (F(r,⟨op V⟩).obj x) =
      eqToHom c ≫ cellAt z.inv ⟨op V⟩ (F(r,⟨op V⟩).obj x) := by
  intro i fix b z
  have h1 : (F(groupSchemeActionProductChangeGroup ρ (OnBase F),⟨op V⟩).obj
        (F(r,⟨op V⟩).obj x)).fst.down.as =
      (F(groupSchemeActionProductChangeGroup ρ (OnBase F),⟨op V⟩).obj
        (F(r,⟨op V⟩).obj x)).fst.down.as ≫ T.X.hom ≫ (MonObj.one (X := T.X)).left :=
    bigJFixed_change_group_unit ρ r hr V x
  have h2 := bigJFixed_fix_unit T F X A α s θ hθ V
    (F(groupSchemeActionProductChangeGroup ρ (OnBase F),⟨op V⟩).obj (F(r,⟨op V⟩).obj x)) h1
  have h3 := bigJFixed_changed_fixing T F X i fix θ ρ V (F(r,⟨op V⟩).obj x) h2
  exact h3

/-- The unit test of a normalized fixing comparison along a family: the unit section of
a group, carried by a change of group and a product map, lands at a point where the
projection cell and the action cell differ by equality transport. -/
theorem bigJFixed_fixing_family_test {S : Scheme.{0}} {G₀ G : Grp (Over S)} (T : Grp (Over S))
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
    (u : StackInGroupoids.Hom Q.X (groupSchemeActionProduct G₀.X Q).X)
    (hu : u.vcomp (actFst (G := G₀.X) Q.toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G₀.X)).left))
    (V : Scheme.{0}) (x : (St Q.X).obj ⟨op V⟩) :
    let l : StackInGroupoids.Hom (groupSchemeActionProduct G₀.X Q).X
        (groupSchemeActionProduct G.X (OnBase F)).X :=
      (groupSchemeActionProductChangeGroup σ Q).vcomp (groupSchemeActionProductMap G.X w).left
    let i := coherentActionUnderlyingMap T F (trivialCoherentAction (yonedaGrp.obj T) F.val) X A α
    let fix := coherentFixingCell T F X A α
    let b := changeGroupProjectionCell (G := G) (T := T) ρ F X i
    let z := @eqToIso _ Pseudofunctor.StrongTrans.homCategory _ _
      (congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k i.left)
        (trivialDmStackGroupAction_smul_eq_proj G F).symm) ≪≫
      changeGroupActionCell (G := G) (T := T) ρ F X i fix θ
    ∃ c, cellAt b.inv ⟨op V⟩ (F(l,⟨op V⟩).obj (F(u,⟨op V⟩).obj x)) =
      eqToHom c ≫ cellAt z.inv ⟨op V⟩ (F(l,⟨op V⟩).obj (F(u,⟨op V⟩).obj x)) := by
  intro l
  have hσ : (MonObj.one (X := G₀.X)).left ≫ σ.left = (MonObj.one (X := G.X)).left := by
    rw [← Over.comp_left, IsMonHom.one_hom]
  have va : ∀ {A B C D : StackInGroupoids.{0}} (a : StackInGroupoids.Hom A B)
      (b : StackInGroupoids.Hom B C) (c : StackInGroupoids.Hom C D),
      (a.vcomp b).vcomp c = a.vcomp (b.vcomp c) :=
    fun a b c => Category.assoc (obj := StackInGroupoids.{0}) a b c
  have hl : l.vcomp (actFst (G := G.X) (OnBase F).toBase) =
      (actFst (G := G₀.X) Q.toBase).vcomp (schemeStackMap σ.left) :=
    bigJFixed_family_point_fst σ w
  have hs : (schemeStackMap (MonObj.one (X := G₀.X)).left).vcomp (schemeStackMap σ.left) =
      schemeStackMap (MonObj.one (X := G.X)).left :=
    (schemeStackMap_comp_eq _ _).symm.trans (congrArg schemeStackMap hσ)
  have hr : (u.vcomp l).vcomp (actFst (G := G.X) (OnBase F).toBase) =
      Q.toBase.vcomp (schemeStackMap (MonObj.one (X := G.X)).left) :=
    (va _ _ _).trans ((congrArg (fun k => u.vcomp k) hl).trans ((va _ _ _).symm.trans
      ((congrArg (fun k => Pseudofunctor.StrongTrans.vcomp k (schemeStackMap σ.left)) hu).trans
        ((va _ _ _).trans (congrArg (fun k => Q.toBase.vcomp k) hs)))))
  have aux : ∀ {A B C : SchPseudofunctor.{0}} (f : A ⟶ B) (g : B ⟶ C)
      (W : LocallyDiscrete Scheme.{0}ᵒᵖ) (a : A.obj W),
      F(g,W).obj (F(f,W).obj a) = F(Pseudofunctor.StrongTrans.vcomp f g,W).obj a :=
    fun _ _ _ _ => rfl
  have key := bigJFixed_fixing_unit_test T F X A α s θ hθ ρ (u.vcomp l) hr V x
  rw [aux u l ⟨op V⟩ x]
  exact key

end HodgeAtoms.Stack
