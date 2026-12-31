module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.trivial_truncated.pulled_back_marking
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_fibre_product_is_dm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws

/-!
# The marking of an object pulled back from the base of a torsor

Let `q : P ⟶ Z` be a cover, `π : Z ⟶ X` a map to a stack with an action, and `p : P ⟶ X` a map
isomorphic to `q` followed by `π`. An object on `Z` which is pulled back from an object on `X` whose
descent isomorphism comes from a 2-cell is marked on the cover by that descent, as soon as the
2-cells of the overlap agree.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory Pseudofunctor.StrongTrans.homCategory
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- The formal step for the marking square. -/
private theorem marking_formal {C : Type*} [Category C] {A B A' B' M M' N Y Y₁ : C}
    {ja : A ⟶ A'} {ca : A' ⟶ M} {θ : A ⟶ B} {jb : B ⟶ B'} {cb : B' ⟶ M'}
    {mid : M ⟶ M'} {after : M' ⟶ Y₁} {before : M ⟶ N} {turn : N ⟶ Y₁} {W : C}
    (cs : N ≅ W) (cm : Y₁ ≅ Y) {t : W ⟶ Y}
    (h₁ : ja ≫ ca ≫ mid = θ ≫ jb ≫ cb) (h₂ : turn ≫ cm.hom = cs.hom ≫ t)
    (h₃ : mid ≫ after = before ≫ turn) :
    (ja ≫ ca ≫ before ≫ cs.hom) ≫ t = θ ≫ jb ≫ cb ≫ after ≫ cm.hom := by
  have e : θ ≫ jb ≫ cb ≫ after ≫ cm.hom = (θ ≫ jb ≫ cb) ≫ after ≫ cm.hom := by
    simp only [Category.assoc]
  rw [e, ← h₁]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, h₂]

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
  (π : StackInGroupoids.Hom Z X.X)
  (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
  (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
  (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
  (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- For an action whose descent isomorphism on `K` comes from the equality of the action map with
the projection, every object pulled back from `X` is marked by that descent. The overlap may be
taken with any given map to the action groupoid lying over the first face. -/
theorem exists_overlap_pulledBackMarking (lam : Cell(P, X.X; p, q.vcomp π))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (m : E ≅ (dmStackDerivedPullback π hX hZ).obj K)
    (α : EquivariantActionGroupoidDescent S G hX action K hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _))
    (h : groupSchemeActionProjectionPseudofunctor G X = action.smul)
    (hα : α.descentIso = (dmEtaleDerivedTwoMorphism hX hGX (eqToIso h)).app K)
    (T : StackInGroupoids.Hom (twoFibreProductStack q q) (groupSchemeActionProduct G X).X)
    (hT : T.vcomp (groupSchemeActionProjectionPseudofunctor G X) =
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q).vcomp p) :
    ∃ O : DmTorsorActionOverlap q p action, O.transition = T ∧
      DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple
        (pulledBackMarking q π p hX hZ hP lam m) α := by
  let R := twoFibreProductStack q q
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let s : StackInGroupoids.Hom (groupSchemeActionProduct G X).X X.X :=
    groupSchemeActionProjectionPseudofunctor G X
  let before : Cell(R, X.X; a.vcomp p, T.vcomp s) := eqToIso hT.symm
  let mid : Cell(R, X.X; a.vcomp p, b.vcomp p) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a lam ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) a q π).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) (twoFibreProductComm.{u, u + 1} q q) π ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) b q π ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b lam.symm
  let turn : Cell(R, X.X; T.vcomp s, T.vcomp action.smul) :=
    Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) T (eqToIso h)
  let after : Cell(R, X.X; b.vcomp p, T.vcomp action.smul) := mid.symm ≪≫ before ≪≫ turn
  refine ⟨⟨T, before, after⟩, rfl, ⟨?_⟩⟩
  have hR : IsDeligneMumford R := dmStackFibreProduct_isDeligneMumford q q hP hZ hP
  have h₁ := pulledBackMarking_overlap q π p hX hZ hP hR lam m a b (twoFibreProductComm.{u, u + 1} q q)
  have h₂ := dmDerivedPullbackCompIso_whiskerLeft_app hX hGX hR T (eqToIso h) K
  have h₃ : (dmEtaleDerivedTwoMorphism hX hR mid).hom.app K ≫
      (dmEtaleDerivedTwoMorphism hX hR after).hom.app K =
      (dmEtaleDerivedTwoMorphism hX hR before).hom.app K ≫
        (dmEtaleDerivedTwoMorphism hX hR turn).hom.app K := by
    rw [← dmEtaleDerivedTwoMorphism_trans_app, ← dmEtaleDerivedTwoMorphism_trans_app]
    exact congrArg (fun z => (dmEtaleDerivedTwoMorphism hX hR z).hom.app K)
      (Iso.self_symm_id_assoc mid (before ≪≫ turn))
  have h₄ : (dmStackDerivedPullback T hGX hR).map α.descentIso.hom =
      (dmStackDerivedPullback T hGX hR).map
        ((dmEtaleDerivedTwoMorphism hX hGX (eqToIso h)).hom.app K) :=
    congrArg (fun z : _ ≅ _ => (dmStackDerivedPullback T hGX hR).map z.hom) hα
  refine (congrArg (_ ≫ ·) h₄).trans ?_
  exact marking_formal ((dmDerivedPullbackCompIso s T hX hGX hR).app K)
    ((dmDerivedPullbackCompIso action.smul T hX hGX hR).app K) h₁ h₂ h₃

end HodgeAtoms
