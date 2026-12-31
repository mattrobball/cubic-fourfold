module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.is_restricted_action_groupoid_iso
import HodgeAtoms.Nodes.Concepts.fixed_obstruction_descent_iso.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.good_pair_torsor_frame.change_projection
public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

/-- Compare two squares after changing the intermediate isomorphisms of their faces. -/
theorem marking_square_cancel {C : Type*} [Category* C] {A B U V X Y M N : C}
    (j : A ≅ U) (k : B ≅ V) (l : A ≅ X) (m : B ≅ Y)
    (a : U ≅ M) (b : V ≅ N) (c : X ≅ M) (d : Y ≅ N)
    (t : A ≅ B) (f : M ≅ N)
    (h : l.hom ≫ c.hom = j.hom ≫ a.hom)
    (g : m.hom ≫ d.hom = k.hom ≫ b.hom) :
    CommSq (j ≪≫ a).hom t.hom f.hom (k ≪≫ b).hom ↔
      l.symm ≪≫ t ≪≫ m = c ≪≫ f ≪≫ d.symm := by
  refine (show CommSq (j ≪≫ a).hom t.hom f.hom (k ≪≫ b).hom ↔ (j ≪≫ a).hom ≫ f.hom = t.hom ≫ (k ≪≫ b).hom from ⟨fun e => e.w, fun e => ⟨e⟩⟩).trans ?_
  rw [Iso.ext_iff]
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [Iso.inv_comp_eq, ← cancel_mono d.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, g]
  rw [← Category.assoc l.hom, h, Category.assoc, eq_comm]

variable {S : Scheme.{u}} {G : Over S} [GrpObj G] {X : StackOver S}
variable {P Z : StackInGroupoids.{u}} (q : StackInGroupoids.Hom P Z)
variable (p : StackInGroupoids.Hom P X.X) (action : DmStackGroupAction (G := G) X.X X.toBase)
variable (O : DmTorsorActionOverlap q p action)
variable (hX : IsDeligneMumford X.X) (hP : IsDeligneMumford P) (hZ : IsDeligneMumford Z)
variable (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
variable (hTriple : IsDeligneMumford (tripDom (G := G) X.toBase))

/-- A marking is the identification of the kernel pair descent with the restriction of
the equivariant descent along the supplied overlap, also after a change of projection. -/
theorem torsorMarking_iff_restriction
    (p' : StackInGroupoids.Hom P X.X)
    (e : @Iso (P.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory p' p)
    (hR : IsDeligneMumford (twoFibreProductStack q q))
    {E : DerivedCategory (DifferentialStackModules Z)}
    {A : DerivedCategory (DifferentialStackModules X.X)}
    (j : (dmStackDerivedPullback q hZ hP).obj E ≅ (dmStackDerivedPullback p hX hP).obj A)
    (α : EquivariantActionGroupoidDescent S G hX action A hGX
      (smallEtaleHasDerivedCategory _) hTriple (smallEtaleHasDerivedCategory _)) :
  let R := twoFibreProductStack q q
  let a : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q q
  let b : StackInGroupoids.Hom R P := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} q q
  let product := (groupSchemeActionProduct G X).X
  let s : StackInGroupoids.Hom product X.X := groupSchemeActionProjectionPseudofunctor G X
  let θ := dmDerivedPullbackSquareOfTwoCell (W := R) (U := P) (V := P) (X := Z)
    q a q b (twoFibreProductComm.{u, u + 1} q q) hZ hP hP hR
  let j' := j ≪≫ ((dmEtaleDerivedTwoMorphism hX hP e).app A).symm
  DmEquivariantTorsorObjectMarking q p action O hX hP hZ hGX hTriple j α ↔
    ((dmStackDerivedPullback a hP hR).mapIso j').symm ≪≫ θ.app E ≪≫
      (dmStackDerivedPullback b hP hR).mapIso j' =
    fixedObstructionDescentIso p' O.transition s action.smul a b
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) a e ≪≫ O.before)
      (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) b e ≪≫ O.afterAction)
      hX hP hGX hR A α.descentIso := by
  intro R a b product s θ j'
  rw [fixedObstructionDescentIso_def]
  unfold DmEquivariantTorsorObjectMarking
  refine marking_square_cancel
    ((dmStackDerivedPullback a hP hR).mapIso j) ((dmStackDerivedPullback b hP hR).mapIso j)
    _ _ ((dmDerivedPullbackSquareOfTwoCell p a s O.transition O.before hX hP hGX hR).app A)
    ((dmDerivedPullbackSquareOfTwoCell p b action.smul O.transition O.afterAction hX hP hGX hR).app A)
    _ _ (θ.app E) ((dmStackDerivedPullback O.transition hGX hR).mapIso α.descentIso) ?_ ?_ <;>
    simp only [j', Functor.mapIso_hom, Iso.trans_hom, Iso.symm_hom, Iso.app_inv, Iso.app_hom,
      dmDerivedPullbackSquareOfTwoCell_change_projection, Functor.map_comp, Category.assoc] <;>
    rw [← Functor.map_comp_assoc _ ((dmEtaleDerivedTwoMorphism hX hP e).inv.app A), Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Category.id_comp]

end HodgeAtoms
