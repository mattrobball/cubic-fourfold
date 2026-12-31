module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_torsor_action_overlap
public import HodgeAtoms.Nodes.Concepts.dm_equivariant_torsor_object_marking
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm

public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.edge
import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.triangle

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
open Bicategory

namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- Reverse the three arrows in a triangle before applying a functor,
retaining the changes between its repeated vertices. -/
theorem mappedInverseTriangle {C E : Type*} [Category* C] [Category* E]
    [IsGroupoid C] (F : C ⥤ E) {x₀ x₁ x₂ y₀ y₁ y₂ : C}
    {i : x₀ ⟶ x₁} {j : y₁ ⟶ x₂} {k : y₀ ⟶ y₂}
    {a : x₀ ⟶ y₀} {b : x₁ ⟶ y₁} {c : x₂ ⟶ y₂}
    {I : x₁ ⟶ x₀} {J : x₂ ⟶ y₁} {K : y₂ ⟶ y₀}
    (h : i ≫ b ≫ j ≫ c = a ≫ k)
    (hi : i ≫ I = 𝟙 _) (hj : j ≫ J = 𝟙 _) (hk : k ≫ K = 𝟙 _) :
    F.map c ≫ F.map K = F.map J ≫ inv (F.map b) ≫ F.map I ≫ F.map a := by
  have e : c ≫ K = J ≫ inv b ≫ I ≫ a := by
    apply (cancel_epi (i ≫ b ≫ j)).mp
    simp only [Category.assoc]
    rw [← Category.assoc j J, hj, Category.id_comp, IsIso.hom_inv_id_assoc,
      ← Category.assoc i I, hi, Category.id_comp, ← Category.assoc j, ← Category.assoc b,
      ← Category.assoc i, h, Category.assoc, hk, Category.comp_id]
  simpa only [Functor.map_comp, Functor.map_inv] using congrArg F.map e

/-- Conjugating the inverse kernel-pair cell by a marked atlas square gives
the overlap triangle, including the changes between repeated vertices. -/
theorem kernelAtlasTriangle {P Z X Q : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom P Z) (p : StackInGroupoids.Hom P X)
    (B : StackInGroupoids.Hom Z Q) (A : StackInGroupoids.Hom X Q)
    (η : (q ≫ B : P.toSchPseudofunctor ⟶ Q.toSchPseudofunctor) ≅ p ≫ A) :
  let R := twoFibreProductStack q q
  let a := TauCeti.Stack.twoFiberProduct.fst.{u + 1,u} q q
  let b := TauCeti.Stack.twoFiberProduct.snd.{u + 1,u} q q
  ∀ (δ : (a ≫ q : R.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) ≅ b ≫ q) (D : StackInGroupoids.{u})
    (i j k : StackInGroupoids.Hom D R)
    (h₀ : i.vcomp a = k.vcomp a) (h₁ : i.vcomp b = j.vcomp a) (h₂ : j.vcomp b = k.vcomp b),
    let cell (l : StackInGroupoids.Hom D R) :=
      (associator (B := SchPseudofunctor.{u}) l a q) ≪≫
      whiskerLeftIso (B := SchPseudofunctor.{u}) l δ ≪≫ (associator (B := SchPseudofunctor.{u}) l b q).symm
    cell i ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) q ≪≫ cell j ≪≫ whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) q =
      whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) q ≪≫ cell k →
    ∀ V x,
      let F := (A.app V).toFunctor
      let G := (B.app V).toFunctor
      let β := fun l : StackInGroupoids.Hom D R =>
        cellAt η.inv V ((b.app V).toFunctor.obj ((l.app V).toFunctor.obj x)) ≫
        G.map (cellAt δ.inv V ((l.app V).toFunctor.obj x)) ≫
        cellAt η.hom V ((a.app V).toFunctor.obj ((l.app V).toFunctor.obj x))
      let v := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) p
      let w := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) p
      let z := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) p
      F.map (cellAt z.hom V x) ≫ β k =
        β j ≫ inv (F.map (cellAt w.hom V x)) ≫ β i ≫ F.map (cellAt v.hom V x) := by
  intro R a b δ D i j k h₀ h₁ h₂ cell hc V x F G β v w z
  let L (l : StackInGroupoids.Hom D R) := (l.app V).toFunctor.obj x
  let s (l : StackInGroupoids.Hom D R) := cellAt η.inv V ((a.app V).toFunctor.obj (L l))
  let t (l : StackInGroupoids.Hom D R) := cellAt η.inv V ((b.app V).toFunctor.obj (L l))
  let u := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₀) q
  let y := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₁) q
  let r := whiskerRightIso (B := SchPseudofunctor.{u}) (eqToIso h₂) q
  have hh : cellAt δ.hom V (L i) ≫ cellAt y.hom V x ≫ cellAt δ.hom V (L j) ≫
      cellAt r.hom V x = cellAt u.hom V x ≫ cellAt δ.hom V (L k) := by
    have m (l : StackInGroupoids.Hom D R) : cellAt (cell l).hom V x = cellAt δ.hom V (L l) := by
      change 𝟙 _ ≫ cellAt δ.hom V (L l) ≫ 𝟙 _ = _
      simp
    rw [← m, ← m, ← m]
    exact congrArg (fun f => cellAt f.hom V x) hc
  have he (l : StackInGroupoids.Hom D R) :
      cellAt δ.hom V (L l) ≫ cellAt δ.inv V (L l) = 𝟙 _ :=
    congrArg (fun f => cellAt f V (L l)) δ.hom_inv_id
  have tri := mappedInverseTriangle G hh (he i) (he j) (he k)
  have ed (l : StackInGroupoids.Hom D R) :
      t l ≫ G.map (cellAt δ.inv V (L l)) = β l ≫ s l := by
    have h : cellAt η.hom V ((a.app V).toFunctor.obj (L l)) ≫ s l = 𝟙 _ :=
      congrArg (fun f => cellAt f V ((a.app V).toFunctor.obj (L l))) η.hom_inv_id
    dsimp only [β, t, L] at h ⊢
    rw [Category.assoc, Category.assoc, h]
    erw [Category.comp_id]
  refine atlasTriangleTransport (s i) (t i) (t j) (s k) (s j) (t k) tri
    (ed i) (ed j) (ed k) ?_ ?_ ?_
  · exact ((η.inv.as.app V).toNatTrans.naturality
      (cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := P.toSchPseudofunctor)) _ _ h₀).hom V x)).symm
  · exact ((η.inv.as.app V).toNatTrans.naturality
      (cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := P.toSchPseudofunctor)) _ _ h₁).hom V x)).symm
  · exact ((η.inv.as.app V).toNatTrans.naturality
      (cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory (F := D.toSchPseudofunctor) (G := P.toSchPseudofunctor)) _ _ h₂).hom V x)).symm

end HodgeAtoms.Stack
