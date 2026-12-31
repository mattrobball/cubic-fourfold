module

import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.obj

public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.kernel_projection
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_lift_aug
import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.cube_map.api

public section

open CategoryTheory Limits Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- The two projection squares are strictly commutative, and their
equality cells paste to the kernel pair comparison on each fibre. -/
theorem kernelPairProjectionPaste {V P U Z : StackInGroupoids.{0}}
    (f : StackInGroupoids.Hom V U) (q : StackInGroupoids.Hom P Z)
    (π : StackInGroupoids.Hom V P) (ρ : StackInGroupoids.Hom U Z)
    (c : Cell(V, Z; f ≫ ρ, π ≫ q)) (hc : IsTwoCartesianWithCell ρ q f π c) :
    let k : StackInGroupoids.Hom (twoFibreProductStack f f) (twoFibreProductStack q q) := twoFiberProductCubeMap q q f f π π ρ c.symm c.symm
    ∃ (ha : @Eq ((TauCeti.Stack.twoFiberProduct f f) ⟶ P.toSchPseudofunctor) ((TauCeti.Stack.twoFiberProduct.fst f f).vcomp π)
        (k.vcomp (TauCeti.Stack.twoFiberProduct.fst q q)))
      (hb : @Eq ((TauCeti.Stack.twoFiberProduct f f) ⟶ P.toSchPseudofunctor) ((TauCeti.Stack.twoFiberProduct.snd f f).vcomp π)
        (k.vcomp (TauCeti.Stack.twoFiberProduct.snd q q))),
      IsTwoCartesianWithCell (F' := twoFibreProductStack f f) (X' := twoFibreProductStack q q)
        π (TauCeti.Stack.twoFiberProduct.fst q q) (TauCeti.Stack.twoFiberProduct.fst f f) k (eqToIso ha) ∧
      IsTwoCartesianWithCell (F' := twoFibreProductStack f f) (X' := twoFibreProductStack q q)
        π (TauCeti.Stack.twoFiberProduct.snd q q) (TauCeti.Stack.twoFiberProduct.snd f f) k (eqToIso hb) ∧
      ∀ T (x : (TauCeti.Stack.twoFiberProduct f f).obj T),
        (ρ.app T).toFunctor.map x.iso.hom ≫ cellAt c.hom T x.snd =
        cellAt c.hom T x.fst ≫ (q.app T).toFunctor.map (cellAt (eqToIso ha).hom T x) ≫
        ((k.app T).toFunctor.obj x).iso.hom ≫
        (q.app T).toFunctor.map (cellAt (eqToIso hb).inv T x) := by
  have unique {A B : SchPseudofunctor.{0}} {a b : A ⟶ B} (h : a = b) (u : a ≅ b)
      (hu : ∀ T x, ∃ e, cellAt u.hom T x = eqToHom e) : u = eqToIso h := by
    subst b
    apply Iso.ext
    ext T x
    obtain ⟨e, he⟩ := hu T x
    exact he
  have component {A B : SchPseudofunctor.{0}} {a b : A ⟶ B} (h : a = b) T x :
      cellAt (eqToIso h).hom T x = eqToHom (congrArg (fun g => (g.app T).toFunctor.obj x) h) := by
    subst b
    rfl
  intro k
  obtain ⟨ea, eb, ca, cb, ia, ib⟩ := kernelPairProjectionCartesian f q π ρ c hc
  have ha : TauCeti.Stack.twoFiberProduct.fst f f ≫ π = k ≫ TauCeti.Stack.twoFiberProduct.fst q q := by
    unfold k
    rw [twoFiberProductCubeMap_def, lift_fst_eq]
  have hb : TauCeti.Stack.twoFiberProduct.snd f f ≫ π = k ≫ TauCeti.Stack.twoFiberProduct.snd q q := by
    unfold k
    rw [twoFiberProductCubeMap_def, lift_snd_eq]
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · exact (unique ha ea ia) ▸ ca
  · exact (unique hb eb ib) ▸ cb
  intro T x
  have aux (y : CategoricalPullback (q.app T).toFunctor (q.app T).toFunctor)
      (hy : y = ⟨(π.app T).toFunctor.obj x.fst, (π.app T).toFunctor.obj x.snd,
          (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.symm T)).app x.fst ≪≫
            (ρ.app T).toFunctor.mapIso x.iso ≪≫
            ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.symm T)).app x.snd).symm⟩)
      (h : (π.app T).toFunctor.obj x.fst = y.fst)
      (h' : y.snd = (π.app T).toFunctor.obj x.snd) :
      (ρ.app T).toFunctor.map x.iso.hom ≫ cellAt c.hom T x.snd =
        cellAt c.hom T x.fst ≫ (q.app T).toFunctor.map (eqToHom h) ≫ y.iso.hom ≫
          (q.app T).toFunctor.map (eqToHom h') := by
    subst y
    change _ = cellAt c.hom T x.fst ≫ (q.app T).toFunctor.map (𝟙 _) ≫
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.symm T)).hom.app x.fst ≫
        (ρ.app T).toFunctor.map x.iso.hom ≫
        (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp c.symm T)).inv.app x.snd) ≫
      (q.app T).toFunctor.map (𝟙 _)
    have h3 : cellAt c.hom T x.fst ≫ cellAt c.inv T x.fst = 𝟙 _ :=
      congrArg (fun m => (m.as.app T).toNatTrans.app x.fst) c.hom_inv_id
    simp only [Cat.Hom.toNatIso_hom, Cat.Hom.toNatIso_inv, Pseudofunctor.StrongTrans.isoApp_hom,
      Pseudofunctor.StrongTrans.isoApp_inv, Iso.symm_hom, Iso.symm_inv]
    erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
      Category.comp_id, ← Category.assoc, h3, Category.id_comp]
  have h1 := component ha T x
  have h2 := component hb.symm T x
  erw [h1, h2]
  exact aux ((k.app T).toFunctor.obj x)
    (twoFiberProductCubeMap_obj q q f f π π ρ c.symm c.symm T x)
    (congrArg (fun g => (g.app T).toFunctor.obj x) ha)
    (congrArg (fun g => (g.app T).toFunctor.obj x) hb.symm)

end HodgeAtoms.Stack
