module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_point_etale_fiber
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.chart_descent.etale_surjective_geom_point_lift
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The functor of lifts of a geometric point (from the spectrum of an algebraically closed
field) of a Deligne-Mumford stack is the fiber functor of a point of its small étale site. -/
@[blueprint "geometric_point_etale_point_exists"]
theorem exists_point_geometricPointEtaleFiber {X : StackInGroupoids.{u}} {K : Type u}
    [Field K] [IsAlgClosed K]
    (hX : IsDeligneMumford X)
    (x : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X) :
    ∃ p : GrothendieckTopology.Point.{u + 1} (etaleTopology X.toSchPseudofunctor),
      Nonempty (p.fiber ≅ geometricPointEtaleFiber x) := by
  obtain ⟨U, a, haEt, haSurj⟩ := hX.exists_etale_atlas
  obtain ⟨y, ⟨e⟩⟩ := etaleSurjective_geomPointLift a haEt haSurj K x
  let PtsX := StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) X
  let instPtsX : Category PtsX := Pseudofunctor.StrongTrans.homCategory
  let idT : (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor.obj
        ⟨op (Spec (CommRingCat.of K))⟩ :=
    ULift.up (Discrete.mk (𝟙 (Spec (CommRingCat.of K))))
  let s : Spec (CommRingCat.of K) ⟶ U :=
    pt (yoneda.obj U) ((y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT)
  obtain ⟨p, ⟨ep⟩⟩ := sieveCriterion_pointsPart_point_exists_ofChart a haEt s
  -- The value at the identity of the chart composite is isomorphic to that of `x`.
  have ev : (((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a).app
        ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT ≅
      ((x.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT) := by
    have e_val : ((a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj
          ((y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT)) ≅
        ((x.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT) :=
      (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e
        ⟨op (Spec (CommRingCat.of K))⟩)).app idT
    have hobj1 : (y.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT =
        ULift.up (Discrete.mk s) := pt_injective rfl
    have hobj2 : ((CategoryTheory.Pseudofunctor.ofPresheafMap
          (yoneda.map s)).app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj idT =
        ULift.up (Discrete.mk s) := by
      apply pt_injective
      simp only [pt]
      erw [Pseudofunctor.ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj]
    exact (eqToIso (congrArg
        (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj hobj2)) ≪≫
      (eqToIso (congrArg
        (a.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.obj hobj1.symm)) ≪≫ e_val
  -- Transport the fiber-functor isomorphism along `ev` (the proof that the geometric-point
  -- étale fiber functor depends up to isomorphism only on the value at the identity).
  have ef : Nonempty (geometricPointEtaleFiber
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) ≅
        geometricPointEtaleFiber x) := by
    classical
    have hval_ext : ∀ {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
        {z₁ z₂ : geometricPointEtaleFiberValue x V} (hsnd : z₁.snd = z₂.snd),
        z₁.iso.hom ≫ (V.v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map
          (eqToHom hsnd) = z₂.iso.hom →
        z₁ = z₂ := by
      intro V z₁ z₂ hsnd hiso
      cases z₁ with | mk a₁ b₁ e₁ =>
      cases z₂ with | mk a₂ b₂ e₂ =>
      dsimp at hsnd hiso
      cases a₁ with | mk u₁ =>
      cases a₂ with | mk u₂ =>
      cases u₁; cases u₂
      subst hsnd
      rw [eqToHom_refl, CategoryTheory.Functor.map_id, Category.comp_id] at hiso
      congr 1
      exact Iso.ext hiso
    refine ⟨?_⟩
    rw [geometricPointEtaleFiber_eq_functor
      ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a),
      geometricPointEtaleFiber_eq_functor x]
    have hleft : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (w : geometricPointEtaleFiberValue x V),
        (⟨w.fst, w.snd, ev.symm ≪≫ (ev ≪≫ w.iso)⟩ :
          geometricPointEtaleFiberValue x V) = w := by
      intro V w
      cases w with | mk aa bb ee =>
      cases aa
      dsimp [geometricPointEtaleFiberValue] at ee ⊢
      congr 1
      apply Iso.ext
      simp
    have hright : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
        (w : geometricPointEtaleFiberValue
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) V),
        (⟨w.fst, w.snd, ev ≪≫ (ev.symm ≪≫ w.iso)⟩ :
          geometricPointEtaleFiberValue
            ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) V) = w := by
      intro V w
      cases w with | mk aa bb ee =>
      cases aa
      dsimp [geometricPointEtaleFiberValue] at ee ⊢
      congr 1
      apply Iso.ext
      simp
    have hnat : ∀ {V W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor} (f : V ⟶ W)
        (w : geometricPointEtaleFiberValue
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) V),
        (⟨(geometricPointEtaleFiberMap
            ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) f w).fst,
            (geometricPointEtaleFiberMap
              ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) f w).snd,
            ev.symm ≪≫ (geometricPointEtaleFiberMap
              ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) f w).iso⟩ :
            geometricPointEtaleFiberValue x W) =
          geometricPointEtaleFiberMap x f
            (⟨w.fst, w.snd, ev.symm ≪≫ w.iso⟩ : geometricPointEtaleFiberValue x V) := by
      intro V W f w
      refine hval_ext ?_ ?_
      · exact (geometricPointEtaleFiberMap_snd _ f w).trans
          (geometricPointEtaleFiberMap_snd x f
            (⟨w.fst, w.snd, ev.symm ≪≫ w.iso⟩ :
              geometricPointEtaleFiberValue x V)).symm
      · simp only [Iso.trans_hom, Iso.symm_hom]
        rw [geometricPointEtaleFiberMap_iso_hom
          ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) f w,
          geometricPointEtaleFiberMap_iso_hom x f
            (⟨w.fst, w.snd, ev.symm ≪≫ w.iso⟩ : geometricPointEtaleFiberValue x V)]
        simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
        simp
        show ((EtaleSiteHom.α f (op (Spec (CommRingCat.of K))) w.snd.down.as).hom ≫
            ((W.v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map (eqToHom _))) ≫
          ((W.v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map (eqToHom _)) =
          (EtaleSiteHom.α f (op (Spec (CommRingCat.of K))) w.snd.down.as).hom ≫
            ((W.v.app ⟨op (Spec (CommRingCat.of K))⟩).toFunctor.map (eqToHom _))
        rw [Category.assoc]
        erw [← CategoryTheory.Functor.map_comp, eqToHom_trans]
    refine NatIso.ofComponents (fun V => ?_) (fun {V W} f => ?_)
    · exact
        { hom := ↾fun (z : geometricPointEtaleFiberValue
              ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) V) =>
            (⟨z.fst, z.snd, ev.symm ≪≫ z.iso⟩ :
              geometricPointEtaleFiberValue x V)
          inv := ↾fun (z : geometricPointEtaleFiberValue x V) =>
            (⟨z.fst, z.snd, ev ≪≫ z.iso⟩ :
              geometricPointEtaleFiberValue
                ((CategoryTheory.Pseudofunctor.ofPresheafMap (yoneda.map s)).vcomp a) V)
          hom_inv_id := by
            apply ConcreteCategory.hom_ext
            intro z
            exact hright V z
          inv_hom_id := by
            apply ConcreteCategory.hom_ext
            intro z
            exact hleft V z }
    · apply ConcreteCategory.hom_ext
      intro z
      exact hnat f z
  obtain ⟨ef⟩ := ef
  exact ⟨p, ⟨ep ≪≫ ef⟩⟩

end HodgeAtoms.Stack
