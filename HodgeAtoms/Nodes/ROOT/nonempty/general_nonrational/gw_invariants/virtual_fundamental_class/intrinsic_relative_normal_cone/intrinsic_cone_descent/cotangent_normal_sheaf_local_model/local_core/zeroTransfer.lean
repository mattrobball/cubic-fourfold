module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.scalarExtensionData
public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open CategoryTheory.Pseudofunctor.CoGrothendieck
open HodgeAtoms.Cones
open scoped Pseudofunctor.StrongTrans Bicategory
namespace HodgeAtoms.Stack.CotangentLocal

set_option backward.isDefEq.respectTransparency false in
theorem scalarExtensionUnitsZero {S B : Scheme.{0}} {Z : StackInGroupoids.{0}}
    {πZ : StackInGroupoids.Hom Z (schemeStack B)}
    {D : Type*} [Category* D] {P : Z.toSchPseudofunctor.CoGrothendieck ⥤ D}
    (E : ScalarExtensionData Z πZ P) (h : B ⟶ S)
    (A : PointedContractingA1Action (schemeStack B) Z πZ (schemeStackMap h))
    (z : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (hz : A.zeroSection = z)
    (o : ∀ x : Z.toSchPseudofunctor.CoGrothendieck, (⟨x.base, E.m x 0⟩ : Z.toSchPseudofunctor.CoGrothendieck) ⟶
      (Pseudofunctor.CoGrothendieck.map (πZ ≫ z)).obj x)
    (θ : ∀ (T : Scheme.{0}) (s : Γ(T, ⊤)) (w : Z.toSchPseudofunctor.obj ⟨op T⟩),
          (A.action.app ⟨op T⟩).toFunctor.obj
            ((scalarSectionOnTest πZ (schemeStackMap h) T s).obj w) ≅ E.m ⟨T, w⟩ s)
    (h0 : ∀ T w (e), (ι Z.toSchPseudofunctor T).map ((A.zeroIso T).hom.app w ≫ eqToHom e) =
          (ι Z.toSchPseudofunctor T).map (θ T 0 w).hom ≫ o ⟨T, w⟩)
    (v : ∀ (x : Z.toSchPseudofunctor.CoGrothendieck) (s : Γ(x.base, ⊤)),
      P.obj x ⟶ P.obj ⟨x.base, (A.m x.base s).obj x.fiber⟩)
    (hv : ∀ x s, v x s = E.unit x s ≫ P.map ((ι Z.toSchPseudofunctor x.base).map
        (θ x.base s x.fiber).inv)) :
    ∀ L : ∀ z : (schemeStack B).toSchPseudofunctor ⟶ Z.toSchPseudofunctor,
        (∀ x, P.obj x ⟶ P.obj ((Pseudofunctor.CoGrothendieck.map (πZ ≫ z)).obj x)) → Prop,
      L z (fun x => E.unit x 0 ≫ P.map (o x)) →
      L A.zeroSection (fun x => v x 0 ≫ P.map ((ι Z.toSchPseudofunctor x.base).map
        ((A.zeroIso x.base).hom.app x.fiber))) := by
  subst z
  intro L hL
  suffices (fun x => v x 0 ≫ P.map ((ι Z.toSchPseudofunctor x.base).map
        ((A.zeroIso x.base).hom.app x.fiber))) = (fun x => E.unit x 0 ≫ P.map (o x)) by
    rwa [this]
  funext x
  have hh := h0 x.base x.fiber rfl
  rw [eqToHom_refl, Category.comp_id] at hh
  rw [hv, Category.assoc, hh, ← P.map_comp, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact congrArg (fun j => E.unit x 0 ≫ P.map j) (Category.id_comp (o x))

end HodgeAtoms.Stack.CotangentLocal
