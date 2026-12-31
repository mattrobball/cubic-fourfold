module
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_representation.unique
public import Mathlib.RingTheory.IsTensorProduct
public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- The actual restriction on sections, with scalars expressed in the
coordinate rings of both tests, realizes base change. -/
theorem bigJFixed_carrier_baseChange {X : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule X)
    {R A : CommRingCat.{u}} (f : R ⟶ A)
    (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
    (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩)
    (t : (⟨Spec A, x⟩ : X.toSchPseudofunctor.CoGrothendieck) ⟶ ⟨Spec R, y⟩)
    (ht : t.base = Spec.map f) :
    let sections {B : CommRingCat.{u}} (z : X.toSchPseudofunctor.obj ⟨op (Spec B)⟩) :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).obj
        (L.carrier.val.obj (op ⟨Spec B, z⟩))
    letI : Algebra R A := f.hom.toAlgebra
    letI : Module R (sections x) := Module.compHom (sections x) f.hom
    letI : IsScalarTower R A (sections x) := IsScalarTower.of_compHom _ _ _
    ∃ p : sections y →ₗ[R] sections x, IsBaseChange A p ∧
      ∀ s : sections y, p s = L.carrier.val.map t.op s := by
  intro sections
  let : Algebra R A := f.hom.toAlgebra
  let : Module R (sections x) := Module.compHom (sections x) f.hom
  let : IsScalarTower R A (sections x) := IsScalarTower.of_compHom _ _ _

  let p : sections y →ₗ[R] sections x :=
    { toFun := fun s => L.carrier.val.map t.op s
      map_add' := fun a b => map_add (L.carrier.val.map t.op).hom a b
      map_smul' := fun r s => by
        refine ((L.carrier.val.map t.op).hom.map_smul ( (Scheme.ΓSpecIso R).inv r) s).trans ?_
        have he : Scheme.Γ.map t.base.op ≫ (Scheme.ΓSpecIso A).hom = (Scheme.ΓSpecIso R).hom ≫ f := by
          rw [ht]
          exact Scheme.ΓSpecIso_naturality f
        have e : (Scheme.ΓSpecIso R).inv ≫ Scheme.Γ.map t.base.op = f ≫ (Scheme.ΓSpecIso A).inv := by
          apply (cancel_mono (Scheme.ΓSpecIso A).hom).mp
          rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, he,
            Iso.inv_hom_id_assoc]
        let v : L.carrier.val.obj (op ⟨Spec A,x⟩) := L.carrier.val.map t.op s
        exact congrArg (fun m : R ⟶ Γ(Spec A, ⊤) => m.hom r • v) e }
  refine ⟨p, IsBaseChange.iff_lift_unique.mpr ?_, fun _ => rfl⟩
  intro Q _ _ _ _ g
  let : AddCommGroup Q := Module.addCommMonoidToAddCommGroup A
  let P := ModuleCat.of A Q
  let b : sections y ⟶ (ModuleCat.restrictScalars f.hom).obj P :=
    ModuleCat.ofHom (X := sections y) (Y := (ModuleCat.restrictScalars f.hom).obj P)
      { toFun := g
        map_add' := g.map_add
        map_smul' := fun r s => (g.map_smul r s).trans (algebraMap_smul A r (g s)).symm }
  obtain ⟨c,hc,hu⟩ := markedLift_carrier_extend L f x y t ht P b
  refine ⟨c.hom, LinearMap.ext hc, ?_⟩
  intro d hd
  exact congrArg (fun m : sections x ⟶ P => m.hom)
    (hu (ModuleCat.ofHom (X := sections x) (Y := P) d) (fun s => LinearMap.congr_fun hd s))
end HodgeAtoms.Stack
