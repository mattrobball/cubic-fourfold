module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_universal

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

/-- Restriction of big-site sections over an affine arrow is semilinear
over the given ring homomorphism. -/
theorem bigJFixed_line_map {X : StackInGroupoids.{0}} (L : StackFiniteLocallyFreeModule X)
    {R A : CommRingCat.{0}} (f : R ⟶ A)
    (x : X.toSchPseudofunctor.obj ⟨op (Spec A)⟩)
    (y : X.toSchPseudofunctor.obj ⟨op (Spec R)⟩) :
    let obj {B : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec B)⟩) :
        X.toSchPseudofunctor.CoGrothendieck := ⟨Spec B, x⟩
    let sections {B : CommRingCat.{0}} (x : X.toSchPseudofunctor.obj ⟨op (Spec B)⟩) : ModuleCat.{0} B :=
      (ModuleCat.restrictScalars (Scheme.ΓSpecIso B).inv.hom).obj (L.carrier.val.obj (op (obj x)))
    ∀ (t : obj x ⟶ obj y), t.base = Spec.map f →
      let G : sections y → sections x := fun z => L.carrier.val.map t.op z
      (∀ z w, G (z+w) = G z + G w) ∧ ∀ r z, G (r • z) = f r • G z := by
  intro obj sections t ht G
  refine ⟨fun z w => (L.carrier.val.map t.op).hom.map_add z w, ?_⟩
  intro r z
  have he : (Scheme.ΓSpecIso R).inv ≫ Scheme.Γ.map t.base.op = f ≫ (Scheme.ΓSpecIso A).inv := by
    rw [ht]
    apply (cancel_mono (Scheme.ΓSpecIso A).hom).mp
    erw [Category.assoc, Scheme.ΓSpecIso_naturality f, Iso.inv_hom_id_assoc,
      Category.assoc,Iso.inv_hom_id,Category.comp_id]
  refine ((L.carrier.val.map t.op).hom.map_smul ((Scheme.ΓSpecIso R).inv.hom r) z).trans ?_
  let v : L.carrier.val.obj (op (obj x)) := L.carrier.val.map t.op z
  have hh := congrArg (fun a => a.hom r • v) he
  exact hh
end HodgeAtoms.Stack
