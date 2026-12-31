module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.stack_contraction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.geometry_witness.cone_slice_casts

public noncomputable section

open CategoryTheory Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Recover the uncast component isomorphisms, including their naturality, from the
comparison on the chosen slice cone. -/
theorem forgettingSliceConeComponents
    {S : Scheme.{0}}
    (A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (l : U ⟶ A.comp (M.comp catULift.{1}))
    (r : U ⟶ (A.comp M).comp catULift.{1})
    (K : r ≫ eqToHom (pseudofunctor_comp_assoc A M catULift.{1}) ≅ l) :
    ∃ e : ∀ a, r.app a ≅ l.app a,
      ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
        U.map f ◁ (e b).hom ≫ (l.naturality f).hom =
          (r.naturality f).hom ≫ (e a).hom ▷ ((A.comp M).comp catULift.{1}).map f := by
  let h := pseudofunctor_comp_assoc A M catULift.{1}
  let r' := cast (congrArg (fun X => U ⟶ X) h) r
  have ha (a) : r.app a = r'.app a := eq_of_heq (heq_app_cast h r a)
  obtain ⟨c⟩ := cast_strongTrans_iso_eqToHom h r
  let d : r' ≅ l := c ≪≫ K
  refine ⟨fun a => eqToIso (ha a) ≪≫ Pseudofunctor.StrongTrans.isoApp d a, ?_⟩
  have transport {X Y Z W : Cat.{1, 1}} (u : X ⟶ Y) (v : Z ⟶ W)
      {a a₁ a₂ : X ⟶ Z} {b b₁ b₂ : Y ⟶ W}
      (ea : a₂ ≅ a) (eb : b₂ ≅ b) (pa : a₁ = a₂) (pb : b₁ = b₂)
      (s : u ≫ b ≅ a ≫ v) (t : u ≫ b₁ ≅ a₁ ≫ v) (t' : u ≫ b₂ ≅ a₂ ≫ v)
      (ht : HEq t' t) (hs : u ◁ eb.hom ≫ s.hom = t'.hom ≫ ea.hom ▷ v) :
      u ◁ (eqToIso pb ≪≫ eb).hom ≫ s.hom =
        t.hom ≫ (eqToIso pa ≪≫ ea).hom ▷ v := by
    subst a₂ b₂
    cases eq_of_heq ht
    simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.id_comp] using hs
  intro a b f
  refine transport (U.map f) (((A.comp M).comp catULift.{1}).map f)
    _ _ (ha a) (ha b) (l.naturality f) (r.naturality f) (r'.naturality f)
    (cast_strongTrans_naturality_heq h r f) ?_
  rw [Pseudofunctor.StrongTrans.isoApp_hom, Pseudofunctor.StrongTrans.isoApp_hom]
  exact d.hom.as.naturality f

end HodgeAtoms.Stack
