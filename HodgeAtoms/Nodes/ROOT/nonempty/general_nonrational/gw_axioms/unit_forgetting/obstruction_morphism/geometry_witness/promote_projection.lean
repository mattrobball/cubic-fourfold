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
theorem promote_concrete
    {S : Scheme.{0}}
    (A : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ LocallyDiscrete Scheme.{0}ᵒᵖ)
    {U : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{1, 1}}
    {M : LocallyDiscrete Scheme.{0}ᵒᵖ ⥤ᵖ Cat.{0, 1}}
    (l : U ⟶ A.comp (M.comp catULift.{1}))
    (r : U ⟶ (A.comp M).comp catULift.{1})
    (e : ∀ a, l.app a ≅ r.app a)
    (hn : ∀ {a b : LocallyDiscrete (Over S)ᵒᵖ} (f : a ⟶ b),
      U.map f ◁ (e b).hom ≫ (r.naturality f).hom =
        (l.naturality f).hom ≫ (e a).hom ▷ ((A.comp M).comp catULift.{1}).map f) :
    Nonempty (l ≅ r ≫ eqToHom (pseudofunctor_comp_assoc A M catULift.{1})) := by
  let h := pseudofunctor_comp_assoc A M catULift.{1}
  let r' := cast (congrArg (fun X => U ⟶ X) h) r
  have ha (a) : r.app a = r'.app a := eq_of_heq (heq_app_cast h r a)
  have transport {X Y Z W : Cat.{1, 1}} (u : X ⟶ Y) (v : Z ⟶ W)
      {a a₁ a₂ : X ⟶ Z} {b b₁ b₂ : Y ⟶ W}
      (ea : a ≅ a₁) (eb : b ≅ b₁) (pa : a₁ = a₂) (pb : b₁ = b₂)
      (s : u ≫ b ≅ a ≫ v) (t : u ≫ b₁ ≅ a₁ ≫ v) (t' : u ≫ b₂ ≅ a₂ ≫ v)
      (ht : HEq t' t) (hs : u ◁ eb.hom ≫ t.hom = s.hom ≫ ea.hom ▷ v) :
      u ◁ (eb ≪≫ eqToIso pb).hom ≫ t'.hom =
        s.hom ≫ (ea ≪≫ eqToIso pa).hom ▷ v := by
    subst a₂ b₂
    cases eq_of_heq ht
    simpa only [Iso.trans_hom, eqToIso_refl, Iso.refl_hom, Category.comp_id] using hs
  obtain ⟨c⟩ := cast_strongTrans_iso_eqToHom h r
  have i : l ≅ r' := by
    refine Pseudofunctor.StrongTrans.isoMk (fun a => e a ≪≫ eqToIso (ha a)) ?_
    intro a b f
    exact transport (U.map f) (((A.comp M).comp catULift.{1}).map f)
      (e a) (e b) (ha a) (ha b) (l.naturality f) (r.naturality f) (r'.naturality f)
      (cast_strongTrans_naturality_heq h r f) (hn f)
  exact ⟨i ≪≫ c⟩

end HodgeAtoms.Stack
