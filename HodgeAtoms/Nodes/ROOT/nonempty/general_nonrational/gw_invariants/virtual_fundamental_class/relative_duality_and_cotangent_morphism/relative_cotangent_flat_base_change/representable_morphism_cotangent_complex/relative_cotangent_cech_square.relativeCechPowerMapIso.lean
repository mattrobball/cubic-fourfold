module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.relative_cech_level
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w z i

/-- Applying the I-indexed power to an invertible modification gives an
invertible modification between the induced transformations, for any base
category `C` and any index type `I`. -/
@[blueprint "HodgeAtoms.Stack.relativeCechPowerMapIso"]
def relativeCechPowerMapIso {C : Type u} [Category.{v} C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {g k : P ⟶ Q} (I : Type i) (δ : g ≅ k) :
    relativeCechPowerHom I g ≅ relativeCechPowerHom I k :=
  Pseudofunctor.StrongTrans.isoMk
    (fun W => Cat.Hom.isoMk (NatIso.pi
      (fun _ : I => Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp δ W))))
    (by
      intro W V r
      ext x
      funext i
      have hc := δ.hom.as.naturality r
      simp only [Cat.Hom.isoMk_hom, NatIso.pi_hom, Cat.Hom.toNatIso_hom,
        Pseudofunctor.StrongTrans.isoApp_hom]
      exact congrArg (fun m => m.toNatTrans.app (x i)) hc)

/-- The component at an index of the hom of `relativeCechPowerMapIso` is the
component of the original cell at the corresponding component object. -/
theorem relativeCechPowerMapIso_hom_app {C : Type u} [Category.{v} C]
    {P Q : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w, z}}
    {g k : P ⟶ Q} (I : Type i) (δ : g ≅ k) (W : LocallyDiscrete Cᵒᵖ)
    (x : ((P.comp (catPower I)).obj W)) (i : I) :
    (((relativeCechPowerMapIso I δ).hom.as.app W).toNatTrans.app x) i =
      (δ.hom.as.app W).toNatTrans.app (x i) := by
  change (NatTrans.pi (fun _ : I => (Cat.Hom.toNatIso
      (Pseudofunctor.StrongTrans.isoApp δ W)).hom)).app x i = _
  exact (NatTrans.pi_app _ _ _).trans (by
    rw [Cat.Hom.toNatIso_hom, Pseudofunctor.StrongTrans.isoApp_hom])

end HodgeAtoms.Stack
end
