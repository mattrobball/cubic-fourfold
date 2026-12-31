module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.local_saturated_predicates
public import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.object_property_saturated_image.api
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.ObjectProperty.CompleteLattice

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry

namespace HodgeAtoms.SmoothArtin

universe u v' u' w

/-- An object lies étale-locally in the union of saturated images precisely when it
admits an étale scheme cover on whose members it lies in one of those images. -/
theorem localClosure_saturatedImages_iff {I : Type w}
    {F : LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    {G : I → LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{v', u'}}
    (f : ∀ i, (G i).StrongTrans F) {T : Scheme.{u}} (x : F.obj ⟨op T⟩) :
    (localClosure Scheme.etaleTopology
      (⟨fun S ↦ ⨆ i, (Stack.saturatedImage (f i)).prop S⟩ : F.ObjectProperty)).prop
        ⟨op T⟩ x ↔
      ∃ R : Scheme.Cover.{u, u} Scheme.etalePrecoverage T, ∀ a : R.I₀,
        ∃ i, (Stack.saturatedImage (f i)).prop ⟨op (R.X a)⟩
          ((F.map (R.f a).op.toLoc).toFunctor.obj x) := by
  constructor
  · rintro ⟨S, hS, hx⟩
    obtain ⟨R, hR⟩ := (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mp hS
    exact ⟨R, fun a ↦ (ObjectProperty.prop_iSup_iff _ _).mp
      (hx (R.f a) (hR _ _ (Presieve.ofArrows.mk a)))⟩
  · rintro ⟨R, hx⟩
    let P := Presieve.ofArrows R.X R.f
    refine ⟨Sieve.generate P, (Scheme.mem_grothendieckTopology_iff (P := @Etale)).mpr
      ⟨R, Sieve.le_generate P⟩, ?_⟩
    rintro T' _ ⟨_, g, _, ⟨a⟩, rfl⟩
    obtain ⟨i, hi⟩ := hx a
    rw [Stack.saturatedImage_prop] at hi
    obtain ⟨y, ⟨e⟩⟩ := hi
    apply (ObjectProperty.prop_iSup_iff _ _).mpr
    refine ⟨i, ?_⟩
    rw [Stack.saturatedImage_prop]
    exact ⟨_, ⟨(Cat.Hom.toNatIso ((f i).naturality g.op.toLoc)).app y ≪≫
      (F.map g.op.toLoc).toFunctor.mapIso e ≪≫
      ((Cat.Hom.toNatIso (F.mapComp (R.f a).op.toLoc g.op.toLoc)).app x).symm⟩⟩

end HodgeAtoms.SmoothArtin
