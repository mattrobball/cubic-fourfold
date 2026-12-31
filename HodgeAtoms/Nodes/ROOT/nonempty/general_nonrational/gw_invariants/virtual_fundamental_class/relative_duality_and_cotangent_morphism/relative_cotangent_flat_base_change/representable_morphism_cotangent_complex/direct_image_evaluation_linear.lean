module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_inverse_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

set_option backward.isDefEq.respectTransparency false in
open MonoidalCategory CartesianMonoidalCategory Limits in
/-- Evaluation at a generalized point preserves addition and transports
scalars along the ring homomorphism at that point, for sections of a
module direct image. -/
@[blueprint "evaluate_direct_image_section_linear"]
theorem evaluateDirectImageSection_linear
    {C₁ C'₁ : Type w} [SmallCategory C₁] [SmallCategory C'₁]
    {J₁ : GrothendieckTopology C₁} {J'₁ : GrothendieckTopology C'₁}
    {B : Sheaf J₁ CommRingCat.{w}} {Bm : Sheaf J'₁ CommRingCat.{w}}
    (π : RingedToposMorphism B Bm) (Mmod : SheafOfModules.{w} (ringCatSheaf Bm))
    {V : C₁} {U : C'₁}
    (pt : (π.geometric.L.obj ((presheafToSheaf J₁ (Type w)).obj (yoneda.obj V))).obj.obj (op U)) :
    let T := (moduleDirectImage π).obj Mmod
    let ev : T.val.obj (op V) → Mmod.val.obj (op U) :=
      fun x => evaluateDirectImageSection
        (F := ((SheafOfModules.toSheaf (ringCatSheaf Bm) ⋙
          sheafCompose J'₁ (forget AddCommGrpCat.{w})).obj Mmod)) π.geometric pt x
    (∀ x y, ev (x + y) = ev x + ev y) ∧
    ∀ (b : (ringCatSheaf B).obj.obj (op V)) x, ev (b • x) =
      (show (ringCatSheaf Bm).obj.obj (op U) from
        cotangentPulledBackRingSections π.geometric π.structureMap pt b) • ev x := by
  intro T ev
  let f := π.geometric
  let : @BraidedCategory (Sheaf J₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : @BraidedCategory (Sheaf J'₁ (Type w)) _
      CartesianMonoidalCategory.toSemiCartesianMonoidalCategory.toMonoidalCategory :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : PreservesLimitsOfSize.{0, 0} f.R := f.adj.rightAdjoint_preservesLimits
  let : PreservesFiniteProducts f.R := inferInstance
  let : f.R.Braided := Functor.Braided.ofChosenFiniteProducts f.R
  let X := (SheafOfModules.toSheaf (ringCatSheaf Bm) ⋙ sheafCompose J'₁ (forget AddCommGrpCat.{w})).obj Mmod
  let A := (sheafCompose J'₁ (forget CommRingCat.{w})).obj Bm
  have binary (Y : Sheaf J'₁ (Type w)) (m : Y ⊗ X ⟶ X)
      (a : (f.R.obj Y).obj.obj (op V)) (x : (f.R.obj X).obj.obj (op V)) :
      evaluateDirectImageSection (F := X) f pt
          ((Functor.LaxMonoidal.μ f.R Y X ≫ f.R.map m).hom.app (op V) (a, x)) =
        m.hom.app (op U) (evaluateDirectImageSection (F := Y) f pt a,
          evaluateDirectImageSection (F := X) f pt x) := by
    let z := (Functor.LaxMonoidal.μ f.R Y X).hom.app (op V) (a, x)
    have h₁ : (f.R.map (fst Y X)).hom.app (op V) z = a :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj X ⟶ f.R.obj Y => l.hom.app (op V) (a, x))
        (Functor.Monoidal.μ_fst f.R Y X)
    have h₂ : (f.R.map (snd Y X)).hom.app (op V) z = x :=
      congrArg (fun l : f.R.obj Y ⊗ f.R.obj X ⟶ f.R.obj X => l.hom.app (op V) (a, x))
        (Functor.Monoidal.μ_snd f.R Y X)
    refine (evaluateDirectImageSection_map f m pt z).trans ?_
    apply congrArg (fun t => m.hom.app (op U) t)
    apply Prod.ext
    · exact (evaluateDirectImageSection_map f (fst Y X) pt z).symm.trans
        (congrArg (evaluateDirectImageSection (F := Y) f pt) h₁)
    · exact (evaluateDirectImageSection_map f (snd Y X) pt z).symm.trans
        (congrArg (evaluateDirectImageSection (F := X) f pt) h₂)
  constructor
  · intro x y
    refine (congrArg ev (moduleDirectImage_add_app π Mmod (op V) inferInstance x y)).trans ?_
    exact (binary X (moduleSheafAdditiveObject Bm Mmod).toAddMonObj.add x y).trans
      (moduleSheafAdditiveObject_add_hom_app_pair Bm Mmod (op U) _ _)
  · intro b x
    let t := (RingedToposMorphism.ringedInverseDirectAdjunction f).homEquiv B Bm π.structureMap
    let a : (ringCatSheaf ((ringedDirectImage f).obj Bm)).obj.obj (op V) := t.hom.app (op V) b
    refine (congrArg ev (moduleDirectImage_smul_app π Mmod (op V) b x)).trans ?_
    refine (congrArg ev (moduleDirectImageOverDirectImageRing_smul_app π Mmod (op V) a x)).trans ?_
    refine (binary A (moduleSheafScalarAction Bm Mmod) a x).trans ?_
    have hb : evaluateDirectImageSection (F := A) f pt a =
        cotangentPulledBackRingSections f π.structureMap pt b :=
      evaluateDirectImageSection_ring f π.structureMap pt b
    rw [hb]
    exact moduleSheafScalarAction_hom_app_pair Bm Mmod (op U) _ _

end HodgeAtoms.Stack
