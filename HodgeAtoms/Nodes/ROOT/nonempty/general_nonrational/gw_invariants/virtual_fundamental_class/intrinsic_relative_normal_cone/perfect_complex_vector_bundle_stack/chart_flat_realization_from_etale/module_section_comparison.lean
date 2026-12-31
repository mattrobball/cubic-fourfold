module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory CartesianMonoidalCategory
open Functor.LaxMonoidal Functor.Monoidal
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- A natural comparison of sections of direct images with sections carries the direct image of an
operation in two variables to the operation. -/
theorem sectionIso_pair (F : Sheaf K (Type w) ⥤ Sheaf J (Type w)) [F.Monoidal] {X : C} {Y : D}
    (σ : F ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y))
    {G H Z : Sheaf K (Type w)} (a : G ⊗ H ⟶ Z) (x : (F.obj G).obj.obj (op X))
    (y : (F.obj H).obj.obj (op X)) :
    σ.hom.app Z ((μ F G H ≫ F.map a).hom.app (op X) (x, y)) =
      a.hom.app (op Y) (σ.hom.app G x, σ.hom.app H y) := by
  let z : (F.obj (G ⊗ H)).obj.obj (op X) := (μ F G H).hom.app (op X) (x, y)
  have h0 : σ.hom.app Z ((F.map a).hom.app (op X) z) = a.hom.app (op Y) (σ.hom.app (G ⊗ H) z) :=
    congrArg (fun k => k z) (σ.hom.naturality a)
  have h1 : σ.hom.app G ((F.map (fst G H)).hom.app (op X) z) =
      (fst G H).hom.app (op Y) (σ.hom.app (G ⊗ H) z) :=
    congrArg (fun k => k z) (σ.hom.naturality (fst G H))
  have h2 : σ.hom.app H ((F.map (snd G H)).hom.app (op X) z) =
      (snd G H).hom.app (op Y) (σ.hom.app (G ⊗ H) z) :=
    congrArg (fun k => k z) (σ.hom.naturality (snd G H))
  have e1 : (F.map (fst G H)).hom.app (op X) z = x :=
    congrArg (fun k => k.hom.app (op X) (x, y)) (Functor.Monoidal.μ_fst F G H)
  have e2 : (F.map (snd G H)).hom.app (op X) z = y :=
    congrArg (fun k => k.hom.app (op X) (x, y)) (Functor.Monoidal.μ_snd F G H)
  rw [e1] at h1
  rw [e2] at h2
  refine h0.trans (congrArg (a.hom.app (op Y)) ?_)
  exact Prod.ext h1.symm h2.symm

variable {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

/-- **Sections of the direct image of a module.** A natural comparison of sections of direct images
of sheaves of sets with sections is additive on sheaves of modules. -/
theorem moduleDirectImage_sectionIso_add (φ : RingedToposMorphism R S) {X : C} {Y : D}
    (σ : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf S))
    (e : ((moduleDirectImage φ).obj M).val.obj (op X) → M.val.obj (op Y))
    (he : ∀ x, e x = σ.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) x)
    (x y : ((moduleDirectImage φ).obj M).val.obj (op X)) : e (x + y) = e x + e y := by
  haveI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  haveI hP : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  rw [he, he, he]
  refine (congrArg (σ.hom.app _) (moduleDirectImage_add_app φ M (op X) hP x y)).trans ?_
  refine (sectionIso_pair φ.geometric.R σ
    (moduleSheafAdditiveObject S M).toAddMonObj.add x y).trans ?_
  exact moduleSheafAdditiveObject_add_hom_app_pair S M (op Y) _ _

/-- **Scalars on sections of the direct image of a module.** A natural comparison of sections of
direct images of sheaves of sets with sections turns the action of a scalar on the direct image
into the action of its image under the structure map and the comparison. -/
theorem moduleDirectImage_sectionIso_smul (φ : RingedToposMorphism R S) {X : C} {Y : D}
    (σ : φ.geometric.R ⋙ sheafToPresheaf J (Type w) ⋙ (evaluation _ _).obj (op X) ≅
      sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op Y))
    (M : SheafOfModules.{w} (ringCatSheaf S)) (r : (ringCatSheaf R).obj.obj (op X))
    (s : (ringCatSheaf S).obj.obj (op Y))
    (hs : σ.hom.app ((sheafCompose K (forget CommRingCat.{w})).obj S)
      ((((RingedToposMorphism.ringedInverseDirectAdjunction φ.geometric).homEquiv R S
        φ.structureMap).hom.app (op X)).hom r) = s)
    (e : ((moduleDirectImage φ).obj M).val.obj (op X) → M.val.obj (op Y))
    (he : ∀ x, e x = σ.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
      sheafCompose K (forget AddCommGrpCat.{w})).obj M) x)
    (x : ((moduleDirectImage φ).obj M).val.obj (op X)) : e (r • x) = s • e x := by
  haveI : PreservesLimitsOfSize.{0, 0} φ.geometric.R := φ.geometric.adj.rightAdjoint_preservesLimits
  haveI hP : PreservesFiniteProducts φ.geometric.R := inferInstance
  letI : φ.geometric.R.Monoidal := Functor.Monoidal.ofChosenFiniteProducts φ.geometric.R
  have h1 := (moduleDirectImage_smul_app φ M (op X) r x).trans
    (moduleDirectImageOverDirectImageRing_smul_app φ M (op X) _ x)
  rw [he, he]
  refine (congrArg (σ.hom.app _) h1).trans ?_
  refine (sectionIso_pair φ.geometric.R σ (moduleSheafScalarAction S M) _ x).trans ?_
  subst hs
  rfl

end HodgeAtoms.Stack
