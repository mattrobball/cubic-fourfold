module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.scheme_universe_lift
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_comm_ring_sheaf
public import StacksFrontier.CategoryTheory.Sites.Modules.UniverseLiftSheaf
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.comm_ring_universe_lift
import Mathlib.Topology.Sheaves.Stalks
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import TauCeti.Algebra.Category.Ring.ULift
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableEquivalence
import TauCeti.Geometry.RingedSpace.LocallyRingedSpace.ULift
import Oka.Geometry.RingedSpace.OpenImmersion
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.Topology.Category.TopCat.EpiMono
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentSiteEquivalenceOfUniv
import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentRestrictScalars
import StacksFrontier.AlgebraicGeometry.Duality.KoszulRegularNormalExteriorPushforward
public import StacksFrontier.AlgebraicGeometry.Topologies.QuasicoherentOnSiteOfPresentation
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteEquivalenceTransport
import StacksFrontier.AlgebraicGeometry.Stacks.RestrictionToAlgebraicSpaceTensor
import StacksFrontier.AlgebraicGeometry.Modules.PullbackAnyUniverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.zariski_lifted_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.smul_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.zariski_lifted_module_direct_image_ring_map_app
import StacksFrontier.AlgebraicGeometry.SchemeModuleGlue.Chart
import StacksFrontier.AlgebraicGeometry.Spaces.RepresentedEpsilonKernelInjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_comparison_obj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.api
public import StacksFrontier.Topology.Sheaves.Functors.Module.RingedSpace

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.SchemeEtaleZariski

universe u

attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

private lemma schemeULift_opens_eq {X S : Scheme.{u}} (f : X ⟶ S)
    (U₀ : (schemeULift S).Opens) :
      (schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj U₀) =
      ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙ Opens.map f.base ⋙
        (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj U₀) := by
    apply ULift.down_injective (α := X.Opens)
    show ULift.down ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj U₀)) =
      ULift.down (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj U₀))
    apply Opens.ext
    ext x
    show x ∈ ULift.down '' ((locallyRingedSpaceULiftMapBase f.toLRSHom) ⁻¹' U₀.carrier) ↔
      x ∈ f.base ⁻¹' (ULift.down '' U₀.carrier)
    constructor
    · rintro ⟨y, hyU, rfl⟩
      exact ⟨ULift.map f.base y, hyU, rfl⟩
    · intro hx
      obtain ⟨z, hzU, hz⟩ := hx
      refine ⟨ULift.up x, ?_, rfl⟩
      show ULift.map f.base (ULift.up x) ∈ U₀.carrier
      rw [show ULift.map f.base (ULift.up.{u + 1} x) = ULift.up.{u + 1} (f.base x) from rfl, ← hz,
        ULift.up_down]
      exact hzU


private lemma schemeULift_ring_eq {X S : Scheme.{u}} (f : X ⟶ S) (U₀ : (schemeULift S).Opens)
    (r : ↥((schemeULift S).ringCatSheaf.obj.obj (Opposite.op U₀))) :
      ((TauCeti.SheafOfModules.ringCatSheaf
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map
        (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U₀)))).hom
        ((schemeULiftRingTransport X).iso
          (Opposite.op ((Opens.map (schemeULiftMap f).base).obj U₀))
          ((Stacks.RingedSpaceModuleAdjunction.structureSheafHom
            (schemeULiftMap f).toLRSHom.toShHom).hom.app (Opposite.op U₀) r)) =
      (RingCat.Hom.hom
        (((sheafCompose
            ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse.inducedTopology
              (Opens.grothendieckTopology S)) (forget₂ CommRingCat RingCat.{u + 1})).map
          ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).homEquiv
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)).hom.app
          (Opposite.op ((schemeOpensEquiv S).functor.obj U₀)))
        ((schemeULiftRingTransport S).iso (Opposite.op U₀) r)) := by
  have hdownW : ∀ U₀ : (schemeULift S).Opens,
      AsSmall.down.obj ((schemeOpensEquiv S).functor.obj U₀) =
        (uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀ := fun U₀ => rfl
  have hcastmap : ∀ {A B : X.Opens} (h : A = B)
      (s : ↥(X.sheaf.obj.obj (Opposite.op A))),
      (X.sheaf.obj.map (eqToHom (congrArg Opposite.op h))).hom s =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) h) s := by
    intro A B h s
    subst h
    simp
  have hcastdown : ∀ {A B : X.Opens} (h : A = B)
      (s : ULift.{u + 1} ↥(X.sheaf.obj.obj (Opposite.op A))),
      (cast (congrArg (fun V => ULift.{u + 1} ↥(X.sheaf.obj.obj (Opposite.op V))) h) s).down =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) h) s.down := by
    intro A B h s
    subst h
    rfl
  have hcastcast : ∀ {A B C : X.Opens} (h₁ : A = B) (h₂ : B = C)
      (s : ↥(X.sheaf.obj.obj (Opposite.op A))),
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) (h₁.trans h₂)) s =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) h₂)
        (cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) h₁) s) := by
    intro A B C h₁ h₂ s
    subst h₁
    subst h₂
    rfl
  have hringcast : ∀ {A B : AsSmall.{u + 1} X.Opens} (h : A = B)
      (s : ↥((TauCeti.SheafOfModules.ringCatSheaf
        (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj (Opposite.op A))),
      ((TauCeti.SheafOfModules.ringCatSheaf
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map
        (eqToHom (congrArg Opposite.op h))).hom s =
      cast (congrArg (fun V => ULift.{u + 1}
        ↥(X.sheaf.obj.obj (Opposite.op (AsSmall.down.obj V)))) h) s := by
    intro A B h s
    subst h
    simp <;> rfl
  have hcastdown' : ∀ {A B : AsSmall.{u + 1} X.Opens} (h : A = B)
      (s : ULift.{u + 1} ↥(X.sheaf.obj.obj (Opposite.op (AsSmall.down.obj A)))),
      (cast (congrArg (fun V => ULift.{u + 1}
          ↥(X.sheaf.obj.obj (Opposite.op (AsSmall.down.obj V)))) h) s).down =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V)))
        (congrArg ULift.down h)) s.down := by
    intro A B h s
    subst h
    rfl
  have hTiso : ∀ (U : (schemeULift S).Opens)
      (r : ↥((schemeULift S).ringCatSheaf.obj.obj (Opposite.op U))),
      ((schemeULiftRingTransport X).iso
        (Opposite.op ((Opens.map (schemeULiftMap f).base).obj U))
        ((Stacks.RingedSpaceModuleAdjunction.structureSheafHom
          (schemeULiftMap f).toLRSHom.toShHom).hom.app (Opposite.op U) r)).down =
      (X.toLocallyRingedSpace.presheaf.map
        ((locallyRingedSpaceULiftMapOpensIso f.toLRSHom).hom.app (Opposite.op U))).hom
        (f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U))
          r.down) := fun U r => rfl
  apply ULift.down_injective (α := ↥(X.sheaf.obj.obj (Opposite.op
    (AsSmall.down.obj (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
      Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
      ((schemeOpensEquiv S).functor.obj U₀))))))
  have e1 :
      (((TauCeti.SheafOfModules.ringCatSheaf
          (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.map
        (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f U₀)))).hom
        ((schemeULiftRingTransport X).iso
          (Opposite.op ((Opens.map (schemeULiftMap f).base).obj U₀))
          ((Stacks.RingedSpaceModuleAdjunction.structureSheafHom
            (schemeULiftMap f).toLRSHom.toShHom).hom.app (Opposite.op U₀) r))).down =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V)))
          (congrArg ULift.down (schemeULift_opens_eq f U₀)))
        ((X.toLocallyRingedSpace.presheaf.map
          ((locallyRingedSpaceULiftMapOpensIso f.toLRSHom).hom.app
            (Opposite.op U₀))).hom
          (f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀))
            r.down)) := by
    refine (congrArg ULift.down (hringcast (schemeULift_opens_eq f U₀) _)).trans ?_
    refine (hcastdown' (schemeULift_opens_eq f U₀) _).trans ?_
    rw [hTiso U₀ r]
  have e2 :
      (X.toLocallyRingedSpace.presheaf.map
          ((locallyRingedSpaceULiftMapOpensIso f.toLRSHom).hom.app
            (Opposite.op U₀))).hom
          (f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀))
            r.down) =
      cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V)))
          (congrArg ULift.down (schemeULift_opens_eq f U₀)).symm)
        ((f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀))).hom
          r.down) := by
    have hmap : ∀ {A B : X.Opens} (h : A = B)
        (s : ↥(X.sheaf.obj.obj (Opposite.op A))),
        (X.toLocallyRingedSpace.presheaf.map (eqToHom (congrArg Opposite.op h))).hom s =
        cast (congrArg (fun V => ↥(X.sheaf.obj.obj (Opposite.op V))) h) s := hcastmap
    have hhom : (locallyRingedSpaceULiftMapOpensIso f.toLRSHom).hom.app
          (Opposite.op U₀) =
        eqToHom (congrArg Opposite.op
          (congrArg ULift.down (schemeULift_opens_eq f U₀)).symm) := by
      exact Subsingleton.elim _ _
    rw [hhom]
    exact hmap (congrArg ULift.down (schemeULift_opens_eq f U₀)).symm _
  have e3 :
      (RingCat.Hom.hom
        (((sheafCompose
            ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse.inducedTopology
              (Opens.grothendieckTopology S)) (forget₂ CommRingCat RingCat.{u + 1})).map
          ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).homEquiv
            (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
            (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)).hom.app
          (Opposite.op ((schemeOpensEquiv S).functor.obj U₀)))
        ((schemeULiftRingTransport S).iso (Opposite.op U₀) r)).down =
      ((f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀))).hom
        r.down) := by
    rw [zariskiLiftedModuleDirectImageRingMap_app]
    simp only [Opposite.unop_op]
    congr 1
    all_goals (first | exact hopens U₀ | exact congrArg ULift.down (schemeULift_opens_eq f U₀) |
      exact congrArg ULift.down (schemeULift_opens_eq f U₀).symm | exact hdownW U₀ | rfl)
  rw [e1, e2, e3]
  have hcc := hcastcast (congrArg ULift.down (schemeULift_opens_eq f U₀)).symm
    (congrArg ULift.down (schemeULift_opens_eq f U₀))
    (((f.toLRSHom.c.app (Opposite.op ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀))).hom
      r.down) : ↥(X.sheaf.obj.obj (Opposite.op
        ((Opens.map f.base).obj ((uliftOpensFunctor ↥S.toLocallyRingedSpace).obj U₀)))))
  rw [← hcc]
  rw [show ((congrArg ULift.down (schemeULift_opens_eq f U₀)).symm.trans
      (congrArg ULift.down (schemeULift_opens_eq f U₀))) = rfl from Subsingleton.elim _ _]
  all_goals (first | exact congrArg ULift.down (schemeULift_opens_eq f U₀) |
    exact congrArg ULift.down (schemeULift_opens_eq f U₀).symm |
    exact schemeULift_opens_eq f U₀ | rfl)

private noncomputable def schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Y : (Opens ↥(schemeULift S))ᵒᵖ) :
    (((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M).val.obj Y ≅
      (((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M).val.obj Y := by
  have hopens := schemeULift_opens_eq f
  have hring := schemeULift_ring_eq f
  let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
  let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
  let JS := Opens.grothendieckTopology S
  let JX := Opens.grothendieckTopology X
  let J := eS.inverse.inducedTopology JS
  let K := eX.inverse.inducedTopology JX
  let : Limits.PreservesLimitsOfSize.{0, 0}
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R :=
    (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.adj.rightAdjoint_preservesLimits
  let : Limits.PreservesFiniteProducts
      (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R := inferInstance
  let : BraidedCategory (Sheaf J (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : BraidedCategory (Sheaf K (Type (u + 1))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R.Braided :=
    Functor.Braided.ofChosenFiniteProducts _
  have hpair : ∀ (A B : CategoryTheory.Sheaf
        ((AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).inverse.inducedTopology
          (Opens.grothendieckTopology X)) (Type (u + 1)))
      (W : (AsSmall.{u + 1} S.Opens)ᵒᵖ)
      (x : A.obj.obj (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj W))
      (y : B.obj.obj (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.obj W)),
      (CategoryTheory.Functor.LaxMonoidal.μ
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R A B).hom.app W (x, y) =
        (x, y)  := by
    intro A B W x y
    let eS : S.Opens ≌ AsSmall.{u + 1} S.Opens := AsSmall.equiv
    let eX : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let JS := Opens.grothendieckTopology S
    let JX := Opens.grothendieckTopology X
    let J := eS.inverse.inducedTopology JS
    let K := eX.inverse.inducedTopology JX
    let G := Opens.map f.base ⋙ eX.functor
    have : G.IsContinuous JS K := Functor.isContinuous_comp _ _ JS JX K
    let F := eS.inverse ⋙ G
    have : F.IsContinuous J K := Functor.isContinuous_comp _ _ J JS K
    let R := F.sheafPushforwardContinuous (Type (u + 1)) J K
    let : BraidedCategory (Sheaf J (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : BraidedCategory (Sheaf K (Type (u + 1))) :=
      BraidedCategory.ofCartesianMonoidalCategory
    let : R.Braided := Functor.Braided.ofChosenFiniteProducts R
    have h1 : CategoryTheory.Functor.LaxMonoidal.μ R A B ≫
        R.map (CartesianMonoidalCategory.fst A B) =
        CartesianMonoidalCategory.fst (R.obj A) (R.obj B) := by simp
    have h2 : CategoryTheory.Functor.LaxMonoidal.μ R A B ≫
        R.map (CartesianMonoidalCategory.snd A B) =
        CartesianMonoidalCategory.snd (R.obj A) (R.obj B) := by simp
    have hfst := ConcreteCategory.congr_hom (CC := fun A => A)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h1) W) (x, y)
    have hsnd := ConcreteCategory.congr_hom (CC := fun A => A)
      (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h2) W) (x, y)
    exact Prod.ext hfst hsnd



  exact LinearEquiv.toModuleIso
      (R := ((schemeULift S).ringCatSheaf.obj.obj Y))
      (X₁ := (((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M).val.obj Y)
      (X₂ := (((CategoryTheory.Sheaf.moduleDirectImage
        (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M).val.obj Y)
      (m₁ := ModuleCat.isModule _) (m₂ := ModuleCat.isModule _)
      { toFun := fun m => (M.val.map
          (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m
        map_add' := by
          intro m₁ m₂
          let m₁' : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj
              ((Opens.map (schemeULiftMap f).base).obj Y.unop)))) := m₁
          let m₂' : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj
              ((Opens.map (schemeULiftMap f).base).obj Y.unop)))) := m₂
          have step1 : (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom
                (m₁' + m₂') =
              (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₁' +
                (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₂' :=
            LinearMap.map_add _ _ _
          let z₁ : ↥((((CategoryTheory.Sheaf.moduleDirectImage
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
              (schemeULiftModuleEquiv S).functor).obj M).val.obj Y) :=
            (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₁
          let z₂ : ↥((((CategoryTheory.Sheaf.moduleDirectImage
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
              (schemeULiftModuleEquiv S).functor).obj M).val.obj Y) :=
            (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₂
          have step2 : (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₁' +
                (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m₂' =
              z₁ + z₂ := by
            symm
            let XM := (SheafOfModules.toSheaf _ ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M
            let w₁ : ↥(((CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj
                (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop))) := z₁
            let w₂ : ↥(((CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj
                (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop))) := z₂
            show w₁ + w₂ = _
            change (CategoryTheory.Sheaf.moduleSheafAdditiveObject
                (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 M).add.hom.app _
                ((CategoryTheory.Functor.LaxMonoidal.μ
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R XM XM).hom.app _
                  (w₁, w₂)) = _
            let w₁' : ↥(M.val.obj (Opposite.op
                (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
                  Opens.map f.base ⋙
                  (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
                  ((schemeOpensEquiv S).functor.obj Y.unop)))) := w₁
            let w₂' : ↥(M.val.obj (Opposite.op
                (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
                  Opens.map f.base ⋙
                  (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
                  ((schemeOpensEquiv S).functor.obj Y.unop)))) := w₂
            refine (congrArg _ (hpair XM XM _ w₁ w₂)).trans ?_
            exact CategoryTheory.Sheaf.moduleSheafAdditiveObject_add_hom_app_pair _ M _ w₁' w₂'
          exact step1.trans step2
        map_smul' := fun r m => by
          let m' : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj
              ((Opens.map (schemeULiftMap f).base).obj Y.unop)))) := m
          let eL : ↥((TauCeti.SheafOfModules.ringCatSheaf
              (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
              (Opposite.op ((schemeOpensEquiv X).functor.obj
                ((Opens.map (schemeULiftMap f).base).obj Y.unop)))) :=
            (schemeULiftRingTransport X).iso
              (Opposite.op ((Opens.map (schemeULiftMap f).base).obj Y.unop))
              ((Stacks.RingedSpaceModuleAdjunction.structureSheafHom
                (schemeULiftMap f).toLRSHom.toShHom).hom.app Y r)
          let eR : ↥((TauCeti.SheafOfModules.ringCatSheaf
              (zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
              (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
                Opens.map f.base ⋙
                (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
                ((schemeOpensEquiv S).functor.obj Y.unop)))) :=
            RingCat.Hom.hom
              (((sheafCompose
                  ((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse.inducedTopology
                    (Opens.grothendieckTopology S)) (forget₂ CommRingCat RingCat.{u + 1})).map
                ((CategoryTheory.Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
                    (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric).homEquiv
                  (zariskiLiftedCommRingSheaf.{u, u + 1} S).1
                  (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
                  (zariskiLiftedRingedToposMorphism.{u, u + 1} f).structureMap)).hom.app
                (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop)))
              ((schemeULiftRingTransport S).iso Y r)
          let m'' : ↥(M.val.obj (Opposite.op
              (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
                Opens.map f.base ⋙
                (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
                ((schemeOpensEquiv S).functor.obj Y.unop)))) :=
            (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m'
          have key : (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom
                (eL • m') = eR • m'' := by
            rw [M.val.map_smul]
            congr 1
            exact hring Y.unop r
          simp only [RingHom.id_apply]
          have e1 : r • m = eL • m' := rfl
          rw [e1]
          let z : ↥((((CategoryTheory.Sheaf.moduleDirectImage
              (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
              (schemeULiftModuleEquiv S).functor).obj M).val.obj Y) :=
            (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m
          have e2 : r • z = eR • m'' := by
            let XM := (SheafOfModules.toSheaf _ ⋙
              sheafCompose _ (forget AddCommGrpCat.{u + 1})).obj M
            let SR := (sheafCompose _
              (forget CommRingCat.{u + 1})).obj (zariskiLiftedCommRingSheaf.{u, u + 1} X).1
            let w : ↥(((CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f)).obj M).val.obj
                (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop))) :=
              (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))).hom m
            show ((schemeULiftRingTransport S).iso Y r) • w = eR • m''
            rw [CategoryTheory.Sheaf.moduleDirectImage_smul_app]
            change ((zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R.map
                    (CategoryTheory.Sheaf.moduleSheafScalarAction
                      (zariskiLiftedCommRingSheaf.{u, u + 1} X).1 M)).hom.app
                  (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop))
                  ((CategoryTheory.Functor.LaxMonoidal.μ
                    (zariskiLiftedRingedToposMorphism.{u, u + 1} f).geometric.R SR XM).hom.app
                    (Opposite.op ((schemeOpensEquiv S).functor.obj Y.unop)) _) = _
            refine (congrArg _ (hpair SR XM _ _ w)).trans ?_
            rfl
          exact key.trans e2.symm
        invFun := fun m => (M.val.map
          (eqToHom (congrArg Opposite.op (hopens Y.unop).symm))).hom m
        left_inv := fun m => by
          let m' : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj
              ((Opens.map (schemeULiftMap f).base).obj Y.unop)))) := m
          show M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop).symm))
              (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop))) m') = m'
          have hcomp : eqToHom (congrArg Opposite.op (hopens Y.unop)) ≫
              eqToHom (congrArg Opposite.op (hopens Y.unop).symm) = 𝟙 _ := by
            rw [eqToHom_trans,
              show (congrArg Opposite.op (hopens Y.unop)).trans
                (congrArg Opposite.op (hopens Y.unop).symm) = rfl from
                Subsingleton.elim _ _, eqToHom_refl]
          rw [Stacks.PresheafOfModules.map_map_of_comp_eq M.val _ _ _ hcomp]
          exact ConcreteCategory.congr_hom (M.val.map_id _) m'
        right_inv := fun m => by
          let m' : ↥(M.val.obj (Opposite.op
              (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
                Opens.map f.base ⋙
                (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
                ((schemeOpensEquiv S).functor.obj Y.unop)))) := m
          show M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop)))
              (M.val.map (eqToHom (congrArg Opposite.op (hopens Y.unop).symm)) m') = m'
          have hcomp : eqToHom (congrArg Opposite.op (hopens Y.unop).symm) ≫
              eqToHom (congrArg Opposite.op (hopens Y.unop)) = 𝟙 _ := by
            rw [eqToHom_trans,
              show (congrArg Opposite.op (hopens Y.unop).symm).trans
                (congrArg Opposite.op (hopens Y.unop)) = rfl from
                Subsingleton.elim _ _, eqToHom_refl]
          rw [Stacks.PresheafOfModules.map_map_of_comp_eq M.val _ _ _ hcomp]
          exact ConcreteCategory.congr_hom (M.val.map_id _) m' }

private lemma asSmallOpens_op_hom_eq {X : Scheme.{u}} {A B : (AsSmall.{u + 1} X.Opens)ᵒᵖ}
    (a b : A ⟶ B) : a = b := by
  apply Quiver.Hom.unop_inj
  first
  | exact Subsingleton.elim _ _
  | exact ULift.ext _ _ (Subsingleton.elim _ _)
  | exact ULift.down_injective (Subsingleton.elim _ _)

private lemma component_app_apply
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    (Y : (Opens ↥(schemeULift S))ᵒᵖ)
    (m : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y.unop))))) :
    ((schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M Y).hom.hom m :
      ↥(M.val.obj (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y.unop))))) =
      M.val.map (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f Y.unop))) m := rfl

private lemma source_map_apply
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    {Y Y' : (Opens ↥(schemeULift S))ᵒᵖ} (g : Y ⟶ Y') :
    ∃ b : (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y.unop))) ⟶
        (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y'.unop))),
      ∀ m : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y.unop)))),
        (((((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M).val.map g).hom m :
          ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y'.unop))))) = M.val.map b m :=
  ⟨(schemeOpensEquiv X).functor.op.map ((Opens.map (schemeULiftMap f).base).op.map g), fun _ => rfl⟩

private lemma target_map_apply
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    {Y Y' : (Opens ↥(schemeULift S))ᵒᵖ} (g : Y ⟶ Y') :
    ∃ a : (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y.unop))) ⟶
        (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y'.unop))),
      ∀ m : ↥(M.val.obj (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y.unop)))),
        (((((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M).val.map g).hom m :
          ↥(M.val.obj (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y'.unop))))) = M.val.map a m :=
  ⟨((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).op.map
      ((schemeOpensEquiv S).functor.op.map g), fun _ => rfl⟩

private lemma component_natural_apply
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    {Y Y' : (Opens ↥(schemeULift S))ᵒᵖ} (g : Y ⟶ Y')
    (m : ↥(M.val.obj (Opposite.op ((schemeOpensEquiv X).functor.obj ((Opens.map (schemeULiftMap f).base).obj Y.unop))))) :
    ((schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M Y').hom.hom
        (((((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M).val.map g).hom m) :
      ↥(M.val.obj (Opposite.op (((AsSmall.equiv : S.Opens ≌ AsSmall.{u + 1} S.Opens).inverse ⋙
        Opens.map f.base ⋙ (AsSmall.equiv : X.Opens ≌ AsSmall.{u + 1} X.Opens).functor).obj
        ((schemeOpensEquiv S).functor.obj Y'.unop))))) =
    ((((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M).val.map g).hom
      ((schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M Y).hom.hom m) := by
  obtain ⟨b, hb⟩ := source_map_apply f M g
  obtain ⟨a, ha⟩ := target_map_apply f M g
  refine (component_app_apply f M Y' _).trans ?_
  refine Eq.trans ?_ (ha _).symm
  refine (congrArg (fun t => M.val.map _ t) (hb m)).trans ?_
  refine Eq.trans ?_ (congrArg (fun t => M.val.map a t) (component_app_apply f M Y m)).symm
  have h₁ := Stacks.PresheafOfModules.map_map_of_comp_eq M.val b
    (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f Y'.unop)))
    (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f Y.unop)) ≫ a)
    (asSmallOpens_op_hom_eq _ _) m
  have h₂ := Stacks.PresheafOfModules.map_map_of_comp_eq M.val
    (eqToHom (congrArg Opposite.op (schemeULift_opens_eq f Y.unop))) a _ rfl m
  exact h₁.trans h₂.symm

private lemma schemeULiftModuleEquiv_comp_modulePushforward_iso_component_natural
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1))
    {Y Y' : (Opens ↥(schemeULift S))ᵒᵖ} (g : Y ⟶ Y') :
    (((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M).val.map g ≫
      (ModuleCat.restrictScalars (((schemeULift S).ringCatSheaf.obj.map g).hom)).map
        (schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M Y').hom =
    (schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M Y).hom ≫
      (((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M).val.map g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  exact component_natural_apply f M g m

private noncomputable def schemeULiftModuleEquiv_comp_modulePushforward_iso_component
    {X S : Scheme.{u}} (f : X ⟶ S)
    (M : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (zariskiLiftedCommRingSheaf.{u, u + 1} X).1)) :
    ((schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom).obj M ≅
      ((CategoryTheory.Sheaf.moduleDirectImage
          (zariskiLiftedRingedToposMorphism.{u, u + 1} f)) ⋙
        (schemeULiftModuleEquiv S).functor).obj M :=
  by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk
      (schemeULiftModuleEquiv_comp_modulePushforward_iso_component_app f M) ?_)
  intro Y Y' g
  exact schemeULiftModuleEquiv_comp_modulePushforward_iso_component_natural f M g

set_option backward.isDefEq.respectTransparency false in
/-- Direct image along the lifted scheme morphism corresponds, under the module
equivalences to lifted schemes, to direct image along the lifted Zariski morphism:
transporting a module on the lifted Zariski site of the source to the lifted scheme
and pushing forward along the lifted morphism is pushing forward along the lifted
Zariski morphism and then transporting to the lifted scheme. -/
noncomputable def schemeULiftModuleEquiv_comp_modulePushforward_iso {X S : Scheme.{u}} (f : X ⟶ S) :
    (schemeULiftModuleEquiv X).functor ⋙
        Stacks.RingedSpaceModuleAdjunction.modulePushforward
          (schemeULiftMap f).toLRSHom.toShHom ≅
      CategoryTheory.Sheaf.moduleDirectImage (zariskiLiftedRingedToposMorphism.{u, u + 1} f) ⋙
        (schemeULiftModuleEquiv S).functor := by
  have hopens := schemeULift_opens_eq f
  refine NatIso.ofComponents
    (fun M => schemeULiftModuleEquiv_comp_modulePushforward_iso_component f M)
    (fun {M N} ψ => ?_)
  ext U₀ m
  simp only [schemeULiftModuleEquiv_comp_modulePushforward_iso_component,
    CategoryTheory.NatIso.ofComponents_hom_app,
    CategoryTheory.Functor.FullyFaithful.preimageIso_hom,
    PresheafOfModules.isoMk_hom_app, LinearEquiv.toModuleIso_hom, ModuleCat.ofHom_apply,
    Stacks.UniverseLift.RingTransport.sheafFunctor_map_val,
    PresheafOfModules.pushforward_map_app_apply,
    CategoryTheory.Sheaf.moduleDirectImage_map_app,
    CategoryTheory.Functor.sheafPushforwardContinuous_map_hom_app,
    Stacks.UniverseLift.RingTransport.functor_map_app_apply]
  try dsimp only
  convert (PresheafOfModules.naturality_apply ψ.val
    (eqToHom (congrArg Opposite.op (hopens U₀.unop))) m).symm using 2 <;>
    (first | rfl | exact Subsingleton.elim _ _)

end HodgeAtoms.SchemeEtaleZariski
