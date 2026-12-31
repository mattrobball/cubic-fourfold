module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalDifferential
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmBaseDifferentials
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import StacksFrontier.Cotangent.SheavesOfRings.FundamentalTriangle
public import StacksFrontier.Cotangent.SheavesOfRings.CotangentComplex
public import StacksFrontier.CategoryTheory.Sites.Modules.ConormalSequence.Sheaf
import StacksFrontier.CategoryTheory.Sites.Modules.ConormalIdealRestriction
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExtendScalarsRestrictTensor
import StacksFrontier.Cotangent.SheavesOfRings.NaiveComparisonArrow
import StacksFrontier.CategoryTheory.Sites.Modules.FreeAlgebraConormalDescent
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_module.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.is_dm_conormal_differential.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.charts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.chart_conormal_degree_one.presentation_descent
import HodgeAtoms.Nodes.Concepts.fixed_component_obstruction_cohomology.derivation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.affine_obstruction_realization.detection.dm_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_flat_total_base_change.alg_space_cotangent_base_change_model_bridge.cotangent_transfer_complex_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_base_change.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_differential_nat_on_classes

public section

open CategoryTheory CategoryTheory.Sheaf Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open Stacks.CategoryTheory.Sheaf Stacks.Sites.Conormal
open PresheafOfModulesOfCommRing
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
universe w

attribute [local instance] smallEtaleHasDerivedCategory

set_option backward.isDefEq.respectTransparency false in
/-- The conormal module of a closed immersion is the conormal sheaf of its
etale structure map, by the identity on conormal classes. -/
theorem dmConormalModule_iso_conormalSheaf {S : Scheme.{u}} (X F : StackOver S)
    (hX : IsDeligneMumford X.X) (hF : IsDeligneMumford F.X)
    (i : StackInGroupoids.Hom F.X X.X) (hi : Stack.IsClosedImmersion i)
    [Presheaf.IsLocallySurjective (etaleTopology F.X.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom] :
    ∃ e : dmConormalModule i hX hF ≅
      Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0}
        (etaleTopology F.X.toSchPseudofunctor)
        ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
          (structureSheafCommRing X.X.toSchPseudofunctor))
        (structureSheafCommRing F.X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism i hX hF).structureMap,
      (∀ (V : AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)
        (y : (cotangentKernelInSourceRing.{u + 1}
          (inducedEtaleRingedToposMorphism i hX hF).structureMap).val.obj (op V)),
        e.hom.val.app (op V) (dmConormalClass i hX hF V y) =
          Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0}
            (etaleTopology F.X.toSchPseudofunctor)
            ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
              (structureSheafCommRing X.X.toSchPseudofunctor))
            ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
              (structureSheafCommRing X.X.toSchPseudofunctor))
            (structureSheafCommRing F.X.toSchPseudofunctor)
            (𝟙 ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
              (structureSheafCommRing X.X.toSchPseudofunctor)))
            (inducedEtaleRingedToposMorphism i hX hF).structureMap (op V)
            ⟨dmConormalKernelInclusion i hX hF V y,
              by
              rw [← (dmConormalKernelInclusion_spec i hX hF).choose_spec.1 V y]
              exact RingHom.mem_ker.mpr
                ((dmConormalKernelInclusion_spec i hX hF).choose_spec.2 (op V) |>.2.1 y)⟩) ∧
      (∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ)
        (g : kernelIdeal (inducedEtaleRingedToposMorphism i hX hF).structureMap.hom U),
        ∃ y, dmConormalKernelInclusion i hX hF U.unop y = g.val ∧
          e.inv.val.app U
            (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0}
              (etaleTopology F.X.toSchPseudofunctor)
              ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
                (structureSheafCommRing X.X.toSchPseudofunctor))
              ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
                (structureSheafCommRing X.X.toSchPseudofunctor))
              (structureSheafCommRing F.X.toSchPseudofunctor)
              (𝟙 ((ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
                (structureSheafCommRing X.X.toSchPseudofunctor)))
              (inducedEtaleRingedToposMorphism i hX hF).structureMap U g) =
            dmConormalClass i hX hF U.unop y) := by
  let φ := (inducedEtaleRingedToposMorphism i hX hF).structureMap
  let J := etaleTopology F.X.toSchPseudofunctor
  let R := (ringedInverseImage (inducedEtaleRingedToposMorphism i hX hF).geometric).obj
    (structureSheafCommRing X.X.toSchPseudofunctor)
  letI : Presheaf.IsLocallySurjective J φ.hom :=
    isLocallySurjective_structureMap_of_isClosedImmersion hX hF hi
  obtain ⟨jmap, hjmap, hjspec⟩ := dmConormalKernelInclusion_spec i hX hF
  let toKer : ∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ),
      (kernelIdeal φ.hom U) → (cotangentKernelInSourceRing.{u + 1} φ).val.obj U :=
    fun U g => Classical.choose ((hjspec U).2.2 g.val (RingHom.mem_ker.mp g.property))
  have toKer_spec : ∀ U g, jmap.val.app U (toKer U g) = g.val :=
    fun U g => Classical.choose_spec ((hjspec U).2.2 g.val (RingHom.mem_ker.mp g.property))
  have toKer_inj : ∀ U, Function.Injective (toKer U) := by
    intro U a b hab
    apply Subtype.ext
    exact (toKer_spec U a).symm.trans ((congrArg (jmap.val.app U) hab).trans (toKer_spec U b))
  have hE_inj : ∀ (V : AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor),
      Function.Injective ((eqToHom (dmConormalModule_def i hX hF)).val.app (op V)) := by
    intro V a b hab
    have h2 : ∀ x, (eqToIso (dmConormalModule_def i hX hF)).inv.val.app (op V)
        ((eqToHom (dmConormalModule_def i hX hF)).val.app (op V) x) = x := by
      intro x
      exact ConcreteCategory.congr_hom
        (congrArg (fun f => f.val.app (op V)) (eqToIso (dmConormalModule_def i hX hF)).hom_inv_id) x
    have h := congrArg (fun y => (eqToIso (dmConormalModule_def i hX hF)).inv.val.app (op V) y) hab
    rw [h2, h2] at h
    exact h
  have hclass_add : ∀ (V : AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor) x y,
      dmConormalClass i hX hF V (x + y) =
        dmConormalClass i hX hF V x + dmConormalClass i hX hF V y := by
    intro V x y
    apply hE_inj V
    simp only [dmConormalClass_def, map_add]
  have hclass_smul : ∀ (V : AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)
      (r : (dmConormalAmbientRing i hX hF).obj.obj (op V)) x,
      dmConormalClass i hX hF V (r • x) =
        (φ.hom.app (op V)).hom r • dmConormalClass i hX hF V x := by
    intro V r x
    apply hE_inj V
    simp only [dmConormalClass_def, map_smul]
    rfl
  have hclass_nat : ∀ {V₁ V₂ : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ}
      (f : V₁ ⟶ V₂) (x : (cotangentKernelInSourceRing.{u + 1} φ).val.obj V₁),
      dmConormalClass i hX hF V₂.unop ((cotangentKernelInSourceRing.{u + 1} φ).val.map f x) =
        (dmConormalModule i hX hF).val.map f (dmConormalClass i hX hF V₁.unop x) := by
    intro V₁ V₂ f x
    exact (dmConormalClass_restrict hF hX i f.unop x).symm
  let ρapp : ∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ),
      (kernelIdeal φ.hom U) →+ (dmConormalModule i hX hF).val.obj U :=
    fun U => AddMonoidHom.mk' (fun g => dmConormalClass i hX hF U.unop (toKer U g)) (by
      intro g₁ g₂
      have hto : toKer U (g₁ + g₂) = toKer U g₁ + toKer U g₂ := by
        apply (hjspec U).1
        rw [toKer_spec, map_add, toKer_spec, toKer_spec]
        rfl
      rw [hto, hclass_add])
  have ρsmul : ∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ)
      (r : R.obj.obj U) (g : (kernelIdeal φ.hom U)),
      ρapp U (r • g) = presentationScalar φ U r • ρapp U g := by
    intro U r g
    have hto : toKer U (r • g) = r • toKer U g := by
      apply (hjspec U).1
      rw [toKer_spec, map_smul, toKer_spec]
      rfl
    show dmConormalClass i hX hF U.unop (toKer U (r • g)) =
      (φ.hom.app U).hom r • dmConormalClass i hX hF U.unop (toKer U g)
    rw [hto, hclass_smul]
  have ρmap : ∀ {U V : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ}
      (f : U ⟶ V) (g : (kernelIdeal φ.hom U)),
      ρapp V ⟨(R.obj.map f).hom g.val, map_kernel φ.hom f g.property⟩ =
        (dmConormalModule i hX hF).val.map f (ρapp U g) := by
    intro U V f g
    have hto : toKer V ⟨(R.obj.map f).hom g.val, map_kernel φ.hom f g.property⟩ =
        (cotangentKernelInSourceRing.{u + 1} φ).val.map f (toKer U g) := by
      have hnat : jmap.val.app V ((cotangentKernelInSourceRing.{u + 1} φ).val.map f (toKer U g)) =
          (SheafOfModules.unit (ringCatSheaf (dmConormalAmbientRing i hX hF))).val.map f (jmap.val.app U (toKer U g)) :=
        PresheafOfModulesOfCommRing.naturality_apply jmap.val f (toKer U g)
      apply (hjspec V).1
      rw [toKer_spec, hnat, toKer_spec]
      rfl
    show dmConormalClass i hX hF V.unop
          (toKer V ⟨(R.obj.map f).hom g.val, map_kernel φ.hom f g.property⟩) =
        (dmConormalModule i hX hF).val.map f (dmConormalClass i hX hF U.unop (toKer U g))
    rw [hto, hclass_nat]
  let ρinv : IdealRestriction.{u + 1, u + 1, u + 1, u + 1} φ (dmConormalModule i hX hF) :=
    ⟨ρapp, ρsmul, ρmap⟩
  let inv := conormalDesc φ (dmConormalModule i hX hF) ρinv
  have inv_class : ∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ)
      (g : (kernelIdeal φ.hom U)),
      inv.val.app U (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U g) =
        dmConormalClass i hX hF U.unop (toKer U g) :=
    fun U g => conormalDesc_conormalClass (R := R) (a := 𝟙 R) φ (dmConormalModule i hX hF) ρinv U g
  obtain ⟨e, he⟩ := dmConormalClass_homEquiv i hX hF
    (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0} J R
      (structureSheafCommRing F.X.toSchPseudofunctor) φ)
  let ψ := Stacks.SheafOfModules.ExtendScalarsTensor.ringSheafMap φ
  letI : ∀ (U : (AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor)ᵒᵖ),
      Module ((ringCatSheaf R).obj.obj U)
        ((Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0} J R
          (structureSheafCommRing F.X.toSchPseudofunctor) φ).val.obj U) :=
    fun U => Module.compHom ((Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0} J R (structureSheafCommRing F.X.toSchPseudofunctor) φ).val.obj U) (ψ.hom.app U).hom
  let classMap : (cotangentKernelInSourceRing.{u + 1} φ) ⟶
      (SheafOfModules.restrictScalars ψ).obj
        (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0} J R
          (structureSheafCommRing F.X.toSchPseudofunctor) φ) :=
    { val :=
      { app := fun U => ModuleCat.ofHom
          { toFun := fun x => Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R
              (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U
              ⟨jmap.val.app U x, RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩
            map_add' := by
              intro x y
              have h1 : (⟨jmap.val.app U (x + y),
                  RingHom.mem_ker.mpr ((hjspec U).2.1 (x + y))⟩ : (kernelIdeal φ.hom U)) =
                  ⟨jmap.val.app U x, RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩ +
                    ⟨jmap.val.app U y, RingHom.mem_ker.mpr ((hjspec U).2.1 y)⟩ :=
                Subtype.ext (map_add _ _ _)
              rw [h1, conormalClass_add]
            map_smul' := by
              intro r x
              have h1 : (⟨jmap.val.app U (r • x),
                  RingHom.mem_ker.mpr ((hjspec U).2.1 (r • x))⟩ : (kernelIdeal φ.hom U)) =
                  r • ⟨jmap.val.app U x, RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩ :=
                Subtype.ext (by
                  show jmap.val.app U (r • x) = r • jmap.val.app U x
                  simp only [map_smul])
              show conormalClass J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U
                  ⟨jmap.val.app U (r • x), RingHom.mem_ker.mpr ((hjspec U).2.1 (r • x))⟩ =
                (φ.hom.app U).hom r • conormalClass J R R
                  (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U
                  ⟨jmap.val.app U x, RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩
              rw [h1, conormalClass_smul] }
        naturality := by
          intro U V f
          ext x
          show Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ V
              ⟨jmap.val.app V ((cotangentKernelInSourceRing.{u + 1} φ).val.map f x),
                RingHom.mem_ker.mpr ((hjspec V).2.1 _)⟩ =
            (Stacks.Sites.Conormal.conormalSheaf.{u + 1, u + 1, u + 1, 0} J R
              (structureSheafCommRing F.X.toSchPseudofunctor) φ).val.map f
              (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U
                ⟨jmap.val.app U x, RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩)
          have h1 : (⟨jmap.val.app V ((cotangentKernelInSourceRing.{u + 1} φ).val.map f x),
              RingHom.mem_ker.mpr ((hjspec V).2.1 _)⟩ : (kernelIdeal φ.hom V)) =
              ⟨(R.obj.map f).hom (⟨jmap.val.app U x,
                  RingHom.mem_ker.mpr ((hjspec U).2.1 x)⟩ : (kernelIdeal φ.hom U)).val,
                map_kernel φ.hom f (RingHom.mem_ker.mpr ((hjspec U).2.1 x))⟩ :=
            Subtype.ext (PresheafOfModulesOfCommRing.naturality_apply jmap.val f x)
          rw [h1, conormalClass_map_restriction] } }
  let fwd := e.symm classMap
  have fwd_class : ∀ (V : AlgebraicSpaceEtaleObject F.X.toSchPseudofunctor) x,
      fwd.val.app (op V) (dmConormalClass i hX hF V x) =
        Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ (op V)
          ⟨jmap.val.app (op V) x, RingHom.mem_ker.mpr ((hjspec (op V)).2.1 x)⟩ := by
    intro V x
    have h := he fwd V x
    rw [Equiv.apply_symm_apply] at h
    convert h.symm using 2 <;> dsimp only
  refine ⟨⟨fwd, inv, ?_, ?_⟩, ?_, ?_⟩
  · obtain ⟨e₂, he₂⟩ := dmConormalClass_homEquiv i hX hF (dmConormalModule i hX hF)
    have htmp : e₂ (fwd ≫ inv) = e₂ (𝟙 (dmConormalModule i hX hF)) := by
      ext V x
      rw [he₂ (fwd ≫ inv) V.unop x, he₂ (𝟙 _) V.unop x]
      change inv.val.app V (fwd.val.app V (dmConormalClass i hX hF V.unop x)) =
        dmConormalClass i hX hF V.unop x
      rw [fwd_class, inv_class]
      congr 1
      apply (hjspec V).1
      rw [toKer_spec]
    exact e₂.injective htmp
  · refine conormal_hom_ext.{u + 1, u + 1, u + 1, 0} φ _ ?_
    intro U x
    change fwd.val.app U (inv.val.app U
      (Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U x)) =
      Stacks.Sites.Conormal.conormalClass.{u + 1, u + 1, u + 1, 0} J R R (structureSheafCommRing F.X.toSchPseudofunctor) (𝟙 R) φ U x
    rw [inv_class, fwd_class]
    congr 1
    apply Subtype.ext
    exact toKer_spec U x
  · intro V y
    rw [fwd_class]
    congr 1
    apply Subtype.ext
    exact hjmap V y
  · intro U g
    exact ⟨toKer U g, (hjmap U.unop (toKer U g)).symm.trans (toKer_spec U g), inv_class U g⟩

end HodgeAtoms
