module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.ulift_module_presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
import Mathlib.Algebra.Category.Grp.Zero
import TauCeti.CategoryTheory.Sites.CommRingCat
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».etale_chart_slice.api
import HodgeAtoms.Nodes.def.stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.etale_zariski_direct_image_isQuasicoherent.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_degree_zero_comparison_comp_id_identity_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.ordinary_scheme_etale_identity_chart_open_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.scheme_etale_zariski_module_presheaf.api.scheme_etale_zariski_module_presheaf_isSheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.span_range_d
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.sheaf_differential_span_range_d_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.zariski_presheaf_of_modules_hom_ext_of_locally_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism.api
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.AffineRestrictTwist
import StacksFrontier.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.BundleTwistVanishing

public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.SchemeEtaleZariski
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false

/-- Cancellation on the realization side: a pair of comparison maps between the
universe-lifted ordinary differentials and the Zariski realization of the etale
differentials, each carrying the other's universal derivation to the canonical
one, compose to the identity on the realization. -/
@[blueprint "ordinary_scheme_etale_degree_zero_comparison_comp_id"]
theorem ordinarySchemeEtaleDegreeZeroComparisonCompId {R : CommRingCat.{u}} {X A : Scheme.{u}}
    (eA : A ≅ Spec R) (s : X ⟶ A) :
    letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
    let hX := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj X)
    let hA := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj A)
    let φ := inducedEtaleRingedToposMorphism (schemeStackMap s) hA hX
    let ε := etaleZariskiRingedToposMorphism X
    let e : X.Opens ≌ AsSmall.{u + 1} X.Opens := AsSmall.equiv
    let D := X.relativeDifferentials R
    let D_et := (sheafDifferentialPair φ.structureMap).1
    let ringMap :=
      (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction ε.geometric).homEquiv _ _
        ε.structureMap
    ∀ (f : (uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val) ⟶
        schemeEtaleZariskiModulePresheaf X D_et)
      (g : schemeEtaleZariskiModulePresheaf X D_et ⟶
        uliftModulePresheaf.{u + 1} X.ringCatSheaf.obj D.val),
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        f.app (op U) (ULift.up ((X.universalDerivation R).d x)) =
          (sheafDifferentialPair φ.structureMap).2.d xEt) →
      (∀ (U : X.Opens) (x : X.ringCatSheaf.obj.obj (op U)),
        let J := op (e.functor.obj U)
        let xEt := ringMap.hom.app J (ULift.up x)
        g.app (op U) ((sheafDifferentialPair φ.structureMap).2.d xEt) =
          ULift.up ((X.universalDerivation R).d x)) →
      g ≫ f = 𝟙 _ := by
  intro hX hA φ ε e D D_et ringMap f g hf hg
  letI : X.Over (Spec R) := ⟨s ≫ eA.hom⟩
  let src := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))
  let tgt := (schemeEtaleComparisonFunctor A).obj (Scheme.Etale.mk (𝟙 A))
  obtain ⟨σ, hσ⟩ := ordinarySchemeEtaleDegreeZeroComparisonIdChartSquare s
  let c : RelativeDifferentialChart (f := schemeStackMap s) (hX := hX) (hY := hA) :=
    ⟨src, tgt, σ⟩
  let d_et := (sheafDifferentialPair φ.structureMap).2
  let E := schemeEtaleZariskiModulePresheaf X D_et
  let S : ∀ U : X.Opens, Set (E.obj (op U)) := fun U =>
    Set.range fun x : X.ringCatSheaf.obj.obj (op U) =>
      d_et.d (ringMap.hom.app (op (e.functor.obj U)) (ULift.up x))
  have hlocSpan : ∀ (V : X.Opens), IsAffineOpen V →
      Submodule.span (X.ringCatSheaf.obj.obj (op V)) (S V) = ⊤ := by
    intro V hV
    let T := (schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk V.ι)
    let k := schemeChartToBase T
      (HodgeAtoms.Stack.ofPresheafHom c.source.chart.hom.hom)
    let q := k ≫ c.schemeMap
    letI : IsAffine T.U := by
      rw [schemeEtaleComparisonFunctor_obj_U]
      exact Stacks.ProjectiveBundle.isAffine_of_isAffineOpen hV
    letI : IsAffine c.target.U := by
      change IsAffine A
      exact AlgebraicGeometry.IsAffine.of_isIso eA.hom
    have hchartSpan :
        letI : Module (globalFunctions T.object.V.obj) (c.ordinaryModule.val.obj (op T)) :=
          (c.ordinaryModule.val.obj (op T)).isModule
        Submodule.span (globalFunctions T.object.V.obj)
          (Set.range fun a : globalFunctions T.object.V.obj =>
            ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) a) = ⊤ := by
      exact ordinaryChartDerivationValue_span_range_d_eq_top c.source.chart c.schemeMap T
        (schemeChartToBase_etale c.source.chart T)
    obtain ⟨ec, hec⟩ := etaleDifferentialPair_chartComparison_exists c
    let U' := (relativeChartSiteFunctor c.source.object).obj T
    have hsiteSpan :
        Submodule.span ((structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
          (op U'))
          (Set.range fun a :
            (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj (op U') =>
            d_et.d (X := op U') a) = ⊤ := by
      let Rchart := globalFunctions T.object.V.obj
      let Rsite := (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj (op U')
      let ηNat := toSheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
        (structurePresheaf (schemeStack X).toSchPseudofunctor)
      let ηIso : structurePresheaf (schemeStack X).toSchPseudofunctor ≅
          (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj :=
        @CategoryTheory.asIso _ _ _ _ ηNat
          (isIso_toSheafify_structurePresheaf (schemeStack X))
      let η := ηNat.app (op U')
      let θIso := ηIso.app (op U')
      let θ : Rchart →+* Rsite := θIso.hom.hom
      have hηNat : ηIso.hom = ηNat := by rfl
      have hθη : ∀ a : Rchart, θ a = η.hom a := by
        intro a
        change (ηIso.hom.app (op U')).hom a = (ηNat.app (op U')).hom a
        rw [hηNat]
        rfl
      let MD := ((relativeChartRestriction c.source.object).obj D_et).val.obj (op T)
      letI : Module Rchart (c.ordinaryModule.val.obj (op T)) :=
        (c.ordinaryModule.val.obj (op T)).isModule
      letI : Module Rchart MD := MD.isModule
      letI : Module Rsite MD := (D_et.val.obj (op U')).isModule
      letI : Module
          (↑((sheafify (etaleTopology (schemeStack X).toSchPseudofunctor)
            (structurePresheaf (schemeStack X).toSchPseudofunctor)).obj (op U'))) MD :=
        (D_et.val.obj (op U')).isModule
      let iT : MD ≅ c.ordinaryModule.val.obj (op T) :=
        { hom := ec.hom.val.app (op T)
          inv := ec.inv.val.app (op T)
          hom_inv_id := by
            exact congrArg (fun j => j.val.app (op T)) ec.hom_inv_id
          inv_hom_id := by
            exact congrArg (fun j => j.val.app (op T)) ec.inv_hom_id }
      let eT := iT.toLinearEquiv
      let F : c.ordinaryModule.val.obj (op T) → MD := fun m => eT.symm m
      have hθsurj : Function.Surjective θ := by
        intro r
        refine ⟨θIso.inv.hom r, ?_⟩
        change θIso.hom.hom (θIso.inv.hom r) = r
        exact θIso.inv_hom_id_apply r
      have hgen : ∀ a : Rchart,
          F (ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) a) =
            d_et.d (X := op U') (θ a) := by
        intro a
        rw [← hec T a]
        change eT.symm (eT (d_et.d (X := op U') (η.hom a))) =
          d_et.d (X := op U') (θ a)
        exact (eT.symm_apply_apply _).trans
          (congrArg (d_et.d (X := op U')) (hθη a).symm)
      have hzero : F 0 = 0 := by
        change eT.symm 0 = 0
        exact eT.symm.map_zero
      have hadd : ∀ x y, F (x + y) = F x + F y := by
        intro x y
        change eT.symm (x + y) = eT.symm x + eT.symm y
        exact eT.symm.map_add x y
      have hsmul : ∀ r x, F (r • x) = θ r • F x := by
        intro r x
        have hrel : r • F x = η.hom r • F x :=
          relativeChartRestriction_smul c.source.object D_et T r (F x)
        have hscalar : η.hom r • F x = θ r • F x := by
          exact congrArg (fun t => t • F x) (hθη r).symm
        exact (eT.symm.map_smul r x).trans (hrel.trans hscalar)
      have hsurj : Function.Surjective F := eT.symm.surjective
      have htransfer :
          Submodule.span Rsite
            (Set.range fun a : Rchart => F
              (ordinaryChartDerivationValue c.source.chart c.schemeMap T
                (schemeChartToBase_etale c.source.chart T) a)) = ⊤ :=
        Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.span_range_eq_top_of_semilinear_surjective
          θ F hzero hadd hsmul hsurj _ hchartSpan
      have hrange :
          Set.range (fun a : Rchart => F
            (ordinaryChartDerivationValue c.source.chart c.schemeMap T
              (schemeChartToBase_etale c.source.chart T) a)) =
          Set.range (fun r : Rsite => d_et.d (X := op U') r) := by
        ext z
        constructor
        · rintro ⟨a, rfl⟩
          exact ⟨θ a, (hgen a).symm⟩
        · rintro ⟨r, rfl⟩
          obtain ⟨a, ha⟩ := hθsurj r
          refine ⟨a, ?_⟩
          have hstep : d_et.d (X := op U') (θ a) = d_et.d (X := op U') r :=
            congrArg (d_et.d (X := op U')) ha
          exact (hgen a).trans hstep
      rw [hrange] at htransfer
      exact htransfer
    obtain ⟨i, hi⟩ := ordinarySchemeEtaleIdentityChartOpenIso X V
    let idChart := ((schemeEtaleComparisonFunctor X).obj (Scheme.Etale.mk (𝟙 X))).object
    let G := zariskiRestrictionSiteFunctor (schemeStack X).toSchPseudofunctor X
      idChart.v idChart.isEtale
    let GV := G.obj V
    have hGSpan :
        Submodule.span ((structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
          (op GV))
          (Set.range fun a :
            (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
              (op GV) =>
            d_et.d (X := op GV) a) = ⊤ := by
      exact sheafDifferentialPair_span_range_d_eq_top_of_iso d_et i hsiteSpan
    have hrealizedSpan : Submodule.span (X.ringCatSheaf.obj.obj (op V)) (S V) = ⊤ := by
      let b := etaleZariskiRingEquiv X V
      letI : RingHomInvPair b.toRingHom b.symm.toRingHom :=
        RingHomInvPair.of_ringEquiv b
      letI : RingHomInvPair b.symm.toRingHom b.toRingHom :=
        RingHomInvPair.of_ringEquiv_symm b
      obtain ⟨β, hβ⟩ := etaleDirectImageSectionsEquiv X D_et V
      let F : ↑(D_et.val.obj (op GV)) →
          ↑((schemeEtaleZariskiModulePresheaf X D_et).obj (op V)) :=
        fun t => β.symm.toFun t
      have hzero : F 0 = 0 := by simpa [E, F] using β.symm.map_zero
      have hadd : ∀ x y, F (x + y) = F x + F y := by
        intro x y
        simpa [E, F] using β.symm.map_add x y
      have hsmul : ∀ r x, F (r • x) = b.symm r • F x := by
        intro r x
        change β.symm.toFun (r • x) = b.symm r • β.symm.toFun x
        exact β.symm.map_smulₛₗ r x
      have hsurj : Function.Surjective F := by
        intro y
        refine ⟨β.toFun y, ?_⟩
        change β.symm.toFun (β.toFun y) = y
        exact β.symm_apply_apply y
      have htransfer :
          Submodule.span (X.ringCatSheaf.obj.obj (op V))
            (Set.range fun r : (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
              (op GV) => F (d_et.d (X := op GV) r)) = ⊤ :=
        Stacks.AlgebraicGeometry.ProjectiveBundleVanishing.span_range_eq_top_of_semilinear_surjective
          b.symm F hzero hadd hsmul hsurj _ hGSpan
      have hr : ∀ x : X.ringCatSheaf.obj.obj (op V),
          ringMap.hom.app (op (e.functor.obj V)) (ULift.up x) = b x := by
        intro x
        dsimp [ringMap, b]
        rw [SchemeEtaleZariski.etaleZariskiStructureMapOnOpens,
          etaleZariskiRingEquiv_apply]
      have hFid : ∀ t : D_et.val.obj (op GV), F t = t := by
        intro t
        have h := hβ (β.symm.toFun t)
        change β.symm.toFun t = t
        have h₁ : β.symm.toFun t = β.toFun (β.symm.toFun t) := h.symm
        have h₂ : β.toFun (β.symm.toFun t) = t := β.apply_symm_apply t
        exact h₁.trans h₂
      have hrange :
          Set.range (fun r : (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
            (op GV) => F (d_et.d (X := op GV) r)) = S V := by
        have hfun :
            (fun r : (structureSheafCommRing (schemeStack X).toSchPseudofunctor).obj.obj
              (op GV) => F (d_et.d (X := op GV) r)) =
            fun r => d_et.d (X := op GV) r := by
          funext r
          exact hFid (d_et.d (X := op GV) r)
        rw [hfun]
        ext z
        constructor
        · rintro ⟨r, rfl⟩
          obtain ⟨x, hx⟩ := b.surjective r
          refine ⟨x, ?_⟩
          exact congrArg (d_et.d (X := op GV)) ((hr x).trans hx)
        · rintro ⟨x, rfl⟩
          exact ⟨ringMap.hom.app (op (e.functor.obj V)) (ULift.up x), rfl⟩
      rw [hrange] at htransfer
      exact htransfer
    exact hrealizedSpan
  refine presheafOfModules_hom_ext_of_locally_span
    (schemeEtaleZariskiModulePresheaf_isSheaf D_et) S (g ≫ f) (𝟙 E) ?_ ?_
  · intro U z hz
    obtain ⟨x, rfl⟩ := hz
    change f.app (op U) (g.app (op U) _) = _
    rw [hg U x]
    exact hf U x
  · intro U z p hp
    obtain ⟨Vset, hVaff, hpVset, hVUset⟩ :=
      (Scheme.isBasis_affineOpens X).exists_subset_of_mem_open hp U.isOpen
    obtain ⟨V, hVaff', hVset⟩ := hVaff
    have hVU : V ≤ U := by
      change (V : Set X) ⊆ (U : Set X)
      rw [hVset]
      exact hVUset
    have hpV : p ∈ V := by
      change p ∈ (V : Set X)
      rw [hVset]
      exact hpVset
    have hgen := hlocSpan V hVaff'
    refine ⟨V, hVU, hpV, ?_⟩
    let ε := SchemeEtaleZariski.etaleZariskiRingedToposMorphism X
    let Z := ((Sheaf.moduleDirectImage ε).obj D_et).val
    let ψ : X.ringCatSheaf.obj.obj (op V) →+*
        ULift.{u + 1} (X.ringCatSheaf.obj.obj (op V)) :=
      (ULift.ringEquiv : ULift.{u + 1} (X.ringCatSheaf.obj.obj (op V)) ≃+*
        X.ringCatSheaf.obj.obj (op V)).symm.toRingHom
    letI : Module (ULift.{u + 1} (X.ringCatSheaf.obj.obj (op V))) (E.obj (op V)) := by
      change Module
        ((ringCatSheaf (SchemeEtaleZariski.zariskiLiftedCommRingSheaf.{u, u + 1} X).1).obj.obj
          (e.functor.op.obj (op V)))
        (Z.obj (e.functor.op.obj (op V)))
      infer_instance
    letI : Module (X.ringCatSheaf.obj.obj (op V)) (E.obj (op V)) :=
      Module.compHom _ ψ
    letI : Module (X.ringCatSheaf.obj.obj (op V))
        ((ModuleCat.restrictScalars
          (RingCat.Hom.hom (X.ringCatSheaf.obj.map (homOfLE hVU).op))).obj (E.obj (op V))) := by
      change Module (X.ringCatSheaf.obj.obj (op V)) (E.obj (op V))
      infer_instance
    rw [hgen]
    change True
    trivial

end HodgeAtoms.Stack
