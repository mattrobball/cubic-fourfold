module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_nodal_dualizing_line.local_determinant_line_invertible.relative_cotangent_determinant_invertible
import TauCeti.Algebra.Category.ModuleCat.Sheaf.ExteriorPower.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalBasis
import TauCeti.AlgebraicGeometry.Sites.Big.Module
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic
import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.AlgebraicGeometry.Modules.Unit
import StacksFrontier.AlgebraicGeometry.RingedSpace.RestrictTransitive
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.ResidueField
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child3
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.fiber.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_scheme_chart_dense_subsite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonoidalCategory

universe u

namespace HodgeAtoms

attribute [local instance] CategoryTheory.uliftCategory

/-- For a morphism of schemes that is smooth of relative dimension one, its ordinary Zariski
relative differential sheaf is invertible. -/
theorem schemeDifferentialPair_isInvertible_of_smoothOfRelativeDimension_one
    {V W : Scheme.{u}} (p : V ⟶ W) [SmoothOfRelativeDimension 1 p] :
    TauCeti.SheafOfModules.IsInvertible.{u, u, u} (HodgeAtoms.schemeDifferentialPair p).1 := by
  have hRaw := relativeCotangentDeterminant_invertible (p := p) (i := 𝟙 V) (d := 1)
  exact (TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible V).prop_of_iso
    (((SheafOfModules.exteriorPowerOneIso V.sheaf).app _).trans
      ((Scheme.Modules.pullbackId V).app (HodgeAtoms.schemeDifferentialPair p).1)) hRaw

/-- If `e : X ≅ AlgSpace.ofScheme.obj Z` is an isomorphism of algebraic spaces and `N` is an
invertible quasi-coherent module on `Z`, then its étale module realization along `e.hom` on
the scheme-object étale site of `X` is invertible. -/
theorem etaleModuleRealization_isInvertible_of_iso
    (X : AlgSpace.{u}) (Z : Scheme.{u}) (e : X ≅ AlgSpace.ofScheme.obj Z)
    (N : Z.Modules) (hN : N.IsQuasicoherent)
    [hNinv : TauCeti.SheafOfModules.IsInvertible.{u, u, u} N] :
    TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      (HodgeAtoms.Stack.etaleModuleRealization X Z e.hom N hN) := by
  classical
  let S := (ofAlgSpace X).toSchPseudofunctor
  let C_site := InducedCategory (AlgebraicSpaceEtaleObject S)
    (fun A : SchemeChartEtaleObjectData S => A.object)
  let E := HodgeAtoms.Stack.etaleModuleRealization X Z e.hom N hN
  let Ns : SheafOfModules.{u} Z.ringCatSheaf := N
  have hNs : TauCeti.SheafOfModules.IsInvertible.{u, u, u} Ns := hNinv
  let t := TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible (R := Z.ringCatSheaf) Ns (hM := hNs)
  have hDM : IsDeligneMumford (ofAlgSpace X) := algebraicSpace_isDeligneMumford X
  let g : S.StrongTrans (schemeStack Z).toSchPseudofunctor :=
    ofPresheafHom e.hom.hom
  have hcomp_map : ∀ {A B C : Scheme.{u}} (f : A ⟶ B) (h : B ⟶ C),
      (AlgSpace.ofScheme.map f).hom ≫ (AlgSpace.ofScheme.map h).hom =
        (AlgSpace.ofScheme.map (f ≫ h)).hom := by
    intro A B C f h
    rw [← CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
    rw [← CategoryTheory.Functor.map_comp]
  have hiso : ∀ {A B : AlgSpace.{u}} (iso : A ≅ B), IsEtaleSpaceHom iso.hom := by
    intro A B iso
    refine isEtaleSpaceHom_of_isPullback iso.hom (fun T f => ?_)
    refine ⟨yoneda.obj T, IsAlgebraicSpace.yoneda_obj T, f ≫ iso.inv.hom,
      yoneda.map (𝟙 T), ?_, ?_⟩
    · exact IsPullback.of_vert_isIso ⟨by simp [Category.assoc]⟩
    · exact (holdsViaSome_etale_iff_scheme_etale_component (𝟙 T)).2
        (inferInstance : Etale (𝟙 T))
  let U (i : t.I) : Z.Opens := t.X i
  let W_obj (i : t.I) : AlgebraicSpaceEtaleObject S :=
    { V := AlgSpace.ofScheme.obj (U i).toScheme
      v := HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom
      isEtale := (isEtaleSpaceHom_iff _).mp
        (isEtaleSpaceHom_comp _ _
          ((schemeYoneda_morphism_isEtale_iff Z (U i).toScheme (U i).ι).1 inferInstance)
          (hiso e.symm)) }
  let W (i : t.I) : C_site :=
    { object := W_obj i, U := (U i).toScheme, chart := Iso.refl _ }
  have hQbase (Q : C_site) :
      Q.chart.inv.hom ≫ homOfStrongTransAlg (A := Q.object.V) (B := X) Q.object.v =
        (AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom ≫ e.inv.hom :=
    schemeChartToBase_iso_chart_inv X Z e Q g rfl
  have hWbase (i : t.I) : schemeChartToBase (W i) g = (U i).ι := by
    have hq := hQbase (W i)
    have hC : (W i).chart.inv.hom = 𝟙 ((W i).object.V).obj := rfl
    have hM : homOfStrongTransAlg (A := (W i).object.V) (B := X) (W i).object.v =
        (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom := by
      exact homOfStrongTransAlg_ofPresheafHom (A := (W i).object.V) (B := X)
        (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom
    rw [hC, hM, Category.id_comp] at hq
    have hL : (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom =
        (AlgSpace.ofScheme.map (U i).ι).hom ≫ e.inv.hom := rfl
    rw [hL] at hq
    have he' : e.inv.hom ≫ e.hom.hom = 𝟙 ((AlgSpace.ofScheme.obj Z).obj) := by
      exact congrArg (fun m : AlgSpace.ofScheme.obj Z ⟶ AlgSpace.ofScheme.obj Z => m.hom)
        e.inv_hom_id
    have h2 := congrArg (fun k => k ≫ e.hom.hom) hq
    have hEq0 : (AlgSpace.ofScheme.map (U i).ι).hom ≫ (e.inv.hom ≫ e.hom.hom) =
        (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom := by
      calc
        (AlgSpace.ofScheme.map (U i).ι).hom ≫ (e.inv.hom ≫ e.hom.hom)
            = ((AlgSpace.ofScheme.map (U i).ι).hom ≫ e.inv.hom) ≫ e.hom.hom :=
              (Category.assoc _ _ _).symm
        _ = ((AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom ≫ e.inv.hom) ≫
              e.hom.hom := h2
        _ = (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom ≫
              (e.inv.hom ≫ e.hom.hom) := Category.assoc _ _ _
        _ = (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom ≫
              𝟙 ((AlgSpace.ofScheme.obj Z).obj) := by rw [he']
        _ = (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom := Category.comp_id _
    have hEq : (AlgSpace.ofScheme.map (U i).ι).hom =
        (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom := by
      calc
        (AlgSpace.ofScheme.map (U i).ι).hom =
            (AlgSpace.ofScheme.map (U i).ι).hom ≫ 𝟙 ((AlgSpace.ofScheme.obj Z).obj) :=
              (Category.comp_id _).symm
        _ = (AlgSpace.ofScheme.map (U i).ι).hom ≫ (e.inv.hom ≫ e.hom.hom) := by
              rw [he']
        _ = (AlgSpace.ofScheme.map (schemeChartToBase (W i) g)).hom := hEq0
    have hAlg : AlgSpace.ofScheme.map (U i).ι =
        AlgSpace.ofScheme.map (schemeChartToBase (W i) g) :=
      CategoryTheory.InducedCategory.hom_ext hEq
    have hpre := congrArg AlgSpace.ofScheme.preimage hAlg
    simpa only [CategoryTheory.Functor.preimage_map] using hpre.symm
  have hCov : (schemeObjectSite S).CoversTop (fun i : ULift.{u + 1, u} t.I => W i.down) := by
    intro Q
    let ρ : Q.U ⟶ Z := schemeChartToBase Q g
    let Vi (i : t.I) : Q.U.Opens := ρ ⁻¹ᵁ U i
    have hVi_range (i : t.I) :
        Set.range ((Vi i).ι ≫ ρ).base ⊆ Set.range (U i).ι.base := by
      rintro _ ⟨y, rfl⟩
      exact ⟨⟨ρ.base y.1, y.2⟩, rfl⟩
    let ℓi (i : t.I) : (Vi i).toScheme ⟶ (U i).toScheme :=
      IsOpenImmersion.lift (U i).ι ((Vi i).ι ≫ ρ) (hVi_range i)
    have hℓi (i : t.I) : ℓi i ≫ (U i).ι = (Vi i).ι ≫ ρ :=
      IsOpenImmersion.lift_fac (U i).ι ((Vi i).ι ≫ ρ) (hVi_range i)
    have htoX : IsRepresentableWith (HoldsViaSome @Etale) Q.toX :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff _).mp (hiso Q.chart.symm)) Q.object.isEtale
    let objY (i : t.I) : AlgebraicSpaceEtaleObject S :=
      { V := AlgSpace.ofScheme.obj (Vi i).toScheme
        v := (HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Vi i).ι)).vcomp Q.toX
        isEtale := compositionRepresentableEtale _ _
          ((isEtaleSpaceHom_iff _).mp
            ((schemeYoneda_morphism_isEtale_iff Q.U (Vi i).toScheme (Vi i).ι).1 inferInstance))
          htoX }
    let Yi (i : t.I) : C_site :=
      { object := objY i, U := (Vi i).toScheme, chart := Iso.refl _ }
    let φQ (i : t.I) : (objY i).V ⟶ Q.object.V :=
      AlgSpace.ofScheme.map (Vi i).ι ≫ Q.chart.inv
    let toQhom (i : t.I) : objY i ⟶ Q.object :=
      EtaleSiteHom.ofComponents (φQ i) (fun _ _ => Iso.refl _)
        (by intros; exact Subsingleton.elim _ _)
    let toQ (i : t.I) : Yi i ⟶ Q := InducedCategory.homMk (toQhom i)
    have hsec (i : t.I) :
        homOfStrongTransAlg (A := (objY i).V) (B := X) (objY i).v =
          (AlgSpace.ofScheme.map (ℓi i)).hom ≫
            homOfStrongTransAlg (A := (W i).object.V) (B := X) (W i).object.v := by
      let fα : (ofAlgSpace (objY i).V).toSchPseudofunctor.StrongTrans
          (ofAlgSpace (AlgSpace.ofScheme.obj Q.U)).toSchPseudofunctor :=
        HodgeAtoms.Stack.ofPresheafHom (yoneda.map (Vi i).ι)
      have hα : homOfStrongTransAlg fα = (AlgSpace.ofScheme.map (Vi i).ι).hom := by
        exact homOfStrongTransAlg_ofPresheafHom (A := (objY i).V)
          (B := AlgSpace.ofScheme.obj Q.U) (AlgSpace.ofScheme.map (Vi i).ι).hom
      have htoXeq : homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Q.U) (B := X) Q.toX =
          (AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom ≫ e.inv.hom := by
        let hchart_trans :
            (ofAlgSpace (AlgSpace.ofScheme.obj Q.U)).toSchPseudofunctor.StrongTrans
              (ofAlgSpace Q.object.V).toSchPseudofunctor :=
          HodgeAtoms.Stack.ofPresheafHom Q.chart.inv.hom
        have htoX_eq : Q.toX = hchart_trans.vcomp Q.object.v := by
          dsimp only [SchemeChartEtaleObjectData.toX]
          rfl
        have h1 : homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Q.U) (B := X) Q.toX =
            homOfStrongTransAlg hchart_trans ≫
              homOfStrongTransAlg (A := Q.object.V) (B := X) Q.object.v := by
          rw [htoX_eq]
          exact homOfStrongTransAlg_vcomp hchart_trans Q.object.v
        have h2 : homOfStrongTransAlg hchart_trans = Q.chart.inv.hom := by
          exact homOfStrongTransAlg_ofPresheafHom (A := AlgSpace.ofScheme.obj Q.U)
            (B := Q.object.V) Q.chart.inv.hom
        rw [h1, h2]
        exact hQbase Q
      have hobjY : homOfStrongTransAlg (A := (objY i).V) (B := X) (objY i).v =
          homOfStrongTransAlg fα ≫
            homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Q.U) (B := X) Q.toX :=
        homOfStrongTransAlg_vcomp fα Q.toX
      have hWv : homOfStrongTransAlg (A := (W i).object.V) (B := X) (W i).object.v =
          (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom := by
        exact homOfStrongTransAlg_ofPresheafHom (A := (W i).object.V) (B := X)
          (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom
      calc
        homOfStrongTransAlg (A := (objY i).V) (B := X) (objY i).v
            = homOfStrongTransAlg fα ≫
                homOfStrongTransAlg (A := AlgSpace.ofScheme.obj Q.U) (B := X) Q.toX := hobjY
        _ = (AlgSpace.ofScheme.map (Vi i).ι).hom ≫
              ((AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom ≫ e.inv.hom) := by
              rw [hα, htoXeq]
        _ = ((AlgSpace.ofScheme.map (Vi i).ι).hom ≫
              (AlgSpace.ofScheme.map (schemeChartToBase Q g)).hom) ≫ e.inv.hom := by
              rw [Category.assoc]
        _ = (AlgSpace.ofScheme.map ((Vi i).ι ≫ schemeChartToBase Q g)).hom ≫ e.inv.hom := by
              rw [hcomp_map]
        _ = (AlgSpace.ofScheme.map ((ℓi i) ≫ (U i).ι)).hom ≫ e.inv.hom := by
              rw [← hℓi i]
        _ = ((AlgSpace.ofScheme.map (ℓi i)).hom ≫
              (AlgSpace.ofScheme.map (U i).ι).hom) ≫ e.inv.hom := by
              rw [hcomp_map]
        _ = (AlgSpace.ofScheme.map (ℓi i)).hom ≫
              ((AlgSpace.ofScheme.map (U i).ι).hom ≫ e.inv.hom) := by
              rw [Category.assoc]
        _ = (AlgSpace.ofScheme.map (ℓi i)).hom ≫
              (AlgSpace.ofScheme.map (U i).ι ≫ e.inv).hom := by
              rw [CategoryTheory.ObjectProperty.FullSubcategory.comp_hom]
        _ = (AlgSpace.ofScheme.map (ℓi i)).hom ≫
              homOfStrongTransAlg (A := (W i).object.V) (B := X) (W i).object.v := by
              rw [hWv]
    let toWhom (i : t.I) : objY i ⟶ (W i).object :=
      EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map (ℓi i))
        (fun T x => eqToIso <| (Pseudofunctor.ofPresheaf.objEquiv T).injective <| by
          exact (congrArg (fun η => η.app T x) (hsec i)).trans rfl)
        (by intros; exact Subsingleton.elim _ _)
    let toW (i : t.I) : Yi i ⟶ W i := InducedCategory.homMk (toWhom i)
    have hArrows : Sieve.ofArrows Yi toQ ∈ schemeObjectSite S Q := by
      refine (schemeChartsDense X).functorPushforward_mem_iff.mp ?_
      rw [Sieve.functorPushforward_ofArrows]
      refine etaleTopology_sieve_mem_of_pointSurj
        (fun W' f _ => etaleSiteHom_isEtale (ofAlgSpace X) hDM f) ?_
      intro x
      have schemePoint_surj (T : Scheme.{u}) (p : Points (yoneda.obj T)) :
          ∃ z : T, schemePoint T z = p := by
        refine Points.ind (fun fp => ?_) p
        obtain ⟨K, hK, ⟨eK⟩⟩ := fp.isSpecOfField
        let _ := hK.toField
        let eK : fp.S ≅ Spec (CommRingCat.of K) := eK
        let s0 : fp.S := eK.inv default
        let φ : fp.S ⟶ T := fp.x
        refine ⟨φ s0, Points.sound ⟨Spec (fp.S.residueField s0),
          ⟨fp.S.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
          Spec.map (φ.residueFieldMap s0), fp.S.fromSpecResidueField s0, ?_⟩⟩
        exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField φ s0
      let xU : Points (yoneda.obj Q.U) := Points.map Q.chart.hom.hom x
      obtain ⟨z, hz⟩ := schemePoint_surj Q.U xU
      obtain ⟨Vopen, fV, hfV, hzV⟩ :=
        (Opens.mem_grothendieckTopology Z).mp (t.coversTop ⊤) (ρ.base z) trivial
      obtain ⟨i, ⟨gV⟩⟩ := (Sieve.mem_ofObjects_iff _ fV).mp hfV
      have hzi : z ∈ Vi i := gV.le hzV
      let y0 : (Vi i).toScheme := ⟨z, hzi⟩
      refine ⟨objY i, toQhom i, Sieve.ofArrows_mk _ _ i, schemePoint (Vi i).toScheme y0, ?_⟩
      calc Points.map (φQ i).hom (schemePoint (Vi i).toScheme y0)
          = Points.map Q.chart.inv.hom
              (Points.map (yoneda.map (Vi i).ι) (schemePoint (Vi i).toScheme y0)) :=
            pointsMap_comp (yoneda.map (Vi i).ι) Q.chart.inv.hom _
        _ = Points.map Q.chart.inv.hom (schemePoint Q.U ((Vi i).ι.base y0)) :=
            congrArg _ (schemePoint_map (Vi i).ι y0)
        _ = Points.map Q.chart.inv.hom (schemePoint Q.U z) := rfl
        _ = Points.map Q.chart.inv.hom xU := by rw [hz]
        _ = Points.map (Q.chart.hom.hom ≫ Q.chart.inv.hom) x :=
            (pointsMap_comp Q.chart.hom.hom Q.chart.inv.hom x).symm
        _ = Points.map (𝟙 Q.object.V.obj) x := by congr 1; simp
        _ = x := pointsMap_id _ _
    refine GrothendieckTopology.superset_covering _ ?_ hArrows
    intro B f hf
    rw [Sieve.mem_ofArrows_iff] at hf
    obtain ⟨i, b, rfl⟩ := hf
    rw [Sieve.mem_ofObjects_iff]
    exact ⟨ULift.up i, ⟨b ≫ toW i⟩⟩
  let α_i (i : t.I) :
      Scheme.Modules.unit (W i).U ≅
        (Scheme.Modules.pullback (schemeChartToBase (W i) g)).obj N :=
    let ei : SheafOfModules.unit (Z.ringCatSheaf.over (U i)) ≅ N.over (U i) :=
      (TauCeti.SheafOfModules.freePUnitIsoUnit _).symm ≪≫ t.iso i
    (Scheme.Modules.pullbackObjUnitIso (U i).ι).symm ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).symm.app (𝟙_ Z.Modules)) ≪≫
      ((Scheme.Modules.overFunctorEquiv (U i)).symm.app (𝟙_ Z.Modules)) ≪≫
      ((Scheme.Modules.overEquiv (U i)).functor.mapIso
        (Stacks.SheafOfModules.overUnitIso Z.ringCatSheaf (U i))) ≪≫
      ((Scheme.Modules.overEquiv (U i)).functor.mapIso ei) ≪≫
      ((Scheme.Modules.overFunctorEquiv (U i)).app N) ≪≫
      ((Scheme.Modules.restrictFunctorIsoPullback (U i).ι).app N) ≪≫
      ((Scheme.Modules.pullbackCongr (hWbase i).symm).app N)
  let φ_i (i : t.I) :
      (Scheme.Modules.pullback (schemeChartToBase (W i) g)).obj (𝟙_ Z.Modules) ⟶
        (Scheme.Modules.pullback (schemeChartToBase (W i) g)).obj N :=
    (Scheme.Modules.pullbackObjUnitIso (schemeChartToBase (W i) g)).hom ≫ (α_i i).hom
  have hφ_i_iso (i : t.I) : IsIso (φ_i i) := by
    dsimp only [φ_i]
    infer_instance
  let s₀ (i : t.I) :
      Γ((Scheme.Modules.pullback (schemeChartToBase (W i) g)).obj N, ⊤) :=
    (Scheme.Modules.bigSectionsEquiv N
      (Over.mk (schemeChartToBase (W i) g))).symm (φ_i i)
  let s (i : ULift.{u + 1, u} t.I) : E.val.obj (op (W i.down)) :=
    ULift.up (s₀ i.down)
  refine TauCeti.SheafOfModules.IsInvertible.of_bijective_smul.{u + 1, u + 1, u + 1}
    (fun i : ULift.{u + 1, u} t.I => W i.down) hCov s ?_
  intro i B f
  let hf : B.U ⟶ (W i.down).U :=
    dmEtaleChartMap (Z := ofAlgSpace X) (W := W i.down) (W' := B) f.hom
  let f_over : Over.mk (schemeChartToBase B g) ⟶
      Over.mk (schemeChartToBase (W i.down) g) :=
    Over.homMk hf (dmEtaleChartMap_comp_schemeChartToBase f g)
  have hs0_iso (j : t.I) :
      IsIso (Scheme.Modules.bigSectionsEquiv N
        (Over.mk (schemeChartToBase (W j) g)) (s₀ j)) := by
    dsimp only [s₀]
    rw [Equiv.apply_symm_apply]
    exact hφ_i_iso j
  let s_B : Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) :=
    Scheme.Modules.bigSectionsRestrict N f_over (s₀ i.down)
  let φ_B : (Scheme.Modules.pullback (schemeChartToBase B g)).obj (𝟙_ Z.Modules) ⟶
      (Scheme.Modules.pullback (schemeChartToBase B g)).obj N :=
    Scheme.Modules.bigSectionsEquiv N
      (Over.mk (schemeChartToBase B g)) s_B
  haveI : IsIso φ_B :=
    bigSectionsEquiv_isIso_of_isIso N f_over (hs0_iso i.down)
  let ψ_B : Scheme.Modules.unit B.U ⟶
      (Scheme.Modules.pullback (schemeChartToBase B g)).obj N :=
    (Scheme.Modules.pullbackObjUnitIso (schemeChartToBase B g)).inv ≫ φ_B
  haveI : IsIso ψ_B := inferInstance
  have hψ_bij : Function.Bijective (ψ_B.app ⊤) :=
    (ConcreteCategory.isIso_iff_bijective (ψ_B.app ⊤)).mp inferInstance
  have hψ_apply (a : Γ(B.U, ⊤)) : ψ_B.app ⊤ a = a • s_B := by
    have h1 : ψ_B.app ⊤ (a • (1 : Γ(B.U, ⊤))) =
        a • ψ_B.app ⊤ (1 : Γ(B.U, ⊤)) :=
      Scheme.Modules.Hom.app_smul ψ_B a (1 : Γ(B.U, ⊤))
    rw [smul_eq_mul, mul_one] at h1
    rw [h1]
    congr 1
    have h2 : (Scheme.Modules.bigSectionsEquiv N
        (Over.mk (schemeChartToBase B g))).symm φ_B = s_B := by
      dsimp only [φ_B]
      exact Equiv.symm_apply_apply _ _
    rw [← h2]
    exact (Scheme.Modules.bigSectionsEquiv_symm_apply N
      (Over.mk (schemeChartToBase B g)) φ_B).symm
  let ev : (chartRealizationStructureRingPresheaf S ⋙ forget₂ CommRingCat RingCat).obj (op B) →+*
      Γ(B.U, ⊤) :=
    (representedGlobalSectionsEvaluation B.U).toRingHom.comp (globalFunctionsMap B.chart.inv.hom)
  have hev_bij : Function.Bijective ev := by
    have hgm_bij : Function.Bijective (globalFunctionsMap B.chart.inv.hom) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨globalFunctionsMap B.chart.hom.hom, ?_, ?_⟩
      · intro r
        rw [globalFunctionsMap_comp_apply]
        have hch : B.chart.hom.hom ≫ B.chart.inv.hom = 𝟙 B.object.V.obj :=
          congrArg (fun m => m.hom) B.chart.hom_inv_id
        rw [hch, globalFunctionsMap_id_apply]
      · intro r
        rw [globalFunctionsMap_comp_apply]
        have hch : B.chart.inv.hom ≫ B.chart.hom.hom =
            𝟙 ((AlgSpace.ofScheme.obj B.U).obj) :=
          congrArg (fun m => m.hom) B.chart.inv_hom_id
        rw [hch, globalFunctionsMap_id_apply]
    exact (representedGlobalSectionsEvaluation B.U).bijective.comp hgm_bij
  let m : E.val.obj (op B) := E.val.map f.op (s i)
  have hm : (show Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) from m.down) =
      s_B := by
    have hmap := etaleModuleRealization_map_down_eq (X := X) (Z := Z) (g := e.hom)
      (N := N) (hN := hN) (T := W i.down) (T' := B) f (s i)
    dsimp only [m, s_B, f_over, g, s, s₀]
    exact hmap
  have hformula : ∀ r : (chartRealizationStructureRingPresheaf S ⋙
        forget₂ CommRingCat RingCat).obj (op B),
      (show Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) from
        (r • m).down) = ψ_B.app ⊤ (ev r) := by
    intro r
    have hsmul := etaleModuleRealization_smul_down (X := X) (Z := Z) (g := e.hom)
      (N := N) (hN := hN) (T := B) r m
    have hsmul' : (show Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) from
        (r • m).down) =
        representedGlobalSectionsEvaluation B.U (globalFunctionsMap B.chart.inv.hom r) •
          (show Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) from m.down) :=
      hsmul
    rw [hsmul', hm]
    exact (hψ_apply (ev r)).symm
  let R_B := (chartRealizationStructureRingPresheaf S ⋙ forget₂ CommRingCat RingCat).obj (op B)
  have hcomp_bij : Function.Bijective (fun r : R_B =>
      (show Γ((Scheme.Modules.pullback (schemeChartToBase B g)).obj N, ⊤) from
        (r • m).down)) := by
    rw [funext hformula]
    exact hψ_bij.comp hev_bij
  have hcomp_bij_carrier : Function.Bijective (fun r : R_B =>
      (r • m).down) :=
    hcomp_bij
  have hcomp_bij' : Function.Bijective (fun r : R_B => r • E.val.map f.op (s i)) := by
    have hcomp_bij2 : Function.Bijective (fun r : R_B =>
        (r • E.val.map f.op (s i)).down) :=
      hcomp_bij_carrier
    have hcomp_bij3 : Function.Bijective
        (ULift.down ∘ fun r : R_B => r • E.val.map f.op (s i)) :=
      hcomp_bij2
    exact (Function.Bijective.of_comp_iff' Equiv.ulift.bijective
      (fun r : R_B => r • E.val.map f.op (s i))).mp (by
        simpa only [Equiv.ulift_apply] using hcomp_bij3)
  exact hcomp_bij'

end HodgeAtoms
