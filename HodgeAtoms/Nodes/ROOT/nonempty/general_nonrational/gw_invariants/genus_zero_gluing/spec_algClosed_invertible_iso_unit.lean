module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.LocalTriviality
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.module_pullback_invertible_of_chart_restriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.stack_finite_locally_free_of_affine_chart_sections_finite_projective
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.sheaf_of_modules_is_invertible_module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_qcoh_finite_refine
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_local_cover_lifting.points_surjective_comp_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map

public section

open CategoryTheory Bicategory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

universe u u₁ v₁ w

namespace HodgeAtoms.Stack

attribute [local instance] CategoryTheory.uliftCategory

/-- On any site with a terminal object `T`, if a sheaf of modules `L` becomes isomorphic to the
unit sheaf on the slice over some object `U` receiving a morphism `g : T ⟶ U`, then `L` is
globally isomorphic to the unit sheaf. -/
theorem sheafOfModules_iso_unit_of_terminal_over_iso
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{w}) (L : SheafOfModules.{w} R)
    (T U : C) (fromT : ∀ V : C, V ⟶ T)
    (fromT_unique : ∀ (V : C) (f₁ f₂ : V ⟶ T), f₁ = f₂)
    (g : T ⟶ U)
    (e : SheafOfModules.unit (R.over U) ≅ L.over U) :
    Nonempty (L ≅ SheafOfModules.unit R) := by
  let ov (V : C) : Over U := Over.mk (fromT V ≫ g)
  let ovMap {V' V : C} (u : V' ⟶ V) : ov V' ⟶ ov V :=
    Over.homMk u (by
      change u ≫ fromT V ≫ g = fromT V' ≫ g
      rw [← Category.assoc, fromT_unique V' (u ≫ fromT V) (fromT V')])
  let fwd : SheafOfModules.unit R ⟶ L :=
    ⟨{ app := fun V => e.hom.val.app (op (ov V.unop))
       naturality := fun {V V'} u => e.hom.val.naturality (ovMap u.unop).op }⟩
  let rev : L ⟶ SheafOfModules.unit R :=
    ⟨{ app := fun V => e.inv.val.app (op (ov V.unop))
       naturality := fun {V V'} u => e.inv.val.naturality (ovMap u.unop).op }⟩
  have h1 : fwd ≫ rev = 𝟙 (SheafOfModules.unit R) := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    exact congrArg (fun m => m.val.app (op (ov V.unop))) e.hom_inv_id
  have h2 : rev ≫ fwd = 𝟙 L := by
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    exact congrArg (fun m => m.val.app (op (ov V.unop))) e.inv_hom_id
  exact ⟨⟨rev, fwd, h2, h1⟩⟩

/-- Every invertible sheaf of modules on the small étale site of `Spec K`, where `K` is an
algebraically closed field, is isomorphic to the unit sheaf of modules. -/
theorem isInvertible_iso_unit_of_spec_algClosed
    (K : Type u) [Field K] [IsAlgClosed K]
    (L : SheafOfModules.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor)))
    [hL : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} L] :
    Nonempty (L ≅ SheafOfModules.unit
      (TauCeti.SheafOfModules.ringCatSheaf
        (structureSheafCommRing (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor))) := by
  classical
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  let X : StackInGroupoids.{u} := schemeStack S
  let R : Sheaf (etaleTopology X.toSchPseudofunctor) RingCat.{u + 1} :=
    TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)
  let idObj : AlgebraicSpaceEtaleObject X.toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj S
      v := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 S))
      isEtale := (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map (𝟙 S))).1
        ((schemeYoneda_morphism_isEtale_iff S S (𝟙 S)).1 inferInstance) }
  have hidObj_app : ∀ (T : Scheme.{u}ᵒᵖ) (y : T.unop ⟶ S),
      ((idObj.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk y))).down.as = y := by
    intro T y
    exact Category.comp_id y
  let fromId (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) : V ⟶ idObj :=
    let φ : V.V ⟶ idObj.V :=
      ObjectProperty.homMk (HodgeAtoms.homOfStrongTransAlg (A := V.V) (B := idObj.V) V.v)
    EtaleSiteHom.ofComponents φ
      (fun T x => eqToIso <| ULift.ext <| Discrete.ext <| by
        exact (hidObj_app T (φ.hom.app T x)).symm)
      (fun _ _ => Discrete.hom_eq)
  have fromId_unique : ∀ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (f g : V ⟶ idObj), f = g := by
    intro V f g
    have hφ : f.φ = g.φ := by
      apply ObjectProperty.hom_ext
      ext T x
      have hf : ((V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as =
          f.φ.hom.app T x :=
        (Discrete.eq_of_hom (f.α T x).hom).trans (hidObj_app T (f.φ.hom.app T x))
      have hg : ((V.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))).down.as =
          g.φ.hom.app T x :=
        (Discrete.eq_of_hom (g.α T x).hom).trans (hidObj_app T (g.φ.hom.app T x))
      exact hf.symm.trans hg
    refine EtaleSiteHom.ext_α hφ (fun T x => ?_)
    have h1 : ∀ {a b c : X.toSchPseudofunctor.obj ⟨T⟩} (hb : b = c)
        (p : a ⟶ b) (q : a ⟶ c), HEq p q := by
      intro a b c hb p q
      subst hb
      exact heq_of_eq Discrete.hom_eq
    exact h1 (congrArg (fun m : V.V ⟶ idObj.V =>
      (idObj.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk (m.hom.app T x)))) hφ) _ _
  let t : TauCeti.SheafOfModules.LocalTrivializations.{u + 1, u + 1, u + 1} L :=
    TauCeti.SheafOfModules.LocalTrivializations.ofIsInvertible L
  let x₀ : Points idObj.V.obj := schemePoint S (IsLocalRing.closedPoint K)
  obtain ⟨Z, f, hf, y, -⟩ := etaleTopology_pointSurj_gen (t.coversTop idObj) x₀
  obtain ⟨i, ⟨a⟩⟩ := (Sieve.mem_ofObjects_iff _ f).mp hf
  obtain ⟨W, w, hw⟩ := Z.V.property.exists_etaleAtlas
  obtain ⟨yW, -⟩ := points_map_comp_etaleAtlas_surjective (𝟙 (yoneda.obj W)) (by
    refine ⟨⟨W, 𝟙 _, EtaleAtlas.of_isIso (𝟙 _)⟩, ?_⟩
    simpa using (inferInstance : AlgebraicGeometry.Surjective (𝟙 W))) w hw y
  obtain ⟨w0, -⟩ := exists_schemePoint_eq W yW
  have : Nonempty W := ⟨w0⟩
  let wAlg : AlgSpace.ofScheme.obj W ⟶ Z.V := ObjectProperty.homMk w
  have hwEt : IsEtaleSpaceHom wAlg := isEtaleSpaceHom_of_etaleAtlas wAlg hw
  have hfEt : IsEtaleSpaceHom f.φ :=
    etaleSiteHom_isEtale X (schemeStack_isDeligneMumford S) f
  let q : W ⟶ S := AlgSpace.ofScheme.preimage (wAlg ≫ f.φ)
  have hqMap : AlgSpace.ofScheme.map q = wAlg ≫ f.φ := AlgSpace.ofScheme.map_preimage _
  have : Etale q :=
    (schemeYoneda_morphism_isEtale_iff S W q).2
      (hqMap.symm ▸ isEtaleSpaceHom_comp _ _ hwEt hfEt)
  have : JacobsonSpace W := LocallyOfFiniteType.jacobsonSpace q
  have hcl : (Set.univ ∩ closedPoints W).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have h := JacobsonSpace.closure_inter_closedPoints_eq_closure (X := W)
      isOpen_univ.isLocallyClosed
    rw [hempty, closure_empty, closure_univ] at h
    exact Set.univ_nonempty.ne_empty h.symm
  obtain ⟨xcl, -, hxcl⟩ := hcl
  let r : S ⟶ W := AlgebraicGeometry.pointOfClosedPoint q xcl hxcl
  have hrq : r ≫ q = 𝟙 S := AlgebraicGeometry.pointOfClosedPoint_comp q xcl hxcl
  let sφ : idObj.V ⟶ Z.V := AlgSpace.ofScheme.map r ≫ wAlg
  have hsφ_comp : sφ ≫ f.φ = 𝟙 idObj.V := by
    calc sφ ≫ f.φ = AlgSpace.ofScheme.map r ≫ (wAlg ≫ f.φ) := Category.assoc _ _ _
      _ = AlgSpace.ofScheme.map r ≫ AlgSpace.ofScheme.map q := by rw [hqMap]
      _ = AlgSpace.ofScheme.map (r ≫ q) := (AlgSpace.ofScheme.map_comp r q).symm
      _ = AlgSpace.ofScheme.map (𝟙 S) := by rw [hrq]
      _ = 𝟙 idObj.V := AlgSpace.ofScheme.map_id S
  have hsφ_app : ∀ (T : Scheme.{u}ᵒᵖ) (x : T.unop ⟶ S),
      f.φ.hom.app T (sφ.hom.app T x) = x := by
    intro T x
    exact congrArg (fun m : idObj.V ⟶ idObj.V => m.hom.app T x) hsφ_comp
  let s : idObj ⟶ Z :=
    EtaleSiteHom.ofComponents sφ
      (fun T x =>
        eqToIso (congrArg (fun z => (idObj.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk z)))
          (hsφ_app T x).symm) ≪≫ (f.α T (sφ.hom.app T x)).symm)
      (fun _ _ => Discrete.hom_eq)
  let g : idObj ⟶ t.X i := s ≫ a
  let e : SheafOfModules.unit (R.over (t.X i)) ≅ L.over (t.X i) :=
    (TauCeti.SheafOfModules.freePUnitIsoUnit (R.over (t.X i))).symm ≪≫ t.iso i
  exact sheafOfModules_iso_unit_of_terminal_over_iso R L idObj (t.X i) fromId fromId_unique g e

/-- For any morphism `p : P ⟶ Spec K` smooth of relative dimension one over an algebraically
closed field `K`, and any morphism `z : Spec K ⟶ P`, the pulled-back relative differential
module `stackSectionCotangentModule` on `schemeStack (Spec K)` is isomorphic to the unit sheaf
of modules. -/
theorem schemeStackSectionCotangent_iso_unit_of_smooth_spec_algClosed
    (K : Type u) [Field K] [IsAlgClosed K]
    (P : Scheme.{u}) (p : P ⟶ Spec (CommRingCat.of K)) [SmoothOfRelativeDimension 1 p]
    (z : Spec (CommRingCat.of K) ⟶ P) :
    Nonempty (stackSectionCotangentModule
      (schemeStack_isDeligneMumford (Spec (CommRingCat.of K)))
      (schemeStack_isDeligneMumford P)
      (HodgeAtoms.schemeStackMap p) (HodgeAtoms.schemeStackMap z) ≅
      SheafOfModules.unit
        (TauCeti.SheafOfModules.ringCatSheaf
          (structureSheafCommRing (schemeStack (Spec (CommRingCat.of K))).toSchPseudofunctor))) := by
  let S : Scheme.{u} := Spec (CommRingCat.of K)
  let hS : IsDeligneMumford (schemeStack S) := schemeStack_isDeligneMumford S
  let hP : IsDeligneMumford (schemeStack P) := schemeStack_isDeligneMumford P
  let pS : StackInGroupoids.Hom (schemeStack P) (schemeStack S) := HodgeAtoms.schemeStackMap p
  let zS : StackInGroupoids.Hom (schemeStack S) (schemeStack P) := HodgeAtoms.schemeStackMap z
  let idPobj : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj P
      v := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 P))
      isEtale := (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map (𝟙 P))).1
        ((schemeYoneda_morphism_isEtale_iff P P (𝟙 P)).1 inferInstance) }
  let idSobj : AlgebraicSpaceEtaleObject (schemeStack S).toSchPseudofunctor :=
    { V := AlgSpace.ofScheme.obj S
      v := HodgeAtoms.Stack.ofPresheafHom (yoneda.map (𝟙 S))
      isEtale := (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map (𝟙 S))).1
        ((schemeYoneda_morphism_isEtale_iff S S (𝟙 S)).1 inferInstance) }
  let idP : SchemeChartEtaleObjectData (schemeStack P).toSchPseudofunctor :=
    { object := idPobj, U := P, chart := Iso.refl _ }
  let idS : SchemeChartEtaleObjectData (schemeStack S).toSchPseudofunctor :=
    { object := idSobj, U := S, chart := Iso.refl _ }
  have hpS_app : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (y : T.as.unop ⟶ P),
      ((pS.app T).toFunctor.obj (ULift.up (Discrete.mk y))).down.as = y ≫ p := by
    intro T y
    change (((HodgeAtoms.schemeStackMap p).app T).toFunctor.obj
      (ULift.up (Discrete.mk y))).down.as = y ≫ p
    rw [HodgeAtoms.schemeStackMap_def]
    rfl
  let sqIso :
      @Iso ((ofAlgSpace idPobj.V).toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor)
        (Pseudofunctor.StrongTrans.homCategory
          (F := (ofAlgSpace idPobj.V).toSchPseudofunctor)
          (G := (schemeStack S).toSchPseudofunctor))
        (Pseudofunctor.StrongTrans.vcomp
          (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map p).hom) idSobj.v)
        (Pseudofunctor.StrongTrans.vcomp idPobj.v pS) :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso <| ULift.ext <| Discrete.ext <| by
          let y : T.as.unop ⟶ P := x.down.as
          have hL : (((Pseudofunctor.StrongTrans.vcomp
                (HodgeAtoms.Stack.ofPresheafHom (AlgSpace.ofScheme.map p).hom) idSobj.v).app
                T).toFunctor.obj x).down.as = y ≫ p :=
            Category.comp_id (y ≫ p)
          have hR : (((Pseudofunctor.StrongTrans.vcomp idPobj.v pS).app T).toFunctor.obj x).down.as =
              y ≫ p := by
            change ((pS.app T).toFunctor.obj
              (ULift.up (Discrete.mk (y ≫ 𝟙 P)))).down.as = y ≫ p
            rw [hpS_app T (y ≫ 𝟙 P), Category.comp_id]
          exact hL.trans hR.symm)
        (fun _ => Discrete.hom_eq)))
      (fun _ => by
        apply Cat.Hom₂.ext
        ext _
        exact Discrete.hom_eq)
  let relChart : RelativeDifferentialChart (f := pS) (hX := hP) (hY := hS) :=
    { source := idP
      target := idS
      square := ⟨AlgSpace.ofScheme.map p, sqIso⟩ }
  have hMapEq : relChart.schemeMap = p := by
    apply yoneda.map_injective
    rw [relativeChartMap_yonedaMap]
    change 𝟙 (yoneda.obj P) ≫ yoneda.map p ≫ 𝟙 (yoneda.obj S) = yoneda.map p
    rw [Category.id_comp, Category.comp_id]
  have : SmoothOfRelativeDimension 1 relChart.schemeMap := hMapEq.symm ▸ inferInstance
  let Ω : DifferentialStackModules (schemeStack P) :=
    (HodgeAtoms.sheafDifferentialPair
      (inducedEtaleRingedToposMorphism pS hS hP).structureMap).1
  obtain ⟨eDiff, _⟩ :=
    etaleDifferentialPair_chartComparison_exists (f := pS) (hX := hP) (hY := hS) relChart
  have : TauCeti.SheafOfModules.IsInvertible.{u, u, u}
      (HodgeAtoms.schemeDifferentialPair relChart.schemeMap).1 :=
    HodgeAtoms.schemeDifferentialPair_isInvertible_of_smoothOfRelativeDimension_one
      relChart.schemeMap
  have hOrdInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      relChart.ordinaryModule :=
    HodgeAtoms.etaleModuleRealization_isInvertible_of_iso
      relChart.source.object.V relChart.source.U relChart.source.chart
      (HodgeAtoms.schemeDifferentialPair relChart.schemeMap).1
      (HodgeAtoms.schemeDifferentialPair_isQuasicoherent relChart.schemeMap)
  have hRelInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((relativeChartRestriction idPobj).obj Ω) :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{u + 1, u + 1, u + 1} (h := hOrdInv) eDiff.symm
  have hPullIdInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      ((Sheaf.modulePullback
        (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
        (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism idPobj.v hP hP)).obj Ω) :=
    modulePullback_isInvertible_of_relativeChartRestriction hP Ω idPobj.v idPobj.isEtale hRelInv
  have hvEq : idPobj.v = Pseudofunctor.StrongTrans.id (schemeStack P).toSchPseudofunctor := by
    have h1 : idPobj.v = HodgeAtoms.schemeStackMap (𝟙 P) := by
      rw [HodgeAtoms.schemeStackMap_def]
      rfl
    exact h1.trans schemeStackMap_id_eq
  have hPullIdInv' : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      (dmModulePullbackObj hP hP (Pseudofunctor.StrongTrans.id (schemeStack P).toSchPseudofunctor)
        Ω) := by
    rw [← hvEq]
    simpa only [dmModulePullbackObj, HodgeAtoms.dmModulePullback_def] using hPullIdInv
  have hΩInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1} Ω :=
    TauCeti.SheafOfModules.IsInvertible.of_iso.{u + 1, u + 1, u + 1} (h := hPullIdInv')
      (dmModulePullbackIdIso hP Ω).symm
  have hSecInv : TauCeti.SheafOfModules.IsInvertible.{u + 1, u + 1, u + 1}
      (stackSectionCotangentModule hS hP pS zS) := by
    rw [stackSectionCotangentModule_eq hS hP pS zS, HodgeAtoms.dmModulePullback_def]
    exact isInvertible_modulePullback (hM := hΩInv)
      (structureSheafCommRing (schemeStack P).toSchPseudofunctor)
      (structureSheafCommRing (schemeStack S).toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism zS hP hS) Ω
  exact isInvertible_iso_unit_of_spec_algClosed K (stackSectionCotangentModule hS hP pS zS)

end HodgeAtoms.Stack
