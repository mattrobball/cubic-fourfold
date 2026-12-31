module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.direct_image_evaluation_linear
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ToposPullback.RingTransport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_cotangent_simplicial_map

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

variable {C D : Type w} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
  (π : RingedToposMorphism R S)
  (M0 : SheafOfModules.{w} (ringCatSheaf S))
  {A' : Sheaf J CommRingCat.{w}} (a : A' ⟶ R)

/-- The transpose, as a morphism of sheaves of types, of a derivation into a module
direct image: the inverse image of the source ring sheaf maps to the module. -/
private noncomputable def derivationTransposeHom
    (DD : PresheafOfModulesOfCommRing.Derivation'
      (((Sheaf.moduleDirectImage π).obj M0).val) a.hom) :
    π.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶
      ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj M0) :=
  (π.geometric.adj.homEquiv _ _).symm
    (Stacks.CategoryTheory.Sheaf.unaryOpHom (fun _ x => DD.d x)
      (fun g x => (DD.d_map g x).symm))

/-- Evaluating a derivation into a direct image at a generalized point is the
transpose applied to the pulled-back section. -/
private theorem derivationTransposeHom_app_pullback
    (DD : PresheafOfModulesOfCommRing.Derivation'
      (((Sheaf.moduleDirectImage π).obj M0).val) a.hom)
    {V : C} {U : D}
    (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)) :
    (derivationTransposeHom π M0 a DD).hom.app (op U)
        (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
      evaluateDirectImageSection π.geometric p (DD.d z) := by
  let lv : ∀ {X : Sheaf J (Type w)}, X.obj.obj (op V) →
      ((presheafToSheaf J (Type w)).obj (yoneda.obj V) ⟶ X) := fun x =>
    ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  have hdbar : ∀ x, ((π.geometric.adj.homEquiv _ _
      (derivationTransposeHom π M0 a DD)).hom.app (op V)) x = DD.d x := by
    intro x
    unfold derivationTransposeHom
    rw [Equiv.apply_symm_apply]
    rfl
  have step1 : evaluateDirectImageSection π.geometric p (DD.d z) =
      ((π.geometric.L.map (lv z)) ≫
        derivationTransposeHom π M0 a DD).hom.app (op U) p := by
    have h := evaluateDirectImageSection_transpose π.geometric
      (derivationTransposeHom π M0 a DD) p z
    rw [hdbar] at h
    exact h
  have hunit2 : (sheafCompose J (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _)) =
      (π.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
        ((sheafCompose K (forget CommRingCat.{w})).obj
          ((Sheaf.ringedInverseImage π.geometric).obj R))) (𝟙 _) := by
    have h1 := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      π.geometric).homEquiv_unit R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _)
    have h1' : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _) =
        (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).unit.app R := by
      simpa using h1
    rw [h1', Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_unit_forget]
    exact (Adjunction.homEquiv_id π.geometric.adj _).symm
  have step2 : (π.geometric.L.map (lv z)).hom.app (op U) p =
      cotangentPulledBackRingSections π.geometric (𝟙 _) p z := by
    rw [← evaluateDirectImageSection_ring π.geometric (𝟙 _) p z]
    have h2 := congrArg (fun φ => φ.hom.app (op V) z) hunit2
    rw [show (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R)
          (𝟙 _)).hom.app (op V)) z =
        (((π.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
          ((sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage π.geometric).obj R)))
          (𝟙 _)).hom.app (op V)) z from h2]
    have h3 := evaluateDirectImageSection_transpose π.geometric
      (f := (𝟙 ((sheafCompose K (forget CommRingCat.{w})).obj
        ((Sheaf.ringedInverseImage π.geometric).obj R)) :
        π.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶ _)) p z
    exact h3.symm
  rw [step1]
  show (derivationTransposeHom π M0 a DD).hom.app (op U)
        (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
      (derivationTransposeHom π M0 a DD).hom.app (op U)
        ((π.geometric.L.map (lv z)).hom.app (op U) p)
  exact congrArg _ step2.symm

/-- Sections of a module sheaf over an étale object are equal when they agree on
the pullback data of a given section of the inverse-image ring sheaf. -/
theorem eq_of_forall_pullback_data {A0 : Sheaf J CommRingCat.{w}} {U : D}
    {s t : M0.val.obj (op U)}
    (x : ((Sheaf.ringedInverseImage π.geometric).obj A0).obj.obj (op U))
    (h : ∀ (U' : D) (f : U' ⟶ U) (V : C)
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U')) (z : A0.obj.obj (op V)),
      cotangentPulledBackRingSections π.geometric (𝟙 _) p z =
        ((Sheaf.ringedInverseImage π.geometric).obj A0).obj.map f.op x →
      M0.val.map f.op s = M0.val.map f.op t) : s = t := by
  obtain ⟨Sv, hS, hdata⟩ :=
    (ringedInverseImage_sections_locally_pulledBack π.geometric A0).1 U x
  have hsh : Presieve.IsSheafFor
      ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj (Sv : Presieve U) :=
    ((isSheaf_iff_isSheaf_of_type K _).1
      ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{w})).obj M0).property) Sv hS
  refine hsh.isSeparatedFor (fun V f _ => M0.val.map f.op s) s t (fun V f _ => rfl) ?_
  intro U' f hf
  obtain ⟨V, p, z, hz⟩ := hdata f hf
  exact (h U' f V p z hz).symm

/-- Two generalized points over the same object combine to a generalized point
over the binary product. -/
private theorem exists_pullback_point_prod [HasBinaryProducts C] {U' : D} {V1 V2 : C}
    (p1 : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V1))).obj.obj (op U'))
    (p2 : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V2))).obj.obj (op U')) :
    ∃ p12 : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj (V1 ⨯ V2)))).obj.obj (op U'),
      (π.geometric.L.map ((presheafToSheaf J (Type w)).map
          (yoneda.map prod.fst))).hom.app (op U') p12 = p1 ∧
        (π.geometric.L.map ((presheafToSheaf J (Type w)).map
          (yoneda.map prod.snd))).hom.app (op U') p12 = p2 := by
  letI : PreservesFiniteLimits π.geometric.L := π.geometric.preservesFiniteLimits
  let F : C ⥤ Sheaf K (Type w) :=
    yoneda ⋙ presheafToSheaf J (Type w) ⋙ π.geometric.L
  let cl : ∀ {A : Sheaf K (Type w)}, A.obj.obj (op U') →
      (((presheafToSheaf K (Type w)).obj (yoneda.obj U')) ⟶ A) := fun x =>
    ((sheafificationAdjunction K (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  let s : (F.obj V1 ⨯ F.obj V2).obj.obj (op U') :=
    yonedaEquiv (((sheafificationAdjunction K (Type w)).homEquiv _ _)
      (Limits.prod.lift (cl p1) (cl p2)))
  have hseq : yonedaEquiv.symm s =
      ((sheafificationAdjunction K (Type w)).homEquiv _ _)
        (Limits.prod.lift (cl p1) (cl p2)) :=
    Equiv.symm_apply_apply _ _
  have hs1 : (prod.fst : (F.obj V1 ⨯ F.obj V2) ⟶ F.obj V1).hom.app (op U') s = p1 := by
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_naturality_right, hseq]
    show ((sheafificationAdjunction K (Type w)).homEquiv _ _
        (Limits.prod.lift (cl p1) (cl p2))) ≫
        (sheafToPresheaf K (Type w)).map prod.fst =
      yonedaEquiv.symm p1
    rw [← Adjunction.homEquiv_naturality_right, Limits.prod.lift_fst]
    exact Equiv.apply_symm_apply _ _
  have hs2 : (prod.snd : (F.obj V1 ⨯ F.obj V2) ⟶ F.obj V2).hom.app (op U') s = p2 := by
    apply yonedaEquiv.symm.injective
    rw [← yonedaEquiv_symm_naturality_right, hseq]
    show ((sheafificationAdjunction K (Type w)).homEquiv _ _
        (Limits.prod.lift (cl p1) (cl p2))) ≫
        (sheafToPresheaf K (Type w)).map prod.snd =
      yonedaEquiv.symm p2
    rw [← Adjunction.homEquiv_naturality_right, Limits.prod.lift_snd]
    exact Equiv.apply_symm_apply _ _
  refine ⟨(asIso (prodComparison F V1 V2)).inv.hom.app (op U') s, ?_, ?_⟩
  · have hcomp : F.map prod.fst =
        (asIso (prodComparison F V1 V2)).hom ≫ prod.fst := by
      rw [asIso_hom, prodComparison_fst]
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app (op U')) hcomp)
      ((asIso (prodComparison F V1 V2)).inv.hom.app (op U') s)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at h1
    have hinv : (asIso (prodComparison F V1 V2)).hom.hom.app (op U')
        ((asIso (prodComparison F V1 V2)).inv.hom.app (op U') s) = s := by
      have hh := ConcreteCategory.congr_hom
        (congrArg (fun φ : (F.obj V1 ⨯ F.obj V2) ⟶ (F.obj V1 ⨯ F.obj V2) =>
          φ.hom.app (op U')) (asIso (prodComparison F V1 V2)).inv_hom_id) s
      simpa using hh
    rw [hinv, hs1] at h1
    exact h1
  · have hcomp : F.map prod.snd =
        (asIso (prodComparison F V1 V2)).hom ≫ prod.snd := by
      rw [asIso_hom, prodComparison_snd]
    have h1 := ConcreteCategory.congr_hom
      (congrArg (fun φ => φ.hom.app (op U')) hcomp)
      ((asIso (prodComparison F V1 V2)).inv.hom.app (op U') s)
    simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply] at h1
    have hinv : (asIso (prodComparison F V1 V2)).hom.hom.app (op U')
        ((asIso (prodComparison F V1 V2)).inv.hom.app (op U') s) = s := by
      have hh := ConcreteCategory.congr_hom
        (congrArg (fun φ : (F.obj V1 ⨯ F.obj V2) ⟶ (F.obj V1 ⨯ F.obj V2) =>
          φ.hom.app (op U')) (asIso (prodComparison F V1 V2)).inv_hom_id) s
      simpa using hh
    rw [hinv, hs2] at h1
    exact h1

/-- Pulling back along a restricted generalized point is restricting the pullback. -/
private theorem pullback_point_map {V : C} {U U' : D} (f : U' ⟶ U)
    (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections π.geometric (𝟙 _)
        ((π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.map f.op p) z =
      ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op
        (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) := by
  rw [← evaluateDirectImageSection_ring π.geometric (𝟙 _) _ z,
    ← evaluateDirectImageSection_ring π.geometric (𝟙 _) p z]
  exact evaluateDirectImageSection_point_map π.geometric _ f p _

/-- Pulling back a restricted section along a generalized point is pulling back
along the image point. -/
private theorem pullback_point_section_map {V' V : C} (v : V' ⟶ V) {U : D}
    (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V'))).obj.obj (op U))
    (p' : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
      (yoneda.obj V))).obj.obj (op U))
    (hp : (π.geometric.L.map ((presheafToSheaf J (Type w)).map
      (yoneda.map v))).hom.app (op U) p = p') (z : R.obj.obj (op V)) :
    cotangentPulledBackRingSections π.geometric (𝟙 _) p (R.obj.map v.op z) =
      cotangentPulledBackRingSections π.geometric (𝟙 _) p' z := by
  have step_a : cotangentPulledBackRingSections π.geometric (𝟙 _) p (R.obj.map v.op z) =
      evaluateDirectImageSection π.geometric p
        (((Sheaf.ringedDirectImage π.geometric).obj
          ((Sheaf.ringedInverseImage π.geometric).obj R)).obj.map v.op
          (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            π.geometric).homEquiv R _ (𝟙 _)).hom.app (op V) z)) := by
    have hnat := ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R)
      (𝟙 _)).hom.naturality_apply v.op z
    rw [← evaluateDirectImageSection_ring π.geometric (𝟙 _) p (R.obj.map v.op z), hnat]
    rfl
  have step_b : evaluateDirectImageSection π.geometric p
        (((Sheaf.ringedDirectImage π.geometric).obj
          ((Sheaf.ringedInverseImage π.geometric).obj R)).obj.map v.op
          (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
            π.geometric).homEquiv R _ (𝟙 _)).hom.app (op V) z)) =
      evaluateDirectImageSection π.geometric p'
        (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R _ (𝟙 _)).hom.app (op V) z) := by
    have h := evaluateDirectImageSection_section_map π.geometric _ v p
      (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
        π.geometric).homEquiv R _ (𝟙 _)).hom.app (op V) z)
    rw [hp] at h
    exact h
  exact step_a.trans (step_b.trans (evaluateDirectImageSection_ring π.geometric (𝟙 _) p' z))

/-- A derivation into a module direct image transposes to a derivation into the
restricted module over the inverse-image derivation datum. -/
theorem exists_derivation_restrictScalars_of_derivation_directImage
    [HasBinaryProducts C]
    (DD : PresheafOfModulesOfCommRing.Derivation'
      (((Sheaf.moduleDirectImage π).obj M0).val) a.hom) :
    ∃ Der : PresheafOfModulesOfCommRing.Derivation'
        (M := ((SheafOfModules.restrictScalars ((sheafCompose K (forget₂ CommRingCat.{w} RingCat.{w})).map π.structureMap)).obj M0).val)
        ((Sheaf.ringedInverseImage π.geometric).map a).hom,
      ∀ {V : C} {U : D}
        (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        Der.d (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
          evaluateDirectImageSection π.geometric p (DD.d z) := by
  let Φ := derivationTransposeHom π M0 a DD
  have hΦ : ∀ {V : C} {U : D}
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      Φ.hom.app (op U) (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
        evaluateDirectImageSection π.geometric p (DD.d z) :=
    fun p z => derivationTransposeHom_app_pullback π M0 a DD p z
  refine ⟨{ d := fun {X} => AddMonoidHom.mk' (fun x => Φ.hom.app X x) (by
        intro x y
        apply eq_of_forall_pullback_data π M0 x
        intro U' f V1 p1 z1 hz1
        apply eq_of_forall_pullback_data π M0
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op y)
        intro U'' g V2 p2 z2 hz2
        obtain ⟨p12, hp1, hp2⟩ := exists_pullback_point_prod π
          ((π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
            (yoneda.obj V1))).obj.map g.op p1) p2
        have hr1 : cotangentPulledBackRingSections π.geometric (𝟙 _)
            ((π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
              (yoneda.obj V1))).obj.map g.op p1) z1 =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op x := by
          rw [pullback_point_map, hz1]
          simp only [← Functor.map_comp_apply, CategoryTheory.op_comp]
        have hrw1 : cotangentPulledBackRingSections π.geometric (𝟙 _) p12
            (R.obj.map prod.fst.op z1) =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op x := by
          rw [pullback_point_section_map π prod.fst p12 _ hp1 z1, hr1]
        have hrw2 : cotangentPulledBackRingSections π.geometric (𝟙 _) p12
            (R.obj.map prod.snd.op z2) =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op y := by
          rw [pullback_point_section_map π prod.snd p12 _ hp2 z2, hz2]
          simp only [← Functor.map_comp_apply, CategoryTheory.op_comp]
        have step1 : M0.val.map g.op (M0.val.map f.op (Φ.hom.app _ (x + y))) =
            Φ.hom.app _
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op (x + y)) := by
          have hcomp := Functor.map_comp_apply
            (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
            (Φ.hom.app _ (x + y))
          have hnat := (Φ.hom.naturality_apply (g ≫ f).op (x + y)).symm
          rw [CategoryTheory.op_comp] at hnat
          exact hcomp.symm.trans hnat
        have step2 : Φ.hom.app _
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op (x + y)) =
            Φ.hom.app _ (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
              (R.obj.map prod.fst.op z1 + R.obj.map prod.snd.op z2)) := by
          congr 1
          rw [map_add, ← hrw1, ← hrw2, ← map_add]
        have step3 : Φ.hom.app _ (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
              (R.obj.map prod.fst.op z1 + R.obj.map prod.snd.op z2)) =
            evaluateDirectImageSection π.geometric p12
              (DD.d (R.obj.map prod.fst.op z1 + R.obj.map prod.snd.op z2)) :=
          hΦ _ _
        let e1 : M0.val.obj (op U'') :=
          evaluateDirectImageSection π.geometric p12 (DD.d (R.obj.map prod.fst.op z1))
        let e2 : M0.val.obj (op U'') :=
          evaluateDirectImageSection π.geometric p12 (DD.d (R.obj.map prod.snd.op z2))
        let f1 : M0.val.obj (op U'') := Φ.hom.app _
          (cotangentPulledBackRingSections π.geometric (𝟙 _) p12 (R.obj.map prod.fst.op z1))
        let f2 : M0.val.obj (op U'') := Φ.hom.app _
          (cotangentPulledBackRingSections π.geometric (𝟙 _) p12 (R.obj.map prod.snd.op z2))
        let g1 : M0.val.obj (op U'') := Φ.hom.app _
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op x)
        let g2 : M0.val.obj (op U'') := Φ.hom.app _
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op y)
        have step4 : evaluateDirectImageSection π.geometric p12
              (DD.d (R.obj.map prod.fst.op z1 + R.obj.map prod.snd.op z2)) =
            e1 + e2 := by
          rw [map_add DD.d]
          exact (evaluateDirectImageSection_linear π M0 p12).1 _ _
        have step5 : e1 + e2 = f1 + f2 := by
          dsimp only [e1, e2, f1, f2]
          rw [← hΦ, ← hΦ]
        have step6 : f1 + f2 = g1 + g2 := by
          dsimp only [f1, f2, g1, g2]
          rw [hrw1, hrw2]
        let hx : M0.val.obj _ := Φ.hom.app _ x
        let hy : M0.val.obj _ := Φ.hom.app _ y
        have step7 : g1 + g2 =
            M0.val.map g.op (M0.val.map f.op (hx + hy)) := by
          dsimp only [g1, g2, hx, hy]
          rw [CategoryTheory.op_comp]
          have hnx : Φ.hom.app (op U'')
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (f.op ≫ g.op) x) =
              M0.val.map (f.op ≫ g.op) (Φ.hom.app _ x) :=
            Φ.hom.naturality_apply (f.op ≫ g.op) x
          have hny : Φ.hom.app (op U'')
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (f.op ≫ g.op) y) =
              M0.val.map (f.op ≫ g.op) (Φ.hom.app _ y) :=
            Φ.hom.naturality_apply (f.op ≫ g.op) y
          rw [hnx, hny]
          have hdist1 : (M0.val.map f.op) (hx + hy) =
              ((M0.val.map f.op) hx : M0.val.obj (op U')) +
                ((M0.val.map f.op) hy : M0.val.obj (op U')) :=
            map_add _ _ _
          have hdist2 : (M0.val.map g.op)
                ((M0.val.map f.op) hx + (M0.val.map f.op) hy) =
              ((M0.val.map g.op) ((M0.val.map f.op) hx) : M0.val.obj (op U'')) +
                ((M0.val.map g.op) ((M0.val.map f.op) hy) : M0.val.obj (op U'')) :=
            map_add _ _ _
          show _ = M0.val.map g.op (M0.val.map f.op (hx + hy))
          rw [hdist1, hdist2]
          have hcx := Functor.map_comp_apply
            (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
            (Φ.hom.app _ x)
          have hcy := Functor.map_comp_apply
            (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
            (Φ.hom.app _ y)
          exact (congrArg₂ (@HAdd.hAdd (M0.val.obj (op U'')) (M0.val.obj (op U'')) (M0.val.obj (op U'')) _) hcx.symm hcy.symm).symm
        exact step1.trans (step2.trans (step3.trans (step4.trans
          (step5.trans (step6.trans step7))))))
            d_mul := (by
        intro X a b
        apply eq_of_forall_pullback_data π M0 a
        intro U' f V1 p1 z1 hz1
        apply eq_of_forall_pullback_data π M0
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)
        intro U'' g V2 p2 z2 hz2
        obtain ⟨p12, hp1, hp2⟩ := exists_pullback_point_prod π
          ((π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
            (yoneda.obj V1))).obj.map g.op p1) p2
        have hr1 : cotangentPulledBackRingSections π.geometric (𝟙 _)
            ((π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
              (yoneda.obj V1))).obj.map g.op p1) z1 =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op a := by
          rw [pullback_point_map, hz1]
          simp only [← Functor.map_comp_apply, CategoryTheory.op_comp]
        have hrw1 : cotangentPulledBackRingSections π.geometric (𝟙 _) p12
            (R.obj.map prod.fst.op z1) =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op a := by
          rw [pullback_point_section_map π prod.fst p12 _ hp1 z1, hr1]
        have hrw2 : cotangentPulledBackRingSections π.geometric (𝟙 _) p12
            (R.obj.map prod.snd.op z2) =
            ((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op b := by
          rw [pullback_point_section_map π prod.snd p12 _ hp2 z2, hz2]
          simp only [← Functor.map_comp_apply, CategoryTheory.op_comp]
        have hstruct : ∀ z : R.obj.obj (op (V1 ⨯ V2)),
            π.structureMap.hom.app (op U'')
              (cotangentPulledBackRingSections π.geometric (𝟙 _) p12 z) =
            cotangentPulledBackRingSections π.geometric π.structureMap p12 z := by
          intro z
          have hsq := cotangentPulledBackRingSections_square π.geometric (𝟙 R)
            π.structureMap (𝟙 ((Sheaf.ringedInverseImage π.geometric).obj R))
            π.structureMap (by simp) p12
          have h := DFunLike.congr_fun hsq z
          simpa using h
        let e1 : M0.val.obj (op U'') :=
          evaluateDirectImageSection π.geometric p12 (DD.d (R.obj.map prod.fst.op z1))
        let e2 : M0.val.obj (op U'') :=
          evaluateDirectImageSection π.geometric p12 (DD.d (R.obj.map prod.snd.op z2))
        let f1 : M0.val.obj (op U'') := Φ.hom.app _
          (cotangentPulledBackRingSections π.geometric (𝟙 _) p12 (R.obj.map prod.fst.op z1))
        let f2 : M0.val.obj (op U'') := Φ.hom.app _
          (cotangentPulledBackRingSections π.geometric (𝟙 _) p12 (R.obj.map prod.snd.op z2))
        let ga : M0.val.obj (op U'') := Φ.hom.app _
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op a)
        let gb : M0.val.obj (op U'') := Φ.hom.app _
          (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op b)
        have step1 : M0.val.map g.op (M0.val.map f.op (Φ.hom.app _ (a * b))) =
            Φ.hom.app _
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op (a * b)) := by
          have hcomp := Functor.map_comp_apply
            (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
              sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
            (Φ.hom.app _ (a * b))
          have hnat := (Φ.hom.naturality_apply (g ≫ f).op (a * b)).symm
          rw [CategoryTheory.op_comp] at hnat
          exact hcomp.symm.trans hnat
        have step2 : Φ.hom.app _
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op (a * b)) =
            Φ.hom.app _ (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
              (R.obj.map prod.fst.op z1 * R.obj.map prod.snd.op z2)) := by
          congr 1
          rw [map_mul, ← hrw1, ← hrw2, ← map_mul]
        have step3 : Φ.hom.app _ (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
              (R.obj.map prod.fst.op z1 * R.obj.map prod.snd.op z2)) =
            evaluateDirectImageSection π.geometric p12
              (DD.d (R.obj.map prod.fst.op z1 * R.obj.map prod.snd.op z2)) :=
          hΦ _ _
        have step4 : evaluateDirectImageSection π.geometric p12
              (DD.d (R.obj.map prod.fst.op z1 * R.obj.map prod.snd.op z2)) =
            (cotangentPulledBackRingSections π.geometric π.structureMap p12
                (R.obj.map prod.fst.op z1)) • e2 +
              (cotangentPulledBackRingSections π.geometric π.structureMap p12
                (R.obj.map prod.snd.op z2)) • e1 := by
          rw [DD.d_mul]
          obtain ⟨hadd, hsmul⟩ := evaluateDirectImageSection_linear π M0 p12
          dsimp only [] at hadd hsmul
          rw [hadd, hsmul, hsmul]
        have step5 : (cotangentPulledBackRingSections π.geometric π.structureMap p12
                (R.obj.map prod.fst.op z1)) • e2 +
              (cotangentPulledBackRingSections π.geometric π.structureMap p12
                (R.obj.map prod.snd.op z2)) • e1 =
            (π.structureMap.hom.app (op U'')
                (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
                  (R.obj.map prod.fst.op z1))) • f2 +
              (π.structureMap.hom.app (op U'')
                (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
                  (R.obj.map prod.snd.op z2))) • f1 := by
          dsimp only [e1, e2, f1, f2]
          rw [hstruct, hstruct, ← hΦ, ← hΦ]
        have step6 : (π.structureMap.hom.app (op U'')
                (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
                  (R.obj.map prod.fst.op z1))) • f2 +
              (π.structureMap.hom.app (op U'')
                (cotangentPulledBackRingSections π.geometric (𝟙 _) p12
                  (R.obj.map prod.snd.op z2))) • f1 =
            (π.structureMap.hom.app (op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                  (g ≫ f).op a)) • gb +
              (π.structureMap.hom.app (op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                  (g ≫ f).op b)) • ga := by
          dsimp only [f1, f2, ga, gb]
          rw [hrw1, hrw2]
        let ha : ((SheafOfModules.restrictScalars ((sheafCompose K (forget₂ CommRingCat.{w} RingCat.{w})).map π.structureMap)).obj M0).val.obj _ := Φ.hom.app _ a
        let hb : ((SheafOfModules.restrictScalars ((sheafCompose K (forget₂ CommRingCat.{w} RingCat.{w})).map π.structureMap)).obj M0).val.obj _ := Φ.hom.app _ b
        have step7 : (π.structureMap.hom.app (op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                  (g ≫ f).op a)) • gb +
              (π.structureMap.hom.app (op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                  (g ≫ f).op b)) • ga =
            M0.val.map g.op (M0.val.map f.op (a • hb + b • ha)) := by
          have hna : Φ.hom.app (op U'')
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op a) =
              M0.val.map g.op (M0.val.map f.op ha) := by
            have h1 := Φ.hom.naturality_apply (g ≫ f).op a
            have h2 := Functor.map_comp_apply
              (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
              (Φ.hom.app (Opposite.op (Opposite.unop X)) a)
            rw [CategoryTheory.op_comp] at h1
            exact h1.trans h2
          have hnb : Φ.hom.app (op U'')
              (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map
                (g ≫ f).op b) =
              M0.val.map g.op (M0.val.map f.op hb) := by
            have h1 := Φ.hom.naturality_apply (g ≫ f).op b
            have h2 := Functor.map_comp_apply
              (((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
                sheafCompose K (forget AddCommGrpCat.{w})).obj M0).obj) f.op g.op
              (Φ.hom.app (Opposite.op (Opposite.unop X)) b)
            rw [CategoryTheory.op_comp] at h1
            exact h1.trans h2
          have e1 : M0.val.map f.op (a • hb) =
              (π.structureMap.hom.app (Opposite.op U')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a)) •
                (M0.val.map f.op hb) := by
            let hb' : M0.val.obj (Opposite.op (Opposite.unop X)) := hb
            have h := M0.val.map_smul f.op (π.structureMap.hom.app X a) hb'
            rw [π.structureMap.hom.naturality_apply f.op a]
            exact h
          have e2 : M0.val.map f.op (b • ha) =
              (π.structureMap.hom.app (Opposite.op U')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)) •
                (M0.val.map f.op ha) := by
            let ha' : M0.val.obj (Opposite.op (Opposite.unop X)) := ha
            have h := M0.val.map_smul f.op (π.structureMap.hom.app X b) ha'
            rw [π.structureMap.hom.naturality_apply f.op b]
            exact h
          have hscala : π.structureMap.hom.app (Opposite.op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op a) =
              (ringCatSheaf S).obj.map g.op
                (π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a)) :=
            (π.structureMap.hom.naturality_apply (g ≫ f).op a).trans
              ((Functor.map_comp_apply _ _ _ _).trans (congrArg _
                (π.structureMap.hom.naturality_apply f.op a).symm))
          have hscalb : π.structureMap.hom.app (Opposite.op U'')
                (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map (g ≫ f).op b) =
              (ringCatSheaf S).obj.map g.op
                (π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)) :=
            (π.structureMap.hom.naturality_apply (g ≫ f).op b).trans
              ((Functor.map_comp_apply _ _ _ _).trans (congrArg _
                (π.structureMap.hom.naturality_apply f.op b).symm))
          have hadd1 : M0.val.map f.op (a • hb + b • ha) =
              M0.val.map f.op (a • hb) + M0.val.map f.op (b • ha) :=
            map_add _ _ _
          have hadd2 : M0.val.map g.op
                ((π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a)) •
                  (M0.val.map f.op hb) +
                (π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)) •
                  (M0.val.map f.op ha)) =
              M0.val.map g.op
                ((π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a)) •
                  (M0.val.map f.op hb)) +
                M0.val.map g.op
                ((π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)) •
                  (M0.val.map f.op ha)) :=
            map_add _ _ _
          have es1 : M0.val.map g.op
                ((π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a)) •
                  (M0.val.map f.op hb)) =
              ((ringCatSheaf S).obj.map g.op
                (π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op a))) •
                (M0.val.map g.op (M0.val.map f.op hb)) :=
            M0.val.map_smul g.op _ _
          have es2 : M0.val.map g.op
                ((π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b)) •
                  (M0.val.map f.op ha)) =
              ((ringCatSheaf S).obj.map g.op
                (π.structureMap.hom.app (Opposite.op U')
                  (((Sheaf.ringedInverseImage π.geometric).obj R).obj.map f.op b))) •
                (M0.val.map g.op (M0.val.map f.op ha)) :=
            M0.val.map_smul g.op _ _
          dsimp only [ga, gb]
          simp only [hna, hnb, hadd1, hadd2, e1, e2, es1, es2, hscala, hscalb]
          rfl
        exact step1.trans (step2.trans (step3.trans (step4.trans
          (step5.trans (step6.trans step7))))))
            d_map := by
              intro X Y f x
              exact Φ.hom.naturality_apply f x
            d_app := by
              intro X b
              apply eq_of_forall_pullback_data π M0 b
              intro U' f V p z hz
              have hn1 := Φ.hom.naturality_apply f.op
                (((Sheaf.ringedInverseImage π.geometric).map a).hom.app X b)
              have hn2 := ((Sheaf.ringedInverseImage π.geometric).map a).hom.naturality_apply
                f.op b
              have hnat : M0.val.map f.op
                    (Φ.hom.app X
                      (((Sheaf.ringedInverseImage π.geometric).map a).hom.app X b)) =
                  Φ.hom.app _
                    (((Sheaf.ringedInverseImage π.geometric).map a).hom.app _
                      ((((Sheaf.ringedInverseImage π.geometric).obj A').obj.map f.op) b)) :=
                hn1.symm.trans
                  (congrArg (fun s => Φ.hom.app (Opposite.op U') s) hn2).symm
              have hsq : (((Sheaf.ringedInverseImage π.geometric).map a).hom.app _
                    (cotangentPulledBackRingSections π.geometric (𝟙 _) p z)) =
                  cotangentPulledBackRingSections π.geometric (𝟙 _) p
                    (a.hom.app (Opposite.op V) z) := by
                have h := cotangentPulledBackRingSections_square π.geometric a
                  ((Sheaf.ringedInverseImage π.geometric).map a) (𝟙 _) (𝟙 _)
                  (by simp) p
                have h2 := DFunLike.congr_fun h z
                simpa using h2
              have hzero : (evaluateDirectImageSection π.geometric p
                    (DD.d (a.hom.app (Opposite.op V) z)) : M0.val.obj (Opposite.op U')) =
                  (0 : M0.val.obj (Opposite.op U')) := by
                rw [DD.d_app z]
                have h := (evaluateDirectImageSection_linear π M0 p).1 0 0
                rw [add_zero] at h
                exact (add_eq_left (M := M0.val.obj (Opposite.op U'))).mp h.symm
              have key : M0.val.map f.op
                    (Φ.hom.app X
                      (((Sheaf.ringedInverseImage π.geometric).map a).hom.app X b)) =
                  0 := by
                have step1 : M0.val.map f.op
                      (Φ.hom.app X
                        (((Sheaf.ringedInverseImage π.geometric).map a).hom.app X b)) =
                    Φ.hom.app _
                      (((Sheaf.ringedInverseImage π.geometric).map a).hom.app _
                        (cotangentPulledBackRingSections π.geometric (𝟙 _) p z)) := by
                  rw [hnat, ← hz]
                have step2 : Φ.hom.app _
                      (((Sheaf.ringedInverseImage π.geometric).map a).hom.app _
                        (cotangentPulledBackRingSections π.geometric (𝟙 _) p z)) =
                    Φ.hom.app _
                      (cotangentPulledBackRingSections π.geometric (𝟙 _) p
                        (a.hom.app (Opposite.op V) z)) := congrArg _ hsq
                have step3 : Φ.hom.app _
                      (cotangentPulledBackRingSections π.geometric (𝟙 _) p
                        (a.hom.app (Opposite.op V) z)) =
                    evaluateDirectImageSection π.geometric p
                      (DD.d (a.hom.app (Opposite.op V) z)) := hΦ _ _
                exact (step1.trans (step2.trans step3)).trans hzero
              exact key.trans (map_zero _).symm }, ?_⟩
  intro V U p z
  exact hΦ p z

/-- A derivation into the restricted module over the inverse-image ring morphism
transposes to a derivation into the module direct image, whose evaluation at a
generalized point is the original derivation on the pulled-back section. -/
theorem exists_derivation_directImage_of_derivation_restrictScalars
    (Der : PresheafOfModulesOfCommRing.Derivation'
      (M := ((SheafOfModules.restrictScalars
        ((sheafCompose K (forget₂ CommRingCat.{w} RingCat.{w})).map
          π.structureMap)).obj M0).val)
        ((Sheaf.ringedInverseImage π.geometric).map a).hom) :
    ∃ DD : PresheafOfModulesOfCommRing.Derivation'
        (((Sheaf.moduleDirectImage π).obj M0).val) a.hom,
      ∀ {V : C} {U : D}
        (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        evaluateDirectImageSection π.geometric p (DD.d z) =
          Der.d (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) := by
  let ψ : π.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶
        ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
          sheafCompose K (forget AddCommGrpCat.{w})).obj M0) :=
    Stacks.CategoryTheory.Sheaf.unaryOpHom (fun _ x => Der.d x)
      (fun g x => (Der.d_map g x).symm)
  let lv : ∀ {Y : C} {X : Sheaf J (Type w)}, X.obj.obj (op Y) →
      ((presheafToSheaf J (Type w)).obj (yoneda.obj Y) ⟶ X) := fun x =>
    ((sheafificationAdjunction J (Type w)).homEquiv _ _).symm (yonedaEquiv.symm x)
  have hunit2 : (sheafCompose J (forget CommRingCat.{w})).map
        ((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _)) =
      (π.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
        ((sheafCompose K (forget CommRingCat.{w})).obj
          ((Sheaf.ringedInverseImage π.geometric).obj R))) (𝟙 _) := by
    have h1 := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
      π.geometric).homEquiv_unit R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _)
    have h1' : (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R) (𝟙 _) =
        (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).unit.app R := by
      simpa using h1
    rw [h1', Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction_unit_forget]
    exact (Adjunction.homEquiv_id π.geometric.adj _).symm
  have step2 : ∀ {V : C} {U : D}
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (π.geometric.L.map (lv z)).hom.app (op U) p =
        cotangentPulledBackRingSections π.geometric (𝟙 _) p z := by
    intro V U p z
    rw [← evaluateDirectImageSection_ring π.geometric (𝟙 _) p z]
    have h2 := congrArg (fun φ => φ.hom.app (op V) z) hunit2
    rw [show (((Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction
          π.geometric).homEquiv R ((Sheaf.ringedInverseImage π.geometric).obj R)
          (𝟙 _)).hom.app (op V)) z =
        (((π.geometric.adj.homEquiv ((sheafCompose J (forget CommRingCat.{w})).obj R)
          ((sheafCompose K (forget CommRingCat.{w})).obj
            ((Sheaf.ringedInverseImage π.geometric).obj R)))
          (𝟙 _)).hom.app (op V)) z from h2]
    have h3 := evaluateDirectImageSection_transpose π.geometric
      (f := (𝟙 ((sheafCompose K (forget CommRingCat.{w})).obj
        ((Sheaf.ringedInverseImage π.geometric).obj R)) :
        π.geometric.L.obj ((sheafCompose J (forget CommRingCat.{w})).obj R) ⟶ _)) p z
    exact h3.symm
  have heval : ∀ {V : C} {U : D}
      (p : (π.geometric.L.obj ((presheafToSheaf J (Type w)).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      evaluateDirectImageSection π.geometric p
          (((π.geometric.adj.homEquiv _ _ ψ).hom.app (Opposite.op V)) z) =
        Der.d (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) := by
    intro V U p z
    rw [evaluateDirectImageSection_transpose π.geometric ψ p z]
    show ψ.hom.app (Opposite.op U)
        ((π.geometric.L.map (lv z)).hom.app (Opposite.op U) p) =
      Der.d (cotangentPulledBackRingSections π.geometric (𝟙 _) p z)
    exact congrArg (ψ.hom.app (Opposite.op U)) (step2 p z)
  refine ⟨{ d := fun {X} => AddMonoidHom.mk' (fun z => ((π.geometric.adj.homEquiv _ _ ψ).hom.app X z)) ?_, d_mul := ?_, d_map := ?_, d_app := ?_ }, ?_⟩
  · intro x y
    refine evaluateDirectImageSection_ext π.geometric ?_
    intro U p
    obtain ⟨hadd, -⟩ := evaluateDirectImageSection_linear π M0 p
    dsimp only
    rw [heval p (x + y),
      map_add (cotangentPulledBackRingSections π.geometric (𝟙 _) p) x y]
    exact ((map_add Der.d _ _).trans
      (congrArg₂ _ (heval p x).symm (heval p y).symm)).trans (hadd _ _).symm
  · intro X x y
    refine evaluateDirectImageSection_ext π.geometric ?_
    intro U p
    obtain ⟨hadd, hsmul⟩ := evaluateDirectImageSection_linear π M0 p
    dsimp only [] at hadd hsmul
    have hstruct : ∀ z : R.obj.obj (Opposite.op _),
        π.structureMap.hom.app (Opposite.op U)
            (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
          cotangentPulledBackRingSections π.geometric π.structureMap p z := by
      intro z
      have hsq0 := cotangentPulledBackRingSections_square π.geometric (𝟙 R)
        π.structureMap (𝟙 ((Sheaf.ringedInverseImage π.geometric).obj R))
        π.structureMap (by simp) p
      have h := DFunLike.congr_fun hsq0 z
      simpa using h
    exact (heval p (x * y)).trans
      (((congrArg Der.d (map_mul _ x y)).trans (Der.d_mul _ _)).trans
        ((congrArg₂ _ (congrArg₂ _ (hstruct x) (heval p y).symm)
          (congrArg₂ _ (hstruct y) (heval p x).symm)).trans
          ((congrArg₂ _ (hsmul _ _).symm (hsmul _ _).symm).trans (hadd _ _).symm)))
  · intro X Y f z
    refine evaluateDirectImageSection_ext π.geometric ?_
    intro U p
    exact (heval p (R.obj.map f z)).trans
      ((congrArg Der.d (pullback_point_section_map π f.unop p _ rfl z)).trans
        ((heval _ z).symm.trans
          (evaluateDirectImageSection_section_map π.geometric _ f.unop p _).symm))
  · intro X z
    refine evaluateDirectImageSection_ext π.geometric ?_
    intro U p
    have hsq : (((Sheaf.ringedInverseImage π.geometric).map a).hom.app (Opposite.op U))
          (cotangentPulledBackRingSections π.geometric (𝟙 _) p z) =
        cotangentPulledBackRingSections π.geometric (𝟙 _) p (a.hom.app X z) := by
      have h := cotangentPulledBackRingSections_square π.geometric a
        ((Sheaf.ringedInverseImage π.geometric).map a) (𝟙 _) (𝟙 _) (by simp) p
      have h2 := DFunLike.congr_fun h z
      simpa using h2
    have hzero : (evaluateDirectImageSection π.geometric p
          (0 : ((Sheaf.moduleDirectImage π).obj M0).val.obj
            (Opposite.op (Opposite.unop X))) : M0.val.obj (Opposite.op U)) =
        (0 : M0.val.obj (Opposite.op U)) := by
      have h := (evaluateDirectImageSection_linear π M0 p).1 0 0
      rw [add_zero] at h
      exact (add_eq_left (M := M0.val.obj (Opposite.op U))).mp h.symm
    exact (heval p (a.hom.app X z)).trans
      ((congrArg Der.d hsq.symm).trans ((Der.d_app _).trans hzero.symm))
  · intro V U p z
    exact heval p z

end HodgeAtoms.Stack
