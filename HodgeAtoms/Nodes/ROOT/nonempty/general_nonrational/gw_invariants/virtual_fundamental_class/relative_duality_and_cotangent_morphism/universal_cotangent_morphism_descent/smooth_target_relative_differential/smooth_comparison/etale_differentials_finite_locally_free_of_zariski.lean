module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import TauCeti.AlgebraicGeometry.Modules.Differentials.LocallyFree
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_derivations
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_slice_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_affine_decomp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_section_cancellation_public.isRepresentableEtale_of_presheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import Mathlib.RingTheory.RingHom.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import Oka.Algebra.Category.ModuleCat.Sheaf.Free

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped TensorProduct Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack.EtaleDiffLF

universe u

section VanishingAndLocalFree

private lemma unit_app_eq_toSheafify (X : StackInGroupoids.{u}) :
    (sheafificationAdjunction (etaleTopology X.toSchPseudofunctor) CommRingCat.{u + 1}).unit.app
      (structurePresheaf X.toSchPseudofunctor) =
      toSheafify (etaleTopology X.toSchPseudofunctor) (structurePresheaf X.toSchPseudofunctor) := rfl


private lemma adj_unit_comp_symm {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {X : C} {Y : D} (g : X ⟶ R.obj Y) :
    adj.unit.app X ≫ R.map ((adj.homEquiv X Y).symm g) = g :=
  (adj.homEquiv_unit X Y ((adj.homEquiv X Y).symm g)).symm.trans (Equiv.apply_symm_apply _ _)

private lemma inducedEtale_unit_comp_structureMap {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let gm := inducedEtaleGeometricMorphism g hX hX'
    let R_X := structureSheafCommRing X.toSchPseudofunctor
    let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm
    adj.unit.app R_X ≫ (Sheaf.ringedDirectImage gm).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap =
      structureSheafRingMap g hX hX' :=
  adj_unit_comp_symm
    (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction (inducedEtaleGeometricMorphism g hX hX'))
    (structureSheafRingMap g hX hX')

/-- The structure map transposes to the structure-sheaf map under the ringed adjunction. -/
lemma inducedEtale_unit_comp_structureMap_public {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') :
    let gm := inducedEtaleGeometricMorphism g hX hX'
    let R_X := structureSheafCommRing X.toSchPseudofunctor
    let adj := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction gm
    adj.unit.app R_X ≫ (Sheaf.ringedDirectImage gm).map
      (inducedEtaleRingedToposMorphism g hX hX').structureMap =
      structureSheafRingMap g hX hX' :=
  inducedEtale_unit_comp_structureMap g hX hX'

/-- Abstract dual-basis criterion for finite free generating sections on a sheaf of modules:
given `n` sections `s_sec` and `n` functionals `Φ_k : M ⟶ unit R` with Kronecker-delta pairing
and `∑ k, Φ_k ≫ unitHomEquiv.symm (s_sec k) = 𝟙 M`, `M` admits a finite free `GeneratingSections`. -/
private lemma generatingSections_of_dual_basis {C : Type*} [Category C] {J : GrothendieckTopology C}
    [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J RingCat.{u + 1}} (M : SheafOfModules.{u + 1} R) (n : ℕ)
    (Φ_k : Fin n → (M ⟶ SheafOfModules.unit R))
    (s_sec : Fin n → M.sections)
    (hδ : ∀ (k j : Fin n) (T : Cᵒᵖ),
      ((Φ_k k).val.app T).hom ((s_sec j).val T) = if k = j then (1 : R.obj.obj T) else 0)
    (hId : (∑ k : Fin n, Φ_k k ≫ M.unitHomEquiv.symm (s_sec k)) = 𝟙 M) :
    ∃ G : M.GeneratingSections, IsIso G.π ∧ Finite G.I := by
  let I := ULift.{u + 1} (Fin n)
  let s_u : I → M.sections := fun k => s_sec k.down
  let Ψ : SheafOfModules.free (R := R) I ⟶ M := M.freeHomEquiv.symm s_u
  let Φ : M ⟶ SheafOfModules.free (R := R) I :=
    ∑ k : I, Φ_k k.down ≫ SheafOfModules.ιFree k
  have hΨΦ : Ψ ≫ Φ = 𝟙 (SheafOfModules.free (R := R) I) := by
    refine Limits.Cofan.IsColimit.hom_ext (SheafOfModules.isColimitFreeCofan (R := R) I) _ _
      fun j => ?_
    change SheafOfModules.ιFree (R := R) j ≫ (Ψ ≫ Φ) =
      SheafOfModules.ιFree (R := R) j ≫ 𝟙 (SheafOfModules.free (R := R) I)
    rw [Category.comp_id, ← Category.assoc, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply]
    simp only [Ψ, Equiv.apply_symm_apply, Φ, Preadditive.comp_sum, ← Category.assoc]
    rw [Finset.sum_eq_single j]
    · have hid : M.unitHomEquiv.symm (s_u j) ≫ Φ_k j.down = 𝟙 (SheafOfModules.unit R) := by
        apply (SheafOfModules.unit R).unitHomEquiv.injective
        rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
        ext T
        change ((Φ_k j.down).val.app T).hom ((s_sec j.down).val T) = (1 : R.obj.obj T)
        simpa using hδ j.down j.down T
      rw [hid, Category.id_comp]
    · intro k _ hkj
      have hne : k.down ≠ j.down := fun h => hkj (ULift.ext h)
      have hzero : M.unitHomEquiv.symm (s_u j) ≫ Φ_k k.down = 0 := by
        apply (SheafOfModules.unit R).unitHomEquiv.injective
        rw [SheafOfModules.unitHomEquiv_comp_apply, Equiv.apply_symm_apply]
        ext T
        change ((Φ_k k.down).val.app T).hom ((s_sec j.down).val T) = (0 : R.obj.obj T)
        simpa [hne] using hδ k.down j.down T
      rw [hzero, Limits.zero_comp]
    · intro hj; exact (hj (Finset.mem_univ j)).elim
  have hΦΨ : Φ ≫ Ψ = 𝟙 M := by
    have hcomp_sum : Φ ≫ Ψ = ∑ k : I, Φ_k k.down ≫ M.unitHomEquiv.symm (s_u k) := by
      dsimp only [Φ]
      rw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Category.assoc, ← SheafOfModules.unitHomEquiv_symm_freeHomEquiv_apply,
        Equiv.apply_symm_apply]
    rw [hcomp_sum]
    exact (Fintype.sum_equiv Equiv.ulift _ _ fun _ => rfl).trans hId
  have hIsIso : IsIso Ψ := ⟨⟨Φ, hΨΦ, hΦΨ⟩⟩
  have hEpi : Epi Ψ := inferInstance
  exact ⟨⟨I, s_u, hEpi⟩, hIsIso, inferInstance⟩

/-- Over an affine open `V ⊆ p ⁻¹ᵁ U` where `Ω[Γ(Y, V)/Γ(B, U)] ≃ Γ(Y, V)^n`, the restriction
`(Ω_{Y/B}).over V_et` admits a finite free generating-sections family (with `IsIso π`). -/
private theorem local_free_generating_sections_over_V {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    {U : B.Opens} (hUaff : IsAffineOpen U) {V : Y.Opens} (hVaff : IsAffineOpen V)
    (eVU : V ≤ p ⁻¹ᵁ U)
    [HasWeakSheafify ((etaleTopology (schemeStack Y).toSchPseudofunctor).over
      (affineOpenEtaleObj hVaff)) AddCommGrpCat.{u + 1}]
    [((etaleTopology (schemeStack Y).toSchPseudofunctor).over
      (affineOpenEtaleObj hVaff)).WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    (n : ℕ)
    (eK : @LinearEquiv Γ(Y, V) Γ(Y, V) _ _ (RingHom.id _) (RingHom.id _) _ _
      (@KaehlerDifferential Γ(B, U) Γ(Y, V) _ _ (p.appLE U V eVU).hom.toAlgebra)
      (Fin n → Γ(Y, V)) _ _ _ _) :
    let φ := inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    ∃ G : (Ω.over (affineOpenEtaleObj hVaff)).GeneratingSections,
      IsIso G.π ∧ Finite G.I := by
  intro φ Ω
  let V_et := affineOpenEtaleObj hVaff
  let R_Y := structureSheafCommRing (schemeStack Y).toSchPseudofunctor
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let ρV := etaleOpenSectionsEquiv hY hVaff
  let R_V := ringCatSheaf ((JY.overPullback CommRingCat.{u + 1} V_et).obj R_Y)
  let ΩV : SheafOfModules.{u + 1} R_V := Ω.over V_et
  let _ : Algebra Γ(B, U) Γ(Y, V) := (p.appLE U V eVU).hom.toAlgebra
  let _ : Algebra Γ(B, U) (R_Y.obj.obj (op V_et)) :=
    (ρV.toRingHom.comp (p.appLE U V eVU).hom).toAlgebra
  let _ : Algebra Γ(Y, V) (R_Y.obj.obj (op V_et)) := ρV.toRingHom.toAlgebra
  have _ : IsScalarTower Γ(B, U) Γ(Y, V) (R_Y.obj.obj (op V_et)) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have hV_et_aff : IsAffineEtaleObject V_et := ⟨Spec Γ(Y, V), inferInstance, ⟨Iso.refl _⟩⟩
  let d0 (k : Fin n) := coordDerivation p hY hVaff eVU n eK k
  have hD_ex (k : Fin n) :=
    exists_unique_slice_derivation (schemeStack Y) hY V_et hV_et_aff (d0 k)
  let D (k : Fin n) := (hD_ex k).choose
  have hD_spec (k : Fin n) := (hD_ex k).choose_spec
  have hD_van (k : Fin n) : ∀ (T : Over V_et)
      (s : ((Sheaf.ringedInverseImage φ.geometric).obj
        (structureSheafCommRing (schemeStack B).toSchPseudofunctor)).obj.obj (op T.left)),
      D k T (φ.structureMap.hom.app (op T.left) s) = 0 :=
    slice_derivation_vanishes_on_structureMap p hY hB hUaff hVaff eVU (D k)
      (hD_spec k).1 (hD_spec k).2.1 (hD_spec k).2.2.2
  let αV := (JY.overPullback CommRingCat.{u + 1} V_et).map φ.structureMap
  let derOver (k : Fin n) :
      PresheafOfModulesOfCommRing.Derivation'
        (M := (SheafOfModules.unit R_V).val) αV.hom :=
    { d := fun {T} => D k T.unop
      d_mul := fun {T} a b => (hD_spec k).1 T.unop a b
      d_map := fun {T₁ T₂} f a => (hD_spec k).2.1 f.unop a
      d_app := fun {T} s => hD_van k T.unop s }
  have hUniv (k : Fin n) :=
    (sheafDifferentialPair_universal αV (SheafOfModules.unit R_V)).2 (derOver k)
  let ψ_k (k : Fin n) : (sheafDifferentialPair αV).1 ⟶ SheafOfModules.unit R_V :=
    (hUniv k).choose
  have hψ_k (k : Fin n) : (sheafDifferentialPair αV).2.postcomp (ψ_k k).val = derOver k :=
    (hUniv k).choose_spec
  let eOver : ΩV ≅ (sheafDifferentialPair αV).1 := sheafDifferentialPairOverIso φ.structureMap V_et
  let Φ_k (k : Fin n) : ΩV ⟶ SheafOfModules.unit R_V := eOver.hom ≫ ψ_k k
  have hΦ_d (k : Fin n) (T : Over V_et) (a : R_Y.obj.obj (op T.left)) :
      ((Φ_k k).val.app (op T)).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.left) a) =
        D k T a := by
    have hinv := sheafDifferentialPairOverIso_inv_d φ.structureMap V_et (op T) a
    rw [← hinv]
    have hcomp : ((Φ_k k).val.app (op T)).hom
        ((eOver.inv.val.app (op T)).hom ((sheafDifferentialPair αV).2.d (X := op T) a)) =
        (((eOver.inv ≫ eOver.hom ≫ ψ_k k).val.app (op T)).hom)
          ((sheafDifferentialPair αV).2.d (X := op T) a) := rfl
    change ((Φ_k k).val.app (op T)).hom
        ((eOver.inv.val.app (op T)).hom ((sheafDifferentialPair αV).2.d (X := op T) a)) = _
    rw [hcomp, ← Category.assoc, eOver.inv_hom_id, Category.id_comp]
    exact congrArg (fun δ : PresheafOfModulesOfCommRing.Derivation'
        (M := (SheafOfModules.unit R_V).val) αV.hom =>
      δ.d (X := op T) a) (hψ_k k)
  let _ : Module Γ(Y, V) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) ρV.toRingHom
  let _ : Module Γ(B, U) (Ω.val.obj (op V_et)) :=
    Module.compHom (Ω.val.obj (op V_et)) (ρV.toRingHom.comp (p.appLE U V eVU).hom)
  have _ : IsScalarTower Γ(B, U) Γ(Y, V) (Ω.val.obj (op V_et)) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let d_V := openEtaleDerivation p hY hB hUaff hVaff eVU
  let ω (k : Fin n) : Ω.val.obj (op V_et) := d_V.liftKaehlerDifferential (eK.symm (Pi.single k 1))
  let s_sec (k : Fin n) : ΩV.sections :=
    PresheafOfModules.sectionsMk
      (fun T => Ω.val.map T.unop.hom.op (ω k))
      (fun {T₁ T₂} f => by
        change Ω.val.map f.unop.left.op (Ω.val.map T₁.unop.hom.op (ω k)) =
          Ω.val.map T₂.unop.hom.op (ω k)
        rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w f.unop])
  let Φ_app (k : Fin n) (T : Over V_et) :
      Ω.val.obj (op T.left) →ₗ[R_Y.obj.obj (op T.left)] R_Y.obj.obj (op T.left) :=
    ((Φ_k k).val.app (op T)).hom
  let Φ_V (k : Fin n) :
      Ω.val.obj (op V_et) →ₗ[R_Y.obj.obj (op V_et)] R_Y.obj.obj (op V_et) :=
    Φ_app k (Over.mk (𝟙 V_et))
  have hΦ_ω (k j : Fin n) :
      Φ_V k (ω j) = if k = j then 1 else 0 := by
    let f_lin : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)] R_Y.obj.obj (op V_et) :=
      { toFun := fun x => Φ_V k (d_V.liftKaehlerDifferential x)
        map_add' := fun x y => by rw [map_add, map_add]
        map_smul' := fun a x => by
          change Φ_V k (d_V.liftKaehlerDifferential (a • x)) =
            ρV a * Φ_V k (d_V.liftKaehlerDifferential x)
          rw [map_smul]
          change Φ_V k (ρV a • d_V.liftKaehlerDifferential x) = _
          rw [map_smul]; rfl }
    let g_lin : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)] R_Y.obj.obj (op V_et) :=
      { toFun := fun x => ρV (eK x k)
        map_add' := fun x y => by simp
        map_smul' := fun a x => by
          change ρV (eK (a • x) k) = ρV a * ρV (eK x k)
          rw [map_smul, Pi.smul_apply, smul_eq_mul, map_mul] }
    have hfg : f_lin = g_lin := by
      ext a
      change Φ_V k (d_V.liftKaehlerDifferential (KaehlerDifferential.D Γ(B, U) Γ(Y, V) a)) =
        ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) a) k)
      rw [Derivation.liftKaehlerDifferential_comp_D]
      rw [show d_V a = (sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a) from
        openEtaleDerivation_apply p hY hB hUaff hVaff eVU a]
      rw [show Φ_V k ((sheafDifferentialPair φ.structureMap).2.d (X := op V_et) (ρV a)) =
          D k (Over.mk (𝟙 V_et)) (ρV a) from hΦ_d k (Over.mk (𝟙 V_et)) (ρV a),
        (hD_spec k).2.2.1 (ρV a)]
      rw [show d0 k (ρV a) =
          ρV (eK (KaehlerDifferential.D Γ(B, U) Γ(Y, V) (ρV.symm (ρV a))) k) from
        coordDerivation_apply p hY hVaff eVU n eK k (ρV a)]
      rw [ρV.symm_apply_apply]
    have hval := congrArg (fun l : KaehlerDifferential Γ(B, U) Γ(Y, V) →ₗ[Γ(Y, V)]
        R_Y.obj.obj (op V_et) => l (eK.symm (Pi.single j 1))) hfg
    change Φ_V k (ω j) = ρV (eK (eK.symm (Pi.single j 1)) k) at hval
    rw [hval, LinearEquiv.apply_symm_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj]
  have hΦ_sec (k j : Fin n) (T : (Over V_et)ᵒᵖ) :
      ((Φ_k k).val.app T).hom ((s_sec j).val T) = if k = j then (1 : R_V.obj.obj T) else 0 := by
    let fT : T.unop ⟶ Over.mk (𝟙 V_et) := Over.homMk T.unop.hom (Category.comp_id T.unop.hom)
    have hnat := PresheafOfModules.naturality_apply (Φ_k k).val fT.op (ω j)
    change Φ_app k T.unop (Ω.val.map T.unop.hom.op (ω j)) =
      R_Y.obj.map T.unop.hom.op (Φ_V k (ω j)) at hnat
    change Φ_app k T.unop (Ω.val.map T.unop.hom.op (ω j)) = _
    rw [hnat, hΦ_ω k j]
    split_ifs <;> simp <;> rfl
  have hId : (∑ k : Fin n, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) = 𝟙 ΩV := by
    have hpost : eOver.inv ≫ (∑ k : Fin n, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) =
        eOver.inv ≫ 𝟙 ΩV := by
      apply (sheafDifferentialPair_universal αV ΩV).1
      ext T a
      have hLHS : ((eOver.inv ≫ (∑ k : Fin n, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k))).val.app T).hom
            ((sheafDifferentialPair αV).2.d a) =
          ∑ k : Fin n, (D k T.unop a) • (Ω.val.map T.unop.hom.op (ω k)) := by
        have hinv : (eOver.inv.val.app T) ((sheafDifferentialPair αV).2.d a) =
            (sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a :=
          sheafDifferentialPairOverIso_inv_d φ.structureMap V_et T a
        change ((∑ k : Fin n, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)).val.app T)
            ((eOver.inv.val.app T) ((sheafDifferentialPair αV).2.d a)) = _
        rw [hinv]
        refine (SheafOfModules.val_app_sum Finset.univ
          (fun k => Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k)) T _).trans ?_
        refine Finset.sum_congr rfl fun k _ => ?_
        change ((ΩV.unitHomEquiv.symm (s_sec k)).val.app T)
            (((Φ_k k).val.app T).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a)) = _
        rw [hΦ_d k T.unop a]
        rfl
      have hRHS : ((eOver.inv ≫ 𝟙 ΩV).val.app T).hom ((sheafDifferentialPair αV).2.d a) =
          (sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a := by
        rw [Category.comp_id]
        exact sheafDifferentialPairOverIso_inv_d φ.structureMap V_et T a
      change ((eOver.inv ≫ (∑ k : Fin n, Φ_k k ≫ ΩV.unitHomEquiv.symm (s_sec k))).val.app T).hom
          ((sheafDifferentialPair αV).2.d a) =
        ((eOver.inv ≫ 𝟙 ΩV).val.app T).hom ((sheafDifferentialPair αV).2.d a)
      rw [hLHS, hRHS]
      have hΩsheaf : Presieve.IsSheaf (JY.over V_et) (ΩV.val.presheaf ⋙ forget AddCommGrpCat.{u + 1}) :=
        (isSheaf_iff_isSheaf_of_type _ _).mp
          ((sheafCompose (JY.over V_et) (forget AddCommGrpCat.{u + 1})).obj ⟨ΩV.val.presheaf, ΩV.isSheaf⟩).property
      have hcovAff := affineOver_generate_mem (schemeStack Y).toSchPseudofunctor V_et T.unop
      refine (hΩsheaf.isSheafFor (fun W' (_ : W' ⟶ T.unop) => IsAffineEtaleObject W'.left)
        hcovAff).isSeparatedFor.ext fun W h hWaff => ?_
      have hms : (Ω.val.map h.left.op).hom (∑ k : Fin n, D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
          ∑ k : Fin n, (Ω.val.map h.left.op).hom (D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) :=
        map_sum (Ω.val.map h.left.op).hom _ _
      change (Ω.val.map h.left.op).hom (∑ k : Fin n, D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
        (Ω.val.map h.left.op).hom ((sheafDifferentialPair φ.structureMap).2.d (X := op T.unop.left) a)
      rw [hms, ← (sheafDifferentialPair φ.structureMap).2.d_map h.left.op a]
      have hsum_map : ∑ k : Fin n, Ω.val.map h.left.op (D k T.unop a • Ω.val.map T.unop.hom.op (ω k)) =
          ∑ k : Fin n, D k W (R_Y.obj.map h.left.op a) • Ω.val.map W.hom.op (ω k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsm := Ω.val.map_smul h.left.op (D k T.unop a) (Ω.val.map T.unop.hom.op (ω k))
        have hD := (hD_spec k).2.1 h a
        have hm : Ω.val.map h.left.op (Ω.val.map T.unop.hom.op (ω k)) = Ω.val.map W.hom.op (ω k) := by
          rw [← PresheafOfModules.map_comp_apply, ← op_comp, Over.w h]
        exact hsm.trans (congrArg₂ (· • ·) hD.symm hm)
      rw [hsum_map]
      exact derivation_decomp_on_affine_over p hY hB hUaff hVaff eVU n eK D
        (fun k => (hD_spec k).1) (fun k => (hD_spec k).2.1) (fun k => (hD_spec k).2.2.1)
        (fun k => (hD_spec k).2.2.2) W hWaff (R_Y.obj.map h.left.op a)
    exact (eOver.inv_comp_eq.mp (by simpa using hpost)).trans eOver.hom_inv_id
  exact generatingSections_of_dual_basis ΩV n Φ_k s_sec hΦ_sec hId

/-- Any Zariski affine open cover `{V_i}` of `Y` induces a covering family `CoversTop` on the
small étale site `(schemeStack Y)_et`. -/
private lemma zariskiCover_coversTop_etale {Y : Scheme.{u}}
    (hY : IsDeligneMumford (schemeStack Y))
    {Idx : Type u} (V : Idx → Y.Opens) (hVaff : ∀ i, IsAffineOpen (V i))
    (hcov : ∀ y : Y, ∃ i, y ∈ V i) :
    (etaleTopology (schemeStack Y).toSchPseudofunctor).CoversTop
      (fun i => affineOpenEtaleObj (hVaff i)) := by
  intro W
  let JY := etaleTopology (schemeStack Y).toSchPseudofunctor
  let X (i : Idx) := affineOpenEtaleObj (hVaff i)
  obtain ⟨S_W, α_W, hα_W⟩ := W.V.property.exists_etaleAtlas
  let φ_W : AlgSpace.ofScheme.obj S_W ⟶ W.V := ObjectProperty.homMk α_W
  have hφ_W : IsEtaleSpaceHom φ_W :=
    (isEtaleSpaceHom_iff φ_W).2 (isRepresentableEtale_of_presheaf _ hα_W.etale)
  let v_W : (ofAlgSpace (AlgSpace.ofScheme.obj S_W)).toSchPseudofunctor ⟶
      (schemeStack Y).toSchPseudofunctor :=
    Pseudofunctor.ofPresheafMap φ_W.hom ≫ W.v
  obtain ⟨w_W, hw_W_et, hw_W_pt⟩ :=
    scheme_from_stack_object_etale hY v_W
      (compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff φ_W).1 hφ_W) W.isEtale)
  have _ : Etale w_W := hw_W_et
  have _ : ∀ i, IsOpenImmersion (hVaff i).fromSpec := fun i => (hVaff i).isOpenImmersion_fromSpec
  let P (i : Idx) : Scheme.{u} := pullback w_W (hVaff i).fromSpec
  let p₁ (i : Idx) : P i ⟶ S_W := pullback.fst w_W (hVaff i).fromSpec
  let p₂ (i : Idx) : P i ⟶ Spec Γ(Y, V i) := pullback.snd w_W (hVaff i).fromSpec
  have hp₁_open : ∀ i, IsOpenImmersion (p₁ i) := fun i => inferInstance
  have hp₁_et : ∀ i, Etale (p₁ i) := fun i => inferInstance
  let P_φ (i : Idx) : AlgSpace.ofScheme.obj (P i) ⟶ W.V :=
    ObjectProperty.homMk (yoneda.map (p₁ i) ≫ α_W)
  have hP_φ_et : ∀ i, IsEtaleSpaceHom (P_φ i) := fun i => by
    let p₁_hom : AlgSpace.ofScheme.obj (P i) ⟶ AlgSpace.ofScheme.obj S_W :=
      ObjectProperty.homMk (yoneda.map (p₁ i))
    have h1 : IsEtaleSpaceHom p₁_hom :=
      (isEtaleSpaceHom_iff p₁_hom).2
        (isRepresentableEtale_of_presheaf (W := AlgSpace.ofScheme.obj S_W) (yoneda.map (p₁ i))
          (MorphismProperty.relative_map (P := @Etale) (F := yoneda) (hp₁_et i)))
    exact isEtaleSpaceHom_comp p₁_hom φ_W h1 hφ_W
  let P_et (i : Idx) : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj (P i),
      Pseudofunctor.StrongTrans.vcomp (Pseudofunctor.ofPresheafMap (P_φ i).hom) W.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff (P_φ i)).1 (hP_φ_et i))
        W.isEtale⟩
  let P_hom (i : Idx) : P_et i ⟶ W := ⟨P_φ i, Iso.refl _⟩
  have hPcov : Presieve.ofArrows P_et P_hom ∈
      (etalePrecoverage (schemeStack Y).toSchPseudofunctor) W := by
    refine ⟨?_, fun x => ?_⟩
    · rintro _ _ ⟨i⟩; exact hP_φ_et i
    · have hcovS : ∀ yS : S_W, ∃ (i : Idx) (q : P i), p₁ i q = yS := fun yS => by
        obtain ⟨i, hi⟩ := hcov (w_W yS)
        have hmem : w_W yS ∈ Set.range (hVaff i).fromSpec := by
          rw [IsAffineOpen.range_fromSpec]; exact hi
        obtain ⟨z, hz⟩ := hmem
        obtain ⟨q, hq1, -⟩ := Scheme.Pullback.exists_preimage_pullback yS z hz.symm
        exact ⟨i, q, hq1⟩
      obtain ⟨i, q, hq⟩ := exists_openFamily_point_lift hα_W P p₁ hp₁_open hcovS x
      exact ⟨P_et i, P_hom i, ⟨i⟩, q, hq⟩
  have hsub : ∀ (C : Scheme.{u}ᵒᵖ) (M N : (schemeStack Y).toSchPseudofunctor.obj ⟨C⟩),
      Subsingleton (M ⟶ N) := fun _ M N =>
    inferInstanceAs
      (Subsingleton ((show ULift (Discrete _) from M).down ⟶ (show ULift (Discrete _) from N).down))
  let isoOf : ∀ {C : Scheme.{u}ᵒᵖ} {M N : (schemeStack Y).toSchPseudofunctor.obj ⟨C⟩},
      pt (yoneda.obj Y) (T := C.unop) M = pt (yoneda.obj Y) (T := C.unop) N → (M ≅ N) :=
    fun {C} {M} {N} h => eqToIso (by
      cases M with
      | up m =>
        cases N with
        | up n =>
          cases m; cases n
          exact congrArg ULift.up (congrArg Discrete.mk h))
  let toX (i : Idx) : P_et i ⟶ X i :=
    { φ := ObjectProperty.homMk (yoneda.map (p₂ i))
      iso := Pseudofunctor.StrongTrans.isoMk
        (fun S => by
          rcases S with ⟨⟨S_sch⟩⟩
          exact Cat.Hom.isoMk (NatIso.ofComponents
            (fun x : ULift.{u + 1} (Discrete (S_sch ⟶ P i)) =>
              isoOf (by
                have h1 : HodgeAtoms.Stack.pt (yoneda.obj Y) (T := S_sch)
                    (((P_et i).v.app ⟨op S_sch⟩).toFunctor.obj x) = (x.down.as ≫ p₁ i) ≫ w_W := by
                  change HodgeAtoms.Stack.pt (yoneda.obj Y) (T := S_sch)
                    ((v_W.app ⟨op S_sch⟩).toFunctor.obj ⟨⟨x.down.as ≫ p₁ i⟩⟩) = _
                  exact hw_W_pt S_sch (x.down.as ≫ p₁ i)
                change HodgeAtoms.Stack.pt (yoneda.obj Y) (T := S_sch)
                    (((P_et i).v.app ⟨op S_sch⟩).toFunctor.obj x) =
                  (x.down.as ≫ p₂ i) ≫ (hVaff i).fromSpec
                rw [h1, Category.assoc, pullback.condition, Category.assoc]))
            (fun _ => (hsub _ _ _).elim _ _)))
        (fun _ => by apply Cat.Hom₂.ext; ext _; exact (hsub _ _ _).elim _ _) }
  refine JY.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hPcov)
  rintro T f ⟨Z, g, h, ⟨i⟩, rfl⟩
  exact ⟨i, ⟨g ≫ toX i⟩⟩

/-- If the ordinary Zariski relative differential module of a scheme morphism `p : Y ⟶ B` is
finite locally free, then its sheafified relative differentials on the small étale site
`(schemeStack Y)_et` admit finite locally free local generator data. -/
theorem smoothEtaleCotangentComparisonDifferentialsFiniteLocallyFreeOfZariski
    {Y B : Scheme.{u}} (p : Y ⟶ B)
    (hY : IsDeligneMumford (schemeStack Y)) (hB : IsDeligneMumford (schemeStack B))
    [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
      HasWeakSheafify ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V)
        AddCommGrpCat.{u + 1}]
    [∀ (V : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over V).WEqualsLocallyBijective
        AddCommGrpCat.{u + 1}]
    (hZar : Scheme.Modules.isFiniteLocallyFree Y (schemeDifferentialPair p).1) :
    let φ := inducedEtaleRingedToposMorphism
      (HodgeAtoms.Stack.ofPresheafHom (yoneda.map p) :
        StackInGroupoids.Hom (schemeStack Y) (schemeStack B)) hB hY
    let Ω := (sheafDifferentialPair φ.structureMap).1
    ∃ q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω,
      q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I := by
  intro φ Ω
  change ∃ q : SheafOfModules.LocalGeneratorsData.{u + 1}
      ((sheafDifferentialPair (inducedEtaleRingedToposMorphism (schemeStackHom p) hB hY).structureMap).1),
    q.IsLocallyFreeData ∧ ∀ i, Finite (q.generators i).I
  have hChoice (y : Y) := exists_affine_free_kaehler_of_zariski p hZar y
  let U (y : Y) : B.Opens := (hChoice y).choose
  let hU (y : Y) : IsAffineOpen (U y) := (hChoice y).choose_spec.choose
  let V (y : Y) : Y.Opens := (hChoice y).choose_spec.choose_spec.choose
  let hV (y : Y) : IsAffineOpen (V y) := (hChoice y).choose_spec.choose_spec.choose_spec.choose
  have hyV (y : Y) : y ∈ V y :=
    (hChoice y).choose_spec.choose_spec.choose_spec.choose_spec.choose
  let eVU (y : Y) : V y ≤ p ⁻¹ᵁ U y :=
    (hChoice y).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let n (y : Y) : ℕ :=
    (hChoice y).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
  let eK (y : Y) :=
    (hChoice y).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.some
  have hGen (y : Y) :=
    local_free_generating_sections_over_V p hY hB (hU y) (hV y) (eVU y) (n y) (eK y)
  have hCov := zariskiCover_coversTop_etale hY V hV (fun y => ⟨y, hyV y⟩)
  let q : SheafOfModules.LocalGeneratorsData.{u + 1} Ω :=
    { I := ULift.{u + 1} Y
      X := fun y => affineOpenEtaleObj (hV y.down)
      coversTop := fun W => by
        refine (etaleTopology (schemeStack Y).toSchPseudofunctor).superset_covering ?_ (hCov W)
        rintro T f ⟨y, ⟨g⟩⟩
        exact ⟨ULift.up y, ⟨g⟩⟩
      generators := fun y => (hGen y.down).choose }
  refine ⟨q, ⟨fun y => (hGen y.down).choose_spec.1⟩, fun y => (hGen y.down).choose_spec.2⟩


end VanishingAndLocalFree

end HodgeAtoms.Stack.EtaleDiffLF
