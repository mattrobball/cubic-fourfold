module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.normalChartSliceModules
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_cotangent_maps_public.api
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_hom_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.qcqs_algebraic_space_agreement
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_is_algebraic_space
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_isos
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_has_pullbacks
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_base_change
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.etale_precoverage_stable_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

attribute [local instance] CategoryTheory.uliftCategory
attribute [local instance high] SemiCartesianMonoidalCategory.toMonoidalCategory

local notation "EtaleRing" X:arg => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

private lemma schemeStack_hom_subsingleton {Y : Scheme.{u}} (T : Scheme.{u}ᵒᵖ)
    (a b : (schemeStack Y).toSchPseudofunctor.obj ⟨T⟩) (h₁ h₂ : a ⟶ b) : h₁ = h₂ :=
  Subsingleton.elim (α := a.down ⟶ b.down) h₁ h₂

private lemma pom_map_comp_apply {E : Type (u + 1)} [Category.{u + 1} E]
    {R : Eᵒᵖ ⥤ RingCat.{u + 1}} (P : PresheafOfModules.{u + 1} R)
    {X Y Z : Eᵒᵖ} (f : X ⟶ Y) (k : Y ⟶ Z) (x : P.obj X) :
    P.map k (P.map f x) = P.map (f ≫ k) x :=
  (ConcreteCategory.congr_hom (P.map_comp f k) x).symm

private lemma pom_map_id_apply {E : Type (u + 1)} [Category.{u + 1} E]
    {R : Eᵒᵖ ⥤ RingCat.{u + 1}} (P : PresheafOfModules.{u + 1} R)
    {X : Eᵒᵖ} (x : P.obj X) : P.map (𝟙 X) x = x :=
  ConcreteCategory.congr_hom (P.map_id X) x

private lemma pom_naturality_apply {E : Type (u + 1)} [Category.{u + 1} E]
    {R : Eᵒᵖ ⥤ RingCat.{u + 1}} {P Q : PresheafOfModules.{u + 1} R}
    (h : P ⟶ Q) {X Y : Eᵒᵖ} (f : X ⟶ Y) (x : P.obj X) :
    h.app Y (P.map f x) = Q.map f (h.app X x) :=
  ConcreteCategory.congr_hom (h.naturality f) x

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of sheaves of modules on the small étale site of a scheme is an isomorphism
if and only if it becomes an isomorphism after module pullback to each member of an open
cover of the scheme: the family of restriction functors to the members of a Zariski open
cover is jointly conservative on sheaves of modules on the small étale site. -/
@[blueprint "smooth_etale_cotangent_comparison.augmentation_is_iso.locality.open_cover_detects_isIso"]
theorem isIso_of_modulePullback_openCover {Y : Scheme.{u}} (hY : IsDeligneMumford (schemeStack Y))
    {ι : Type*} (V : ι → Y.Opens) (hCover : ∀ y : Y, ∃ i, y ∈ V i)
    (hVdm : ∀ i, IsDeligneMumford (schemeStack (V i).toScheme))
    {M N : SheafOfModules.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y)))}
    (g : M ⟶ N)
    (h : ∀ i, IsIso ((Sheaf.modulePullback
      (EtaleRing (schemeStack Y)) (EtaleRing (schemeStack (V i).toScheme))
      (inducedEtaleRingedToposMorphism
        (HodgeAtoms.schemeStackMap ((V i).ι) :
          StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y)) hY (hVdm i))).map g)) :
    IsIso g := by
  let O_Y := EtaleRing (schemeStack Y)
  let J_Y := etaleTopology (schemeStack Y).toSchPseudofunctor
  let MType : Sheaf J_Y (Type (u + 1)) :=
    (SheafOfModules.toSheaf (ringCatSheaf O_Y) ⋙ sheafCompose J_Y (forget AddCommGrpCat.{u + 1})).obj M
  let NType : Sheaf J_Y (Type (u + 1)) :=
    (SheafOfModules.toSheaf (ringCatSheaf O_Y) ⋙ sheafCompose J_Y (forget AddCommGrpCat.{u + 1})).obj N
  let gOpen : ∀ i, StackInGroupoids.Hom (schemeStack (V i).toScheme) (schemeStack Y) :=
    fun i => HodgeAtoms.schemeStackMap (V i).ι
  have hgOpen : ∀ i, IsRepresentableWith (HoldsViaSome @Etale) (gOpen i) :=
    fun i => schemeStackMap_representableEtale (V i).ι
  -- Step 1: On every object of the form `(etalePostcompFunctor (gOpen i) (hgOpen i)).obj W`, `g` is bijective.
  have hBijOpen : ∀ (i : ι) (W : AlgebraicSpaceEtaleObject (schemeStack (V i).toScheme).toSchPseudofunctor),
      Function.Bijective (g.val.app (op ((etalePostcompFunctor (gOpen i) (hgOpen i)).obj W))) := by
    intro i W
    have := etalePostcomp_isContinuous hY (hVdm i) (gOpen i) (hgOpen i)
    let L := SheafOfModules.pushforward.{u + 1} (F := etalePostcompFunctor (gOpen i) (hgOpen i))
      (etalePostcompRingCatIso hY (hVdm i) (gOpen i) (hgOpen i)).hom
    obtain ⟨eP⟩ := etaleModulePullback_iso_pushforward hY (hVdm i) (gOpen i) (hgOpen i)
    have hPush : IsIso (L.map g) := (NatIso.isIso_map_iff eP g).mp (h i)
    let k : L.obj N ⟶ L.obj M := inv (L.map g)
    refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
    · let x₁' : (L.obj M).val.obj (op W) := x₁
      let x₂' : (L.obj M).val.obj (op W) := x₂
      have h1 := ConcreteCategory.congr_hom
        (congrArg (fun m : L.obj M ⟶ L.obj M => m.val.app (op W)) (IsIso.hom_inv_id (L.map g))) x₁'
      have h2 := ConcreteCategory.congr_hom
        (congrArg (fun m : L.obj M ⟶ L.obj M => m.val.app (op W)) (IsIso.hom_inv_id (L.map g))) x₂'
      change k.val.app (op W) (g.val.app (op ((etalePostcompFunctor (gOpen i) (hgOpen i)).obj W)) x₁) = x₁ at h1
      change k.val.app (op W) (g.val.app (op ((etalePostcompFunctor (gOpen i) (hgOpen i)).obj W)) x₂) = x₂ at h2
      rw [← h1, ← h2, hx]
    · let y' : (L.obj N).val.obj (op W) := y
      refine ⟨k.val.app (op W) y', ?_⟩
      exact ConcreteCategory.congr_hom
        (congrArg (fun m : L.obj N ⟶ L.obj N => m.val.app (op W)) (IsIso.inv_hom_id (L.map g))) y'
  -- Step 2: For any `U` in `Y_et`, `g.val.app (op U)` is bijective via the open cover `{U ×_Y V_i}`.
  have hBij : ∀ (U : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor),
      Function.Bijective (g.val.app (op U)) := by
    intro U
    let Z : ι → AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor := fun i =>
      ⟨AlgSpace.ofScheme.obj (V i).toScheme, gOpen i, hgOpen i⟩
    have hW_alg : ∀ i, IsAlgebraicSpace (chartFibrePresheaf U (Z i)) := fun i =>
      chartFibrePresheaf_isAlgebraicSpace (schemeStack Y) hY U (Z i)
    have hW_et : ∀ i, IsRepresentableWith (HoldsViaSome @Etale)
        (show (ofAlgSpace ⟨chartFibrePresheaf U (Z i), hW_alg i⟩).toSchPseudofunctor ⟶
          (schemeStack Y).toSchPseudofunctor from
          HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U (Z i)) ≫ U.v) := fun i =>
      compositionRepresentableEtale (HodgeAtoms.Stack.ofPresheafHom (chartFibreFst U (Z i))) U.v ((isEtaleSpaceHom_iff _).1 (chartFibreFst_isEtale U (Z i) (hW_alg i))) U.isEtale
    let Uopen : ι → AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor := fun i =>
      chartFibreObject (hW_alg i) (hW_et i)
    let p₁ : ∀ i, Uopen i ⟶ U := fun i => chartFibreProj₁ (hW_alg i) (hW_et i)
    let p₂ : ∀ i, Uopen i ⟶ Z i := fun i => chartFibreProj₂ (hW_alg i) (hW_et i)
    let R : Presieve U := fun W f => ∃ i : ι, ∃ e : W = Uopen i, f = eqToHom e ≫ p₁ i
    have hR : R ∈ (etalePrecoverage (schemeStack Y).toSchPseudofunctor).coverings U := by
      refine ⟨?_, ?_⟩
      · rintro W f ⟨i, rfl, rfl⟩
        rw [eqToHom_refl, Category.id_comp]
        exact chartFibreFst_isEtale U (Z i) (hW_alg i)
      · intro x
        induction x using Points.ind with
        | mk a =>
          obtain ⟨K, hK, ⟨eS⟩⟩ := a.isSpecOfField
          let _ : Field K := hK.toField
          let k₀ : Spec K := IsLocalRing.closedPoint K
          let s₀ : a.S := eS.inv k₀
          let u : a.S ⟶ Y := ((U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x))).down.as
          obtain ⟨i, hi⟩ := hCover (u s₀)
          have hSpecSub : ∀ p q : Spec K, p = q := fun p q => by
            apply PrimeSpectrum.ext
            exact (Ideal.eq_bot_of_prime p.asIdeal).trans (Ideal.eq_bot_of_prime q.asIdeal).symm
          have hrange : Set.range u ⊆ Set.range (V i).ι := by
            rw [Scheme.Opens.range_ι]
            rintro _ ⟨s, rfl⟩
            have hs : s = s₀ := by
              have h1 : eS.hom s = k₀ := hSpecSub (eS.hom s) k₀
              have h2 := congrArg eS.inv.base h1
              change (eS.hom ≫ eS.inv).base s = s₀ at h2
              simpa using h2
            rw [hs]; exact hi
          let v : a.S ⟶ (V i).toScheme := IsOpenImmersion.lift (V i).ι u hrange
          have hv : v ≫ (V i).ι = u := IsOpenImmersion.lift_fac (V i).ι u hrange
          have hobj : (U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x)) =
              ((Z i).v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk v)) := by
            rcases h : (U.v.app ⟨op a.S⟩).toFunctor.obj (ULift.up (Discrete.mk a.x)) with ⟨⟨u'⟩⟩
            have hu' : u = u' := by
              dsimp only [u]; rw [h]
            have : u' = v ≫ (V i).ι := hu'.symm.trans hv.symm
            rw [this]; rfl
          let ptFibre : (chartFibrePresheaf U (Z i)).obj (op a.S) :=
            ⟨Discrete.mk a.x, Discrete.mk v, eqToIso hobj⟩
          refine ⟨Uopen i, p₁ i, ⟨i, rfl, (Category.id_comp _).symm⟩,
            Points.mk ⟨a.S, a.isSpecOfField, ptFibre⟩, ?_⟩
          rw [Points.map_mk]
          rfl
    let S : Sieve U := Sieve.generate R
    have hS : S ∈ J_Y U := Precoverage.generate_mem_toGrothendieck hR
    have hBijS : ∀ ⦃A : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor⦄
        (f : A ⟶ U), S f → Function.Bijective (g.val.app (op A)) := by
      intro A f hf
      obtain ⟨W, hWA, r, hr, -⟩ := hf
      obtain ⟨i, rfl, -⟩ := hr
      let k : A ⟶ Z i := hWA ≫ p₂ i
      have hk_et : IsEtaleSpaceHom k.φ := etaleSiteHom_isEtale (schemeStack Y) hY k
      let A' : AlgebraicSpaceEtaleObject (schemeStack (V i).toScheme).toSchPseudofunctor :=
        ⟨A.V, HodgeAtoms.Stack.ofPresheafHom k.φ.hom, (isEtaleSpaceHom_iff _).1 hk_et⟩
      let A'exp : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor :=
        ⟨A'.V, A'.v.vcomp (gOpen i),
          compositionRepresentableEtale A'.v (gOpen i) A'.isEtale (hgOpen i)⟩
      let isoExp : A'exp ≅ A :=
        { hom := EtaleSiteHom.ofComponents (𝟙 A.V) (fun T x => (k.α T x).symm)
            (fun {_ T'} _ _ => schemeStack_hom_subsingleton T' _ _ _ _)
          inv := EtaleSiteHom.ofComponents (𝟙 A.V) (fun T x => k.α T x)
            (fun {_ T'} _ _ => schemeStack_hom_subsingleton T' _ _ _ _)
          hom_inv_id := schemeEtaleHom_ext _ _ _ (Category.id_comp _)
          inv_hom_id := schemeEtaleHom_ext _ _ _ (Category.id_comp _) }
      let isoA : (etalePostcompFunctor (gOpen i) (hgOpen i)).obj A' ≅ A :=
        eqToIso (etalePostcompFunctor_obj (gOpen i) (hgOpen i) A') ≪≫ isoExp
      have hnat : (g.val.app (op A)) ∘ (M.val.map isoA.inv.op) =
          (N.val.map isoA.inv.op) ∘ (g.val.app (op ((etalePostcompFunctor (gOpen i) (hgOpen i)).obj A'))) := by
        ext x
        exact pom_naturality_apply g.val isoA.inv.op x
      have hMiso : Function.Bijective (M.val.map isoA.inv.op) := by
        refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨M.val.map isoA.hom.op y, ?_⟩⟩
        · have h1 : M.val.map isoA.hom.op (M.val.map isoA.inv.op x₁) = x₁ := by
            rw [pom_map_comp_apply M.val, ← op_comp, isoA.hom_inv_id, op_id, pom_map_id_apply M.val]
          have h2 : M.val.map isoA.hom.op (M.val.map isoA.inv.op x₂) = x₂ := by
            rw [pom_map_comp_apply M.val, ← op_comp, isoA.hom_inv_id, op_id, pom_map_id_apply M.val]
          exact h1.symm.trans ((congrArg (M.val.map isoA.hom.op) hx).trans h2)
        · rw [pom_map_comp_apply M.val, ← op_comp, isoA.inv_hom_id, op_id, pom_map_id_apply M.val]
      have hNiso : Function.Bijective (N.val.map isoA.inv.op) := by
        refine ⟨fun x₁ x₂ hx => ?_, fun y => ⟨N.val.map isoA.hom.op y, ?_⟩⟩
        · have h1 : N.val.map isoA.hom.op (N.val.map isoA.inv.op x₁) = x₁ := by
            rw [pom_map_comp_apply N.val, ← op_comp, isoA.hom_inv_id, op_id, pom_map_id_apply N.val]
          have h2 : N.val.map isoA.hom.op (N.val.map isoA.inv.op x₂) = x₂ := by
            rw [pom_map_comp_apply N.val, ← op_comp, isoA.hom_inv_id, op_id, pom_map_id_apply N.val]
          exact h1.symm.trans ((congrArg (N.val.map isoA.hom.op) hx).trans h2)
        · rw [pom_map_comp_apply N.val, ← op_comp, isoA.inv_hom_id, op_id, pom_map_id_apply N.val]
      have hComp : Function.Bijective ((g.val.app (op A)) ∘ (M.val.map isoA.inv.op)) := by
        rw [hnat]; exact hNiso.comp (hBijOpen i A')
      exact (Function.Bijective.of_comp_iff (g.val.app (op A)) hMiso).mp hComp
    have hSheafM : Presieve.IsSheafFor MType.obj (S : Presieve U) :=
      (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 MType.2 S hS
    have hSheafN : Presieve.IsSheafFor NType.obj (S : Presieve U) :=
      (CategoryTheory.isSheaf_iff_isSheaf_of_type _ _).1 NType.2 S hS
    refine ⟨fun x₁ x₂ hx => ?_, fun y => ?_⟩
    · apply hSheafM.isSeparatedFor.ext
      intro A f hf
      change M.val.map f.op x₁ = M.val.map f.op x₂
      apply (hBijS f hf).1
      rw [pom_naturality_apply g.val f.op x₁, pom_naturality_apply g.val f.op x₂, hx]
    · let fam : Presieve.FamilyOfElements MType.obj (S : Presieve U) :=
        fun A f hf => (Equiv.ofBijective _ (hBijS f hf)).symm (N.val.map f.op y)
      have hfam_apply : ∀ {A} (f : A ⟶ U) (hf : S f),
          g.val.app (op A) (fam f hf) = N.val.map f.op y := fun f hf =>
        Equiv.apply_symm_apply (Equiv.ofBijective _ (hBijS f hf)) (N.val.map f.op y)
      have hcompat : fam.Compatible := by
        intro A₁ A₂ A₃ k₁ k₂ f₁ f₂ hf₁ hf₂ heq
        change M.val.map k₁.op (fam f₁ hf₁) = M.val.map k₂.op (fam f₂ hf₂)
        have hf : S (k₁ ≫ f₁) := S.downward_closed hf₁ k₁
        apply (hBijS (k₁ ≫ f₁) hf).1
        rw [pom_naturality_apply g.val k₁.op (fam f₁ hf₁),
          pom_naturality_apply g.val k₂.op (fam f₂ hf₂),
          hfam_apply f₁ hf₁, hfam_apply f₂ hf₂,
          pom_map_comp_apply N.val, pom_map_comp_apply N.val,
          ← op_comp, ← op_comp, heq]
      obtain ⟨x, hx, -⟩ := hSheafM fam hcompat
      let x' : M.val.obj (op U) := x
      refine ⟨x', hSheafN.isSeparatedFor.ext (fun A f hf => ?_)⟩
      change N.val.map f.op (g.val.app (op U) x') = N.val.map f.op y
      have hxf : M.val.map f.op x' = fam f hf := hx f hf
      rw [← pom_naturality_apply g.val f.op x', hxf, hfam_apply f hf]
  -- Step 3: Assemble the inverse morphism in `SheafOfModules`.
  let invApp : ∀ (U : (AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)ᵒᵖ),
      N.val.obj U ⟶ M.val.obj U := fun U =>
    let e := Equiv.ofBijective _ (hBij U.unop)
    ModuleCat.ofHom (R := (ringCatSheaf O_Y).obj.obj U) (X := N.val.obj U) (Y := M.val.obj U)
      { toFun := e.symm
        map_add' := fun y₁ y₂ => e.injective (by
          change g.val.app U (e.symm (y₁ + y₂)) = g.val.app U (e.symm y₁ + e.symm y₂)
          rw [map_add (g.val.app U).hom]
          exact (e.apply_symm_apply (y₁ + y₂)).trans
            (congrArg₂ (· + ·) (e.apply_symm_apply y₁).symm (e.apply_symm_apply y₂).symm))
        map_smul' := fun r y => e.injective (by
          change g.val.app U (e.symm (r • y)) = g.val.app U (r • e.symm y)
          rw [(g.val.app U).hom.map_smul r (e.symm y)]
          exact (e.apply_symm_apply (r • y)).trans
            (congrArg (r • ·) (e.apply_symm_apply y).symm)) }
  let gInv : N ⟶ M :=
    { val :=
        { app := invApp
          naturality := fun {U₁ U₂} f => by
            induction U₁ with | op U₁ =>
            induction U₂ with | op U₂ =>
            apply ModuleCat.hom_ext; ext y
            change invApp (op U₂) (N.val.map f y) = M.val.map f (invApp (op U₁) y)
            apply (hBij U₂).1
            have hn := pom_naturality_apply g.val f (invApp (op U₁) y)
            have h1 : g.val.app (op U₂) (invApp (op U₂) (N.val.map f y)) = N.val.map f y :=
              Equiv.apply_symm_apply (Equiv.ofBijective _ (hBij U₂)) (N.val.map f y)
            have h2 : g.val.app (op U₁) (invApp (op U₁) y) = y :=
              Equiv.apply_symm_apply (Equiv.ofBijective _ (hBij U₁)) y
            rw [h1, hn, h2] } }
  exact ⟨⟨gInv, by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro U
    apply ModuleCat.hom_ext; ext x
    exact Equiv.symm_apply_apply (Equiv.ofBijective _ (hBij U.unop)) x, by
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro U
    apply ModuleCat.hom_ext; ext y
    exact Equiv.apply_symm_apply (Equiv.ofBijective _ (hBij U.unop)) y⟩⟩

set_option backward.isDefEq.respectTransparency false in
set_option linter.style.haveILetI false in
/-- The ordinary module pullback along the open immersion `V.ι : V.toScheme → Y` is
the slice-module transport of the restriction of modules to the slice over the étale
object of `Y` associated with `V.ι`: postcomposition of étale objects over `V` with
`V.ι` is the slice-chart functor followed by the slice forgetful functor, and the two
structure-sheaf comparison maps agree sectionwise through the sheafification units. -/
theorem modulePullback_open_sliceTransport {Y : Scheme.{u}}
    (hY : IsDeligneMumford (schemeStack Y)) (V : Y.Opens)
    (hVdm : IsDeligneMumford (schemeStack V.toScheme)) :
    Nonempty (Sheaf.modulePullback (EtaleRing (schemeStack Y))
        (EtaleRing (schemeStack V.toScheme))
        (inducedEtaleRingedToposMorphism
          (HodgeAtoms.schemeStackMap V.ι :
            StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y)) hY hVdm) ≅
      (SheafOfModules.overFunctor.{u + 1} (ringCatSheaf (EtaleRing (schemeStack Y)))
        (schemeEtaleObj Y V.ι)) ⋙
        normalChartSliceModules hY (schemeEtaleObj Y V.ι)) := by
  let g : StackInGroupoids.Hom (schemeStack V.toScheme) (schemeStack Y) :=
    HodgeAtoms.schemeStackMap V.ι
  have hg : IsRepresentableWith (HoldsViaSome @Etale) g :=
    schemeStackMap_representableEtale V.ι
  letI := sliceChartDense hY (schemeEtaleObj Y V.ι)
  haveI hcF := etalePostcomp_isContinuous hY hVdm g hg
  haveI : (sliceChartFunctor hY (schemeEtaleObj Y V.ι)).IsContinuous
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over (schemeEtaleObj Y V.ι)) :=
    inferInstanceAs ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).IsContinuous
      (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over (schemeEtaleObj Y V.ι)))
  obtain ⟨eP⟩ := etaleModulePullback_iso_pushforward hY hVdm g hg
  have hHom : ∀ {A A' B B' : AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor}
      (hA : A = A') (hB : B = B') (u : A ⟶ B) (u' : A' ⟶ B'),
      HEq (EtaleSiteHom.φ u) (EtaleSiteHom.φ u') → u = eqToHom hA ≫ u' ≫ eqToHom hB.symm := by
    intro A A' B B' hA hB u u' h
    subst hA
    subst hB
    rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    exact schemeEtaleHom_ext _ _ _ (eq_of_heq h)
  have hobj : ∀ W, (etalePostcompFunctor g hg).obj W =
      (sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙ Over.forget (schemeEtaleObj Y V.ι)).obj W :=
    fun W => (etalePostcompFunctor_obj g hg W).trans rfl
  have hfun : etalePostcompFunctor g hg =
      sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι) :=
    CategoryTheory.Functor.ext hobj (fun W₁ W₂ f =>
      hHom (hobj W₁) (hobj W₂) _ _ (etalePostcompFunctor_map_φ g hg f))
  have hYsheaf : Presheaf.IsSheaf (etaleTopology (schemeStack Y).toSchPseudofunctor)
      (structurePresheaf (schemeStack Y).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (schemeStack Y))
  have hVsheaf : Presheaf.IsSheaf
      (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      (structurePresheaf (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf _)
  haveI : (sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι)).IsContinuous
      (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor) :=
    Functor.isContinuous_comp (sliceChartFunctor hY (schemeEtaleObj Y V.ι))
      (Over.forget (schemeEtaleObj Y V.ι))
      (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      ((etaleTopology (schemeStack Y).toSchPseudofunctor).over (schemeEtaleObj Y V.ι))
      (etaleTopology (schemeStack Y).toSchPseudofunctor)
  let φ₂ : ringCatSheaf (EtaleRing (schemeStack V.toScheme)) ⟶
      ((sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι)).sheafPushforwardContinuous RingCat.{u + 1}
          (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
          (etaleTopology (schemeStack Y).toSchPseudofunctor)).obj
        (ringCatSheaf (EtaleRing (schemeStack Y))) :=
    (sheafCompose (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
      (normalChartSliceStructureIso hY (schemeEtaleObj Y V.ι)).inv
  haveI hcSF : (sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι)).IsContinuous
      (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor) :=
    inferInstanceAs ((sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι)).IsContinuous
      (etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
      (etaleTopology (schemeStack Y).toSchPseudofunctor))
  have hmain : ∀ (F' : AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor ⥤
        AlgebraicSpaceEtaleObject (schemeStack Y).toSchPseudofunctor)
      (_ : F' = sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
        Over.forget (schemeEtaleObj Y V.ι))
      [F'.IsContinuous (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
        (etaleTopology (schemeStack Y).toSchPseudofunctor)]
      (ρ' : ringCatSheaf (EtaleRing (schemeStack V.toScheme)) ≅
        (F'.sheafPushforwardContinuous RingCat.{u + 1}
          (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
          (etaleTopology (schemeStack Y).toSchPseudofunctor)).obj
          (ringCatSheaf (EtaleRing (schemeStack Y)))),
      (∀ (W : (AlgebraicSpaceEtaleObject (schemeStack V.toScheme).toSchPseudofunctor)ᵒᵖ)
        (x : (ringCatSheaf (EtaleRing (schemeStack V.toScheme))).obj.obj W),
        HEq ((isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor) hYsheaf).inv.app
          (op (F'.obj W.unop)) (ρ'.hom.hom.app W x))
        ((isoSheafify (etaleTopology
          (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor) hVsheaf).inv.app W x)) →
      Nonempty (Sheaf.modulePullback (EtaleRing (schemeStack Y))
          (EtaleRing (schemeStack V.toScheme)) (inducedEtaleRingedToposMorphism g hY hVdm) ≅
        SheafOfModules.pushforward.{u + 1} (F := F') ρ'.hom) →
      Nonempty (Sheaf.modulePullback (EtaleRing (schemeStack Y))
          (EtaleRing (schemeStack V.toScheme)) (inducedEtaleRingedToposMorphism g hY hVdm) ≅
        SheafOfModules.pushforward.{u + 1}
          (F := sliceChartFunctor hY (schemeEtaleObj Y V.ι) ⋙
            Over.forget (schemeEtaleObj Y V.ι)) φ₂) := by
    intro F' hF' _ ρ' hρ' ⟨eP'⟩
    subst hF'
    let ρ := ρ'.hom
    have hring : ρ = φ₂ := by
      ext W x
      have key : (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv.app
            (op ((Over.forget (schemeEtaleObj Y V.ι)).obj
              ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).obj W.unop)))
            (ρ.hom.app W x) =
          (isoSheafify (etaleTopology
            (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
            hVsheaf).inv.app W x := eq_of_heq (hρ' W x)
      have key₂ : (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv.app
            (op ((Over.forget (schemeEtaleObj Y V.ι)).obj
              ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).obj W.unop)))
            (φ₂.hom.app W x) =
          (isoSheafify (etaleTopology
            (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
            hVsheaf).inv.app W x :=
        normalChartSliceStructureIso_inv_inv_app_apply hY _ hYsheaf hVsheaf W.unop x
      have keyEq := key.trans key₂.symm
      have h := congrArg
        ((isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
          hYsheaf).hom.app
          (op ((Over.forget (schemeEtaleObj Y V.ι)).obj
            ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).obj W.unop)))) keyEq
      have hcancel : (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).hom.app
            (op ((Over.forget (schemeEtaleObj Y V.ι)).obj
              ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).obj W.unop)))
          ((isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv.app _ (ρ.hom.app W x)) = ρ.hom.app W x :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv_hom_id _) _
      have hcancel₂ : (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).hom.app
            (op ((Over.forget (schemeEtaleObj Y V.ι)).obj
              ((sliceChartFunctor hY (schemeEtaleObj Y V.ι)).obj W.unop)))
          ((isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv.app _ (φ₂.hom.app W x)) = φ₂.hom.app W x :=
        ConcreteCategory.congr_hom
          (NatTrans.congr_app (isoSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
            hYsheaf).inv_hom_id _) _
      rw [hcancel, hcancel₂] at h
      exact h
    exact ⟨eP' ≪≫ SheafOfModules.pushforwardCongr hring⟩
  have hVsheaf' : Presheaf.IsSheaf (etaleTopology (schemeStack V.toScheme).toSchPseudofunctor)
      (structurePresheaf (schemeStack V.toScheme).toSchPseudofunctor) :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ (forget₂ CommRingCat RingCat)
      (structurePresheaf_isSheaf (schemeStack V.toScheme))
  obtain ⟨eP₂⟩ := hmain (etalePostcompFunctor g hg) hfun (etalePostcompRingCatIso hY hVdm g hg)
    (fun W x => etalePostcompRingCatIso_inv_hom_app hY hVdm g hg hYsheaf hVsheaf' W x) ⟨eP⟩
  refine ⟨eP₂ ≪≫ ?_⟩
  have hcomp₂ := SheafOfModules.pushforwardComp
    (J := etaleTopology (ofAlgSpace (schemeEtaleObj Y V.ι).V).toSchPseudofunctor)
    (K := (etaleTopology (schemeStack Y).toSchPseudofunctor).over (schemeEtaleObj Y V.ι))
    (K' := etaleTopology (schemeStack Y).toSchPseudofunctor)
    (F := sliceChartFunctor hY (schemeEtaleObj Y V.ι))
    (G := Over.forget (schemeEtaleObj Y V.ι))
    (S := ringCatSheaf (EtaleRing (schemeStack V.toScheme)))
    (R := ringCatSheaf ((EtaleRing (schemeStack Y)).over (schemeEtaleObj Y V.ι)))
    (R' := ringCatSheaf (EtaleRing (schemeStack Y)))
    φ₂ (𝟙 _)
  exact hcomp₂.symm

end HodgeAtoms.Stack
