module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.base_change
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.chart_fibre_vanishing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.etale_base_change.etale_square_mate_sections
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.ordinary_scheme_base.chart_bijective
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.coarse_dense_affine_dimension.dense_open_dimension_helpers.etaleAtlas_points_surjective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.points.map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.dm_etale_pullback_application.etale_slice_ringed_topos_equivalence.etale_slice_sieve_mem_of_point_surj
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import StacksFrontier.AlgebraicGeometry.Spaces.AffineChartwiseIsomorphismDetection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.uniqueness_aux.cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq
import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_geometric_unit_iso.relative_cech_chart_section_pullback.germ

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])

/-- The map of schemes underlying the morphism of scheme stacks of a map of schemes is that map. -/
theorem preimage_homOfStrongTrans_schemeStackMap {A B : Scheme.{0}} (k : A ⟶ B) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B)
      (HodgeAtoms.schemeStackMap k)) = k := by
  rw [HodgeAtoms.schemeStackMap_def]
  change yoneda.preimage (yoneda.map k) = k
  exact yoneda.preimage_map k

/-- Isomorphic morphisms of scheme stacks are equal. -/
theorem schemeStack_hom_eq_of_iso {A B : Scheme.{0}}
    {m n : (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor} (i : m ≅ n) :
    m = n := by
  have key : ∀ m : (schemeStack A).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor,
      HodgeAtoms.schemeStackMap (yoneda.preimage
        (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj B) m)) = m := fun m => by
    rw [HodgeAtoms.schemeStackMap_def, yoneda.map_preimage]
    exact rcspbOfPresheafMapHomOfStrongTrans (A := AlgSpace.ofScheme.obj A)
      (B := AlgSpace.ofScheme.obj B) m
  rw [← key m, ← key n, preimage_homOfStrongTrans_eq_of_iso i]

/-- An étale surjective scheme chart of a scheme base is given by an étale surjective morphism
of schemes. -/
theorem exists_etale_surjective_of_schemeStack_chart {U S0 : Scheme.{0}}
    (p0 : StackInGroupoids.Hom (schemeStack U) (schemeStack S0))
    (hp0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hsurj : IsRepresentableWith (HoldsViaSome @Surjective) p0) :
    ∃ r : U ⟶ S0, Etale r ∧ Surjective r ∧ p0 = HodgeAtoms.schemeStackMap r := by
  obtain ⟨r, ⟨er⟩⟩ := exists_schemeStackMap_iso p0
  have hr : p0 = HodgeAtoms.schemeStackMap r := schemeStack_hom_eq_of_iso er
  subst hr
  refine ⟨r, etale_of_isRepresentableWith_etale_schemeStackMap r hp0, ?_, rfl⟩
  obtain ⟨Rp, hRp⟩ := hsurj.2.2 S0
    (Pseudofunctor.StrongTrans.id (schemeStack S0).toSchPseudofunctor)
  obtain ⟨πR, hπR⟩ := (holdsViaSome_iff_exists Rp.toBase).mp hRp
  let gT : πR.U ⟶ S0 := yoneda.preimage (πR.a ≫ Rp.toBase)
  have hgT : Surjective gT := hπR
  let χ : (schemeStack πR.U).toSchPseudofunctor ⟶ (schemeStack U).toSchPseudofunctor :=
    ofPresheafHom πR.a ≫ Rp.bicategoricalEquivalence.hom ≫
      TauCeti.Stack.twoFiberProduct.fst.{1, 0} (HodgeAtoms.schemeStackMap r)
        (Pseudofunctor.StrongTrans.id _)
  obtain ⟨g, ⟨eg⟩⟩ := exists_schemeStackMap_iso (S := U) (U := πR.U) χ
  have hg : χ = HodgeAtoms.schemeStackMap g := schemeStack_hom_eq_of_iso eg
  have c : χ ≫ (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor from
        HodgeAtoms.schemeStackMap r) ≅
      ofPresheafHom πR.a ≫ CategoryTheory.Pseudofunctor.ofPresheafMap.{1} Rp.toBase := by
    refine α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ (α_ _ _ _) ≪≫
      Bicategory.whiskerLeftIso _ (Bicategory.whiskerLeftIso _
        (TauCeti.Stack.twoFiberProduct.iso.{1, 0} (HodgeAtoms.schemeStackMap r)
          (Pseudofunctor.StrongTrans.id _))) ≪≫
      Bicategory.whiskerLeftIso _ ((α_ _ _ _).symm ≪≫
        Bicategory.whiskerRightIso Rp.bicategoricalEquivalenceToBase _ ≪≫ ρ_ _)
  have h := preimage_homOfStrongTrans_eq_of_iso c
  have h1 : yoneda.preimage (homOfStrongTrans (X := yoneda.obj πR.U) (Y := yoneda.obj S0)
      (χ ≫ (show (schemeStack U).toSchPseudofunctor ⟶ (schemeStack S0).toSchPseudofunctor from
        HodgeAtoms.schemeStackMap r))) = g ≫ r := by
    have h2 : χ ≫ (show (schemeStack U).toSchPseudofunctor ⟶
          (schemeStack S0).toSchPseudofunctor from HodgeAtoms.schemeStackMap r) =
        HodgeAtoms.schemeStackMap (g ≫ r) := by
      rw [hg]
      exact (schemeStackMap_comp_eq g r).symm
    rw [h2]
    exact preimage_homOfStrongTrans_schemeStackMap _
  have h3 : g ≫ r = gT := h1.symm.trans (h.trans rfl)
  have : Surjective (g ≫ r) := h3 ▸ hgT
  exact Surjective.of_comp g r

/-- For a proper flat family of curves over a scheme base and a finite locally free fibre-acyclic
module, the base change map of modules along any morphism of schemes is invertible. -/
theorem isIso_etaleSquareMate_app_of_scheme_base
    {C : StackOver ℂₛ} {S0 Z0 : Scheme.{0}}
    (tb : StackInGroupoids.Hom (schemeStack S0) (schemeStack ℂₛ))
    (π : StackOver.Hom C ⟨schemeStack S0, tb⟩)
    (hC : IsDeligneMumford C.X) (hS : IsDeligneMumford (schemeStack S0))
    (hProper : IsProperStack π.left)
    (hFlatFP : IsRepresentableWith (HoldsViaSome (@Flat ⊓ @LocallyOfFinitePresentation)) π.left)
    (hFibre : ∀ (k : Type) [Field k] [IsAlgClosed k]
      (s : StackInGroupoids.Hom (schemeStack (Spec (.of k))) (schemeStack S0)),
      ∃ (R : SpaceRep π.left s) (D : Scheme.{0}) (d : D ⟶ Spec (.of k))
        (e : R.space ≅ yoneda.obj D),
        e.hom ≫ yoneda.map d = R.toBase ∧ IsProper d ∧ topologicalKrullDim D ≤ 1 ∧
          IsZero ((Scheme.Modules.cohomologyFunctor D 1).obj (SheafOfModules.unit D.ringCatSheaf)))
    (F : ModEt[C.X]) (hF : SheafOfModules.isFiniteLocallyFree (Oet[C.X]) F)
    (hFV : StackFibreAcyclic π hC hS F)
    (f : StackInGroupoids.Hom C.X (schemeStack S0)) (hf : f = π.left)
    (zz : StackInGroupoids.Hom (schemeStack Z0) (schemeStack S0))
    (hZ : IsDeligneMumford (schemeStack Z0))
    (hP : IsDeligneMumford (twoFibreProductStack f zz))
    (p : StackInGroupoids.Hom (twoFibreProductStack f zz) C.X)
    (q : StackInGroupoids.Hom (twoFibreProductStack f zz) (schemeStack Z0))
    (hp : p = TauCeti.Stack.twoFiberProduct.fst.{1, 0} f zz)
    (hq : q = TauCeti.Stack.twoFiberProduct.snd.{1, 0} f zz)
    (γ : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (twoFibreProductStack f zz).toSchPseudofunctor)
        (G := (schemeStack S0).toSchPseudofunctor))
      (p.vcomp f) (q.vcomp zz)) :
    IsIso ((etaleSquareMate f zz p q hC hS hZ hP γ).app F) := by
  have hfM : ((moduleDirectImage (inducedEtaleRingedToposMorphism f hS hC)).obj
      F).IsQuasicoherent := by
    subst hf
    have h := (stackPushforwardFiniteAndConcentrated π hC hS hProper hFlatFP hFibre F hF hFV).1
    have := h.1
    infer_instance
  obtain ⟨U1, p0, hp0, hsurj, R0, -, 𝒱, hmodels⟩ :=
    stackEtaleSchemeCover π hC hS hProper hFlatFP hFibre
  choose Z z b hb hproj hflat hlfp hproper using hmodels
  obtain ⟨r, hr, hrs, hp0r⟩ := exists_etale_surjective_of_schemeStack_chart p0 hp0 hsurj
  obtain ⟨z1, ⟨ez⟩⟩ := exists_schemeStackMap_iso (S := S0) (U := Z0) zz
  have hzz : zz = HodgeAtoms.schemeStackMap z1 := schemeStack_hom_eq_of_iso ez
  let m := (etaleSquareMate f zz p q hC hS hZ hP γ).app F
  change IsIso m
  refine Stacks.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app m
    (P := fun V => Function.Bijective (m.val.app (op V))) ?_ (fun _ hV => hV)
  intro U
  refine ⟨{i : Σ V : AlgebraicSpaceEtaleObject (schemeStack Z0).toSchPseudofunctor, (V ⟶ U) //
      Function.Bijective (m.val.app (op i.1))},
    fun i => i.1.1, fun i => i.1.2, ?_, fun i => i.2⟩
  apply etaleTopology_sieve_mem_of_pointSurj
  · intro W g _
    exact etaleSiteHom_isEtale (schemeStack Z0) hZ g
  · intro x
    obtain ⟨W0, aU, haU⟩ := U.V.property.exists_etaleAtlas
    obtain ⟨y, hy⟩ := etaleAtlas_points_surjective aU haU x
    let pU : StackInGroupoids.Hom (schemeStack W0) (schemeStack Z0) :=
      (ofPresheafHom aU).vcomp U.v
    have hatlas : IsEtaleSpaceHom (⟨aU⟩ : AlgSpace.ofScheme.obj W0 ⟶ U.V) :=
      isEtaleSpaceHom_of_etaleAtlas _ haU
    obtain ⟨ζ, ⟨eζ⟩⟩ := exists_schemeStackMap_iso (S := Z0) (U := W0) pU
    have hζ : pU = HodgeAtoms.schemeStackMap ζ := schemeStack_hom_eq_of_iso eζ
    obtain ⟨u, hu⟩ := r.surjective (z1 (ζ y))
    haveI hJS : Scheme.JointlySurjective Scheme.etalePrecoverage :=
      Stacks.AlgebraicGeometry.Scheme.jointlySurjective_precoverage (@Etale)
    obtain ⟨i, zi, hzi⟩ := Scheme.Cover.exists_eq 𝒱 u
    have : Etale (𝒱.f i) := Scheme.Cover.map_prop 𝒱 i
    obtain ⟨Vop, hVop, hziV, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := 𝒱.X i) (x := zi) (U := ⊤) trivial
    have : IsAffine Vop.toScheme := hVop
    let c : Vop.toScheme ⟶ S0 := (Vop.ι ≫ 𝒱.f i) ≫ r
    obtain ⟨pt, hpt1, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := ζ ≫ z1) (g := c)
      y (⟨zi, hziV⟩ : Vop.toScheme) (by
        change z1 (ζ y) = r (𝒱.f i zi)
        rw [hzi, hu])
    obtain ⟨A, hA, hptA, -⟩ := exists_isAffineOpen_mem_and_subset
      (X := pullback (ζ ≫ z1) c) (x := pt) (U := ⊤) trivial
    have : IsAffine A.toScheme := hA
    have : Etale c := by dsimp only [c]; infer_instance
    let h : A.toScheme ⟶ W0 := A.ι ≫ pullback.fst (ζ ≫ z1) c
    let a : A.toScheme ⟶ Vop.toScheme := A.ι ≫ pullback.snd (ζ ≫ z1) c
    have : Etale (pullback.fst (ζ ≫ z1) c) := MorphismProperty.pullback_fst _ _ inferInstance
    have : Etale h := by dsimp only [h]; infer_instance
    have hι : IsEtaleSpaceHom (⟨yoneda.map h⟩ :
        AlgSpace.ofScheme.obj A.toScheme ⟶ AlgSpace.ofScheme.obj W0) :=
      (isEtaleSpaceHom_iff _).2 (HodgeAtoms.schemeStackMap_def h ▸
        schemeStackMap_representableEtale h)
    let φ : AlgSpace.ofScheme.obj A.toScheme ⟶ U.V :=
      (⟨yoneda.map h⟩ : AlgSpace.ofScheme.obj A.toScheme ⟶ AlgSpace.ofScheme.obj W0) ≫ ⟨aU⟩
    let t : StackInGroupoids.Hom (schemeStack A.toScheme) (schemeStack Z0) :=
      (ofPresheafHom φ.hom).vcomp U.v
    have ht : IsRepresentableWith (HoldsViaSome @Etale) t :=
      compositionRepresentableEtale _ _
        ((isEtaleSpaceHom_iff φ).1 (isEtaleSpaceHom_comp _ _ hι hatlas)) U.isEtale
    have hsq : a ≫ c = h ≫ ζ ≫ z1 := by
      simp only [a, h, Category.assoc]
      rw [pullback.condition]
    have hpUhom : homOfStrongTrans (X := yoneda.obj W0) (Y := yoneda.obj Z0) pU =
        yoneda.map ζ := by
      rw [hζ, HodgeAtoms.schemeStackMap_def]
      rfl
    have hthom : homOfStrongTrans (X := yoneda.obj A.toScheme) (Y := yoneda.obj Z0) t =
        yoneda.map h ≫ homOfStrongTrans (X := yoneda.obj W0) (Y := yoneda.obj Z0) pU := by
      apply NatTrans.ext
      funext b
      rfl
    have ht_eq : t = HodgeAtoms.schemeStackMap (h ≫ ζ) := by
      have h0 : homOfStrongTrans (X := yoneda.obj A.toScheme) (Y := yoneda.obj Z0) t =
          yoneda.map (h ≫ ζ) := by
        rw [hthom, hpUhom]
        simp only [h, yoneda.map_comp, Category.assoc]
      rw [HodgeAtoms.schemeStackMap_def, ← h0]
      exact (rcspbOfPresheafMapHomOfStrongTrans (A := AlgSpace.ofScheme.obj A.toScheme)
        (B := AlgSpace.ofScheme.obj Z0) t).symm
    have heq : (HodgeAtoms.schemeStackMap a).vcomp
          ((HodgeAtoms.schemeStackMap (Vop.ι ≫ 𝒱.f i)).vcomp p0) = t.vcomp zz := by
      rw [ht_eq, hp0r, hzz, ← schemeStackMap_comp_eq, ← schemeStackMap_comp_eq,
        ← schemeStackMap_comp_eq]
      exact congrArg HodgeAtoms.schemeStackMap hsq
    let V : AlgebraicSpaceEtaleObject (schemeStack Z0).toSchPseudofunctor :=
      ⟨AlgSpace.ofScheme.obj A.toScheme, t, ht⟩
    let k : V ⟶ U := (⟨φ, Iso.refl _⟩ : EtaleSiteHom V U)
    have := hproper i
    have := hflat i
    have := hlfp i
    have hbij : Function.Bijective (m.val.app (op V)) :=
      bijective_etaleSquareMate_app_of_cover_chart tb π hC hS hProper hFibre F hF hFV f hf hfM
        hp0 R0 (𝒱.f i) (z i) (b i) (hb i) Vop zz hZ hP p q hp hq γ a t ht (eqToIso heq)
    refine ⟨V, k, Sieve.ofArrows_mk _ _ (⟨⟨V, k⟩, hbij⟩ :
        {i : Σ V : AlgebraicSpaceEtaleObject
          (schemeStack Z0).toSchPseudofunctor, (V ⟶ U) // Function.Bijective
            (m.val.app (op i.1))}),
      schemePoint A.toScheme ⟨pt, hptA⟩, ?_⟩
    change Points.map (yoneda.map h ≫ aU) (schemePoint A.toScheme ⟨pt, hptA⟩) = x
    rw [pointsMap_comp, schemePoint_map]
    change Points.map aU (schemePoint W0 (pullback.fst (ζ ≫ z1) c pt)) = x
    rw [hpt1]
    exact hy

end HodgeAtoms.Stack
