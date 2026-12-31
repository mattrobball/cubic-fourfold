module
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_local
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import StacksFrontier.AlgebraicGeometry.Spaces.ProperChartVanishingIdealBound
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.square_zero_etale_kernel

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.data
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentKernelInSourceRing
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat.module_inverse_image_exact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.normal_chart_etale_module_preserves_monomorphisms
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import HodgeAtoms.Nodes.«def».c.square_zero_thickening.api
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseShortExact
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointZero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.evaluation_coefficient.kernel_comparison.pointLift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.inverse_image_sections_locally_pulled_back
/-!
# The étale kernel of a square-zero thickening
-/

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf CategoryTheory.Limits AlgebraicGeometry Opposite
open MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "SDM" T => algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T)
local notation "Modules" X => DifferentialStackModules X
local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))
local notation "Thickening" =>
  HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening
local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- Pullback to the inverse image ring preserves monomorphisms. -/
theorem chartInverseImage_preservesMonomorphisms
    {C D : Type u} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (f : GeometricMorphism J K) (R : Sheaf J CommRingCat.{u}) :
    (modulePullback R ((ringedInverseImage f).obj R) ⟨f, 𝟙 _⟩).PreservesMonomorphisms := by
  have := (moduleInverseImage_exact f R).1
  exact Functor.PreservesMonomorphisms.of_iso
    ((Functor.rightUnitor (moduleInverseImage f R)).symm ≪≫
      Functor.isoWhiskerLeft _ (SheafOfModules.pullbackId.{u}
        (ringCatSheaf ((ringedInverseImage f).obj R))).symm)

/-- A submodule with the sectionwise range of the structure kernel identifies with it
compatibly with the two inclusions. -/
theorem exists_iso_cotangentKernelInSourceRing_of_range
    {C : Type (u + 1)} [SmallCategory C] {τ : GrothendieckTopology C}
    [τ.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify τ AddCommGrpCat.{u + 1}] [τ.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {A B : Sheaf τ CommRingCat.{u + 1}} (φ : A ⟶ B)
    {E : SheafOfModules.{u + 1} (ringCatSheaf A)}
    (mE : E ⟶ SheafOfModules.unit (ringCatSheaf A)) [Mono mE]
    (hrange : ∀ (V : C) (a : A.obj.obj (op V)),
      φ.hom.app (op V) a = 0 ↔ a ∈ Set.range (mE.val.app (op V))) :
    ∃ e : E ≅ cotangentKernelInSourceRing φ, e.hom ≫ kernel.ι
      (SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C)
        ((sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u+1} τ).inv.app (ringCatSheaf B))) = mE := by
  set ψ := (sheafCompose τ (forget₂ CommRingCat RingCat.{u + 1})).map φ ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u + 1} τ).inv.app (ringCatSheaf B) with hψdef
  set u := SheafOfModules.unitToPushforwardObjUnit (F := 𝟭 C) ψ with hudef
  have hψapp : ∀ (V : C) (a : A.obj.obj (op V)),
      u.val.app (op V) a = (φ.hom.app (op V) a : B.obj.obj (op V)) :=
    fun V a => rfl
  have hιinj : ∀ V : C, Function.Injective ((kernel.ι u).val.app (op V)) := by
    intro V
    let G := SheafOfModules.evaluation (ringCatSheaf A) (op V)
    have hmono : Mono (G.map (kernel.ι u)) := G.map_mono _
    exact (ModuleCat.mono_iff_injective _).mp hmono
  have hφκ : ∀ (V : C) (s : (cotangentKernelInSourceRing φ).val.obj (op V)),
      φ.hom.app (op V) ((kernel.ι u).val.app (op V) s) = 0 := by
    intro V s
    rw [← hψapp V ((kernel.ι u).val.app (op V) s)]
    have hc := congrArg (fun f => f.val.app (op V) s) (kernel.condition u)
    exact hc
  have hmEu : mE ≫ u = 0 := by
    ext V s
    have h1 : u.val.app V (mE.val.app V s) = 0 := by
      rw [show u.val.app V (mE.val.app V s) = φ.hom.app V (mE.val.app V s) from
        hψapp V.unop _]
      exact (hrange V.unop _).mpr ⟨s, rfl⟩
    exact h1
  let ℓE := kernel.lift u mE hmEu
  have hℓE : ℓE ≫ kernel.ι u = mE := kernel.lift_ι u mE _
  have : Mono ℓE := mono_of_mono_fac hℓE
  have hℓEsurj : ∀ V : C, Function.Surjective (ℓE.val.app (op V)) := by
    intro V s
    obtain ⟨t, ht⟩ := (hrange V _).mp (hφκ V s)
    refine ⟨t, hιinj V ?_⟩
    have h1 : (kernel.ι u).val.app (op V) (ℓE.val.app (op V) t) =
        mE.val.app (op V) t :=
      congrArg (fun f => f.val.app (op V) t) hℓE
    exact h1.trans ht
  have : Epi ℓE := Stacks.SheafOfModules.epi_of_sectionwise_surjective ℓE
    (fun T => hℓEsurj T.unop)
  have : IsIso ℓE := isIso_of_mono_of_epi ℓE
  exact ⟨asIso ℓE, hℓE⟩

/-- The realized ideal inclusion is monic before changing to the quotient ring. -/
theorem chartCotangentIdealInclusion_mono {U P : Scheme.{u}} (i : U ⟶ P) :
    Mono (chartCotangentIdealInclusion i) := by
  have := normalChartEtaleModule_preservesMonomorphisms P
  have := chartInverseImage_preservesMonomorphisms
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).geometric (EtaleRing P)
  let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
  let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
  let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
  let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
  let j := (normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom
  have hm : Mono j := mono_comp' ((normalChartEtaleModule P).map_mono i.ker.sheafι)
    (inferInstanceAs (Mono (chartRealizationUnitIso P).hom))
  have hF : Mono (F.map j) := F.map_mono j
  exact mono_comp' hF (inferInstanceAs (Mono (chartInverseImageUnit i).hom))

/-- A pulled-back ambient function vanishing on the source belongs to the inverse image ideal. -/
theorem chartAmbientIdeal_point_lift {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    ∀ (V : AlgebraicSpaceEtaleObject (schemeStack P).toSchPseudofunctor)
      (W : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor)
      (p : (g.geometric.L.obj ((presheafToSheaf
        (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
        (yoneda.obj V))).obj.obj (op W))
      (x : (EtaleRing P).obj.obj (op V)),
      cotangentPulledBackRingSections g.geometric g.structureMap p x = 0 →
        cotangentPulledBackRingSections g.geometric (𝟙 A) p x ∈
          Set.range ((chartCotangentIdealInclusion i).val.app (op W)) := by
  intro g A V W p x hx
  have := chartCotangentIdealInclusion_mono i
  let m := chartCotangentIdealInclusion i
  obtain ⟨R, hR, hr⟩ := dmPoint_lift_affine (schemeStackMap i) (SDM P) (SDM U) V ⊤
    (GrothendieckTopology.top_mem _ _) W p
  refine Stacks.SheafOfModules.mem_range_of_locally m _ R hR ?_
  intro T f hf
  obtain ⟨Y, k, hY, -, q, hq⟩ := hr f hf
  let y := (EtaleRing P).obj.map k.op x
  have h := cotangentPulledBackRingSections_id_map_restrict g.geometric (A := EtaleRing P)
    f k p q hq.symm x
  change A.obj.map f.op (cotangentPulledBackRingSections g.geometric (𝟙 A) p x) =
    cotangentPulledBackRingSections g.geometric (𝟙 A) q y at h
  change A.obj.map f.op _ ∈ Set.range (m.val.app (op T))
  rw [h]
  refine Stacks.SheafOfModules.mem_range_of_locally m _
    _ (affineEtale_coversByProperty _ T) ?_
  rintro D d ⟨B, l, b, hB, rfl⟩
  let F := g.geometric.L.obj ((presheafToSheaf
    (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj (yoneda.obj Y))
  let r := F.obj.map b.op q
  have hb : A.obj.map b.op (cotangentPulledBackRingSections g.geometric (𝟙 A) q y) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) r y := by
    have hh := cotangentPulledBackRingSections_id_map_restrict g.geometric (A := EtaleRing P)
        b (𝟙 Y) q r (by simp [r, F]) y
    rw [op_id, CategoryTheory.Functor.map_id] at hh
    exact hh
  have hz : cotangentPulledBackRingSections g.geometric g.structureMap r y = 0 := by
    rw [(ringedInverseImage_sections_locally_pulledBack g.geometric (EtaleRing P)).2 g.structureMap r y, ← hb, ← h]
    rw [(ringedInverseImage_sections_locally_pulledBack g.geometric (EtaleRing P)).2 g.structureMap p x] at hx
    have hn {L M : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor}
        (t : M ⟶ L) (a : A.obj.obj (op L)) :
        g.structureMap.hom.app (op M) (A.obj.map t.op a) =
          (EtaleRing U).obj.map t.op (g.structureMap.hom.app (op L) a) :=
      congrArg (fun v => v a) (g.structureMap.hom.naturality t.op)
    rw [hn b, hn f, hx, map_zero, map_zero]
  obtain ⟨z, hz'⟩ := chartAmbientIdeal_affine_lift i Y B hY hB r y hz
  refine ⟨((Sheaf.modulePullback _ A (⟨g.geometric, 𝟙 A⟩ : RingedToposMorphism (EtaleRing P) A)).obj
    ((normalChartEtaleModule P).obj i.ker.sheaf)).val.map l.op z, ?_⟩
  refine (congrArg (fun a => a z) (m.val.naturality l.op)).trans ?_
  change A.obj.map l.op (m.val.app (op B) z) = A.obj.map (l ≫ b).op _
  change m.val.app (op B) z = _ at hz'
  rw [hz']
  rw [← hb, op_comp, CategoryTheory.Functor.map_comp, CommRingCat.comp_apply]

/-- On a closed immersion, a section of the inverse image vanishes on the source
exactly when it comes from the ambient ideal. -/
theorem chartCotangentIdealInclusion_range {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    ∀ V, ∀ a : A.obj.obj (op V), g.structureMap.hom.app (op V) a = 0 ↔
      a ∈ Set.range ((chartCotangentIdealInclusion i).val.app (op V)) := by
  intro hP hU g A
  refine inverseImageIdeal_range_of_points g ((normalChartEtaleModule P).obj i.ker.sheaf)
    (chartCotangentIdealInclusion i) (chartCotangentIdealInclusion_mono i) ?_
    (chartAmbientIdeal_point_lift i)
  intro V W p x
  let v : RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
  let j := (normalChartEtaleModule P).map i.ker.sheafι ≫ (chartRealizationUnitIso P).hom
  have h : (chartCotangentIdealInclusion i).val.app (op W)
      (modulePullbackPointValue v _ p x) =
      cotangentPulledBackRingSections g.geometric (𝟙 A) p (j.val.app (op V) x) :=
    modulePullback_toUnit_point v j p x
  rw [h, ← (ringedInverseImage_sections_locally_pulledBack g.geometric (EtaleRing P)).2
    g.structureMap p (j.val.app (op V) x)]
  exact chartAmbientIdeal_point_zero i V W p x

/-- The inverse-image ideal gives the source-ring kernel for any closed immersion. -/
theorem exists_chartCotangentKernelComparison_of_isClosedImmersion
    {U P : Scheme.{u}} (i : U ⟶ P) [IsClosedImmersion i] :
    ∃ k, isChartCotangentKernelComparison i k := by
  have := chartCotangentIdealInclusion_mono i
  obtain ⟨e, he⟩ := exists_iso_cotangentKernelInSourceRing_of_range
    (inducedEtaleRingedToposMorphism (schemeStackMap i) (SDM P) (SDM U)).structureMap
    (chartCotangentIdealInclusion i) (chartCotangentIdealInclusion_range i)
  refine ⟨e, ?_⟩
  exact he

/-- For a square-zero thickening, the kernel of the map of structure sheaves on the small étale
site is the realization of the ideal sheaf of the thickening. -/
theorem exists_chartCotangentKernelComparison {T T' : Scheme.{u}} (i : T ⟶ T')
    (hi : Thickening i) :
    ∃ k, isChartCotangentKernelComparison i k := by
  have := ((HodgeAtoms.Nodes.«def».c.square_zero_thickening.isSquareZeroThickening_iff i).mp hi).1
  exact exists_chartCotangentKernelComparison_of_isClosedImmersion i

end HodgeAtoms.Stack
