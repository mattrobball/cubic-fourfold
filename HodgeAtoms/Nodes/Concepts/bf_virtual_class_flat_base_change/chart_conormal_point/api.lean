module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_conormal_ends_public.isChartEtaleModuleComparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_point_section
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generator_kernel.api
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.chart_generator_ideal.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child2_epsilon.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Sheaf Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

namespace HodgeAtoms.Stack

universe u

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

set_option quotPrecheck false in
local notation "OpenAt" P:arg W:arg =>
  let Y := (schemeStack P).toSchPseudofunctor
  let chart := ((schemeEtaleComparisonFunctor P).obj (Scheme.Etale.mk (𝟙 P))).object
  (zariskiRestrictionSiteFunctor Y P chart.v chart.isEtale).obj W

set_option backward.isDefEq.respectTransparency false in
/-- Free-variable variant of `cotangentKernelValue_point_of_inclusion` using monoidal unit
notation `𝟙_` as the codomain of the ideal inclusion. -/
theorem cotangentKernelValue_point_of_inclusion_unit
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (g : Sheaf.RingedToposMorphism R S) (I : SheafOfModules.{u+1} (ringCatSheaf R)) :
    let A := (Sheaf.ringedInverseImage g.geometric).obj R
    let v : Sheaf.RingedToposMorphism R A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ v
    let ψ := (sheafCompose _ (forget₂ CommRingCat RingCat.{u+1})).map g.structureMap ≫
      (Functor.sheafPushforwardContinuousId RingCat.{u+1} _).inv.app (ringCatSheaf S)
    let L := cotangentKernelInSourceRing.{u+1} g.structureMap
    letI := Sheaf.modulePullbackMonoidal R A v
    ∀ (k : F.obj I ≅ L) (j : I ⟶ 𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R))),
      k.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit.{u+1} (F := 𝟭 _) ψ) =
        F.map j ≫ Functor.OplaxMonoidal.η F →
      ∀ {V : C} {W : D}
        (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op W))
        (x : I.val.obj (op V)),
        cotangentKernelSectionValue g.structureMap
            (k.hom.val.app (op W) (modulePullbackPointValue v I p x)) =
          cotangentPulledBackRingSections g.geometric (𝟙 A) p (j.val.app (op V) x) := by
  intro A v F ψ L k j he V W p x
  exact cotangentKernelValue_point_of_inclusion g I k j he p x

set_option backward.isDefEq.respectTransparency false in
/-- On a scheme `P`, evaluating an étale module morphism `f : A ⟶ B` on a transported
Zariski-direct-image section agrees with transporting the direct image of `f` on that section. -/
theorem etaleZariski_directImage_cast_map (P : Scheme.{u})
    {A B : SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))} (f : A ⟶ B)
    (W : P.Opens)
    (y : ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).obj A).val.obj
      (op (AsSmall.equiv.functor.obj W))) :
    f.val.app (op (OpenAt P W)) (cast (etaleZariskiDirectImage_obj_eq_top P A W) y) =
      cast (etaleZariskiDirectImage_obj_eq_top P B W)
        (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map f).val.app
          (op (AsSmall.equiv.functor.obj W)) y) := by
  have h1 := etaleZariski_directImage_map_app P f W y
  have h2 := moduleDirectImage_map_app (etaleZariskiRingedToposMorphism P) f
    (op (AsSmall.equiv.functor.obj W)) y
  have h3 := congrArg (cast (etaleZariskiDirectImage_obj_eq_top P B W)) (h2.trans h1)
  have hcast_symm : ∀ {α β : Type (u+1)} (e : α = β) (z : β),
      cast e (cast e.symm z) = z := by
    intro α β e z
    cases e
    rfl
  rw [hcast_symm] at h3
  exact h3.symm

set_option backward.isDefEq.respectTransparency false in
/-- Transporting the lax monoidal unit of the étale-to-Zariski module direct image along
`etaleZariskiDirectImage_obj_eq_top` recovers `moduleDirectImageRingMap`. -/
theorem cast_etaleZariski_laxMonoidalEpsilon (P : Scheme.{u}) (W : P.Opens)
    (r : (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf (zariskiLiftedCommRingSheaf.{u,u+1} P).1))).val.obj
      (op (AsSmall.equiv.functor.obj W))) :
    cast (etaleZariskiDirectImage_obj_eq_top P
      (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))) W)
      ((Sheaf.moduleDirectImageLaxMonoidalEpsilon (etaleZariskiRingedToposMorphism P)).val.app
        (op (AsSmall.equiv.functor.obj W)) r) =
      ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom r := by
  have hforget := CategoryTheory.Sheaf.moduleDirectImageLaxMonoidalEpsilon_forget_app
    (R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1) (S := EtaleRing P)
    (etaleZariskiRingedToposMorphism P) (op (AsSmall.equiv.functor.obj W)) r
  rw [← moduleDirectImageRingMap_def] at hforget
  exact hforget

set_option backward.isDefEq.respectTransparency false in
/-- The oplax monoidal unit of `Sheaf.modulePullback` is the inverse adjoint of the lax monoidal
unit of `Sheaf.moduleDirectImage`. -/
theorem modulePullback_eta_eq
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasWeakSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (g : Sheaf.RingedToposMorphism R S) :
    letI := Sheaf.modulePullbackMonoidal R S g
    Functor.OplaxMonoidal.η (Sheaf.modulePullback.{u+1} R S g) =
      ((Sheaf.modulePullbackDirectImageAdjunction.{u+1} R S g).homEquiv _ _).symm
        (Sheaf.moduleDirectImageLaxMonoidalEpsilon g) := rfl

attribute [local irreducible] Sheaf.modulePullback Sheaf.modulePullbackDirectImageAdjunction

set_option backward.isDefEq.respectTransparency false in
/-- Instance-independent sectionwise double-adjunction evaluation for the canonical map to the
monoidal unit. -/
theorem chartUnit_doubleAdjunction_inst
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {j0₁ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})}
    {j1₁ : HasWeakSheafify J AddCommGrpCat.{u+1}}
    {j2₁ : J.WEqualsLocallyBijective AddCommGrpCat.{u+1}}
    {k0₁ : K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})}
    {k1₁ : HasWeakSheafify K AddCommGrpCat.{u+1}}
    {k2₁ : K.WEqualsLocallyBijective AddCommGrpCat.{u+1}}
    [j0₂ : J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [j1₂ : HasWeakSheafify J AddCommGrpCat.{u+1}]
    [j2₂ : J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [k0₂ : K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [k1₂ : HasWeakSheafify K AddCommGrpCat.{u+1}]
    [k2₂ : K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {R : Sheaf J CommRingCat.{u+1}} {S : Sheaf K CommRingCat.{u+1}}
    (g : Sheaf.RingedToposMorphism R S)
    {M₁ : PresheafOfModules.{u+1} (@ringCatSheaf _ _ _ R j0₁).obj}
    {M₂ : PresheafOfModules.{u+1} (ringCatSheaf R).obj}
    (ι : M₂ ⟶ (SheafOfModules.forget (ringCatSheaf R) ⋙
      PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj
      (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R))))
    (X : Cᵒᵖ) {s₁ : M₁.obj X} (s₂ : M₂.obj X) :
    let a₁ := @PresheafOfModules.sheafificationAdjunction _ _ J _ (@ringCatSheaf _ _ _ R j0₁)
      (𝟙 (@ringCatSheaf _ _ _ R j0₁).obj) _ _ j2₁ j1₁
    let b₁ := @Sheaf.modulePullbackDirectImageAdjunction _ _ _ _ J K j0₁ k0₁ k1₁ k2₁ R S g
    let a₂ := PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 (ringCatSheaf R).obj)
    let b₂ := Sheaf.modulePullbackDirectImageAdjunction.{u+1} R S g
    let F₂ := PresheafOfModules.sheafification.{u+1} (𝟙 (ringCatSheaf R).obj)
    let L₂ := Sheaf.modulePullback.{u+1} R S g
    let f₂ : L₂.obj (F₂.obj M₂) ⟶ 𝟙_ (SheafOfModules.{u+1} (ringCatSheaf S)) :=
      L₂.map (F₂.map ι) ≫
        L₂.map (a₂.counit.app (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R)))) ≫
        (b₂.homEquiv _ _).symm (Sheaf.moduleDirectImageLaxMonoidalEpsilon g)
    ∀ (y : ((Sheaf.moduleDirectImage g).obj (L₂.obj (F₂.obj M₂))).val.obj X),
      HEq ((a₁.homEquiv M₁ _ (b₁.homEquiv _ _ (𝟙 _))).app X s₁) y →
      HEq M₁ M₂ → HEq s₁ s₂ →
      ((Sheaf.moduleDirectImage g).map f₂).val.app X y =
        (Sheaf.moduleDirectImageLaxMonoidalEpsilon g).val.app X (ι.app X s₂) := by
  intro a₁ b₁ a₂ b₂ F₂ L₂ f₂ y hy hM hs
  have hj0 : j0₁ = j0₂ := Subsingleton.elim _ _
  have hj1 : j1₁ = j1₂ := Subsingleton.elim _ _
  have hj2 : j2₁ = j2₂ := Subsingleton.elim _ _
  have hk0 : k0₁ = k0₂ := Subsingleton.elim _ _
  have hk1 : k1₁ = k1₂ := Subsingleton.elim _ _
  have hk2 : k2₁ = k2₂ := Subsingleton.elim _ _
  subst hj0 hj1 hj2 hk0 hk1 hk2
  cases eq_of_heq hM
  cases eq_of_heq hs
  cases eq_of_heq hy
  have h := chartUnit_doubleAdjunction a₁ b₁ ι (Sheaf.moduleDirectImageLaxMonoidalEpsilon g)
  have happ := congrArg (fun k => k.app X s₁) h
  rw [PresheafOfModules.comp_app, PresheafOfModules.comp_app] at happ
  exact happ

set_option backward.isDefEq.respectTransparency false in
/-- The canonical étale ideal inclusion on `P` associated to a morphism `i : U ⟶ P`,
mapping the étale realization of the kernel ideal sheaf into the monoidal unit module sheaf. -/
def chartIdealInclusion {U P : Scheme.{u}} (i : U ⟶ P) :
    (normalChartEtaleModule P).obj i.ker.sheaf ⟶
      𝟙_ (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P))) :=
  let R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1
  let ε := etaleZariskiRingedToposMorphism P
  let S := EtaleRing P
  let L := Sheaf.modulePullback.{u+1} R S ε
  let F := PresheafOfModules.sheafification.{u+1} (𝟙 (ringCatSheaf R).obj)
  let a := PresheafOfModules.sheafificationAdjunction.{u+1} (𝟙 (ringCatSheaf R).obj)
  let b := Sheaf.modulePullbackDirectImageAdjunction.{u+1} R S ε
  let ι : (nativeZariskiPresheafLift P).obj i.ker.sheaf ⟶
      (SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj
        (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R))) :=
    (nativeZariskiPresheafLift P).map i.ker.sheafι
  L.map (F.map ι) ≫
    L.map (a.counit.app (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R)))) ≫
    (b.homEquiv _ _).symm (Sheaf.moduleDirectImageLaxMonoidalEpsilon ε)

section DirectImageSection

attribute [local irreducible] etaleZariskiRingedToposMorphism structureSheafCommRing
  Sheaf.moduleDirectImage

set_option backward.isDefEq.respectTransparency false in
/-- On the Zariski direct image, `chartIdealInclusion` sends the model section of an ideal element
to the lax monoidal unit applied to that ideal element. -/
theorem chartIdealInclusion_directImage_section {U P : Scheme.{u}} (i : U ⟶ P)
    (model : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
      schemeEtaleZariskiModulePresheaf P ((normalChartEtaleModule P).obj i.ker.sheaf))
    (hE : isChartEtaleModuleComparison P i.ker.sheaf
      ((normalChartEtaleModule P).obj i.ker.sheaf) model (𝟙 _))
    (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)) :
    ((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
      (chartIdealInclusion i)).val.app (op (AsSmall.equiv.functor.obj W))
      (model.hom.app (op W) (ULift.up x)) =
      (Sheaf.moduleDirectImageLaxMonoidalEpsilon (etaleZariskiRingedToposMorphism P)).val.app
        (op (AsSmall.equiv.functor.obj W)) (ULift.up (i.ker.sheafι.val.app (op W) x)) := by
  let R := (zariskiLiftedCommRingSheaf.{u,u+1} P).1
  let ε := etaleZariskiRingedToposMorphism P
  let N := i.ker.sheaf
  let X0 : (AsSmall.{u+1} P.Opens)ᵒᵖ := op (AsSmall.equiv.functor.obj W)
  let ι : (nativeZariskiPresheafLift P).obj N ⟶
      (SheafOfModules.forget (ringCatSheaf R) ⋙
        PresheafOfModules.restrictScalars (𝟙 (ringCatSheaf R).obj)).obj
        (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf R))) :=
    (nativeZariskiPresheafLift P).map i.ker.sheafι
  have hEsec : (chartEtaleAdjointMap P N ((normalChartEtaleModule P).obj N) (𝟙 _)).app X0
      (ULift.up x) = model.hom.app (op W) (ULift.up x) := hE W x
  unfold chartEtaleAdjointMap at hEsec
  unfold chartIdealInclusion
  exact chartUnit_doubleAdjunction_inst ε ι X0 (ULift.up x)
    (model.hom.app (op W) (ULift.up x)) (heq_of_eq hEsec) HEq.rfl HEq.rfl

end DirectImageSection

set_option backward.isDefEq.respectTransparency false in
/-- On an ideal section of a scheme, the étale ideal inclusion of the canonical
realization evaluates to the Zariski-to-étale ring map of the section. -/
theorem chartIdealInclusion_section {U P : Scheme.{u}} (i : U ⟶ P)
    (model : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
      schemeEtaleZariskiModulePresheaf P ((normalChartEtaleModule P).obj i.ker.sheaf))
    (hE : isChartEtaleModuleComparison P i.ker.sheaf
      ((normalChartEtaleModule P).obj i.ker.sheaf) model (𝟙 _))
    (W : P.Opens) (x : i.ker.sheaf.val.obj (op W)) :
    (chartIdealInclusion i).val.app (op (OpenAt P W))
        (cast (etaleZariskiDirectImage_obj_eq_top P
          ((normalChartEtaleModule P).obj i.ker.sheaf) W)
          (model.hom.app (op W) (ULift.up x))) =
      ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
        (op (AsSmall.equiv.functor.obj W))).hom
        (ULift.up (i.ker.sheafι.val.app (op W) x)) := by
  calc
    (chartIdealInclusion i).val.app (op (OpenAt P W))
        (cast (etaleZariskiDirectImage_obj_eq_top P
          ((normalChartEtaleModule P).obj i.ker.sheaf) W)
          (model.hom.app (op W) (ULift.up x)))
      = cast (etaleZariskiDirectImage_obj_eq_top P
          (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))) W)
          (((Sheaf.moduleDirectImage (etaleZariskiRingedToposMorphism P)).map
            (chartIdealInclusion i)).val.app (op (AsSmall.equiv.functor.obj W))
            (model.hom.app (op W) (ULift.up x))) :=
          etaleZariski_directImage_cast_map P (chartIdealInclusion i) W
            (model.hom.app (op W) (ULift.up x))
    _ = cast (etaleZariskiDirectImage_obj_eq_top P
          (𝟙_ (SheafOfModules.{u+1} (ringCatSheaf (EtaleRing P)))) W)
          ((Sheaf.moduleDirectImageLaxMonoidalEpsilon (etaleZariskiRingedToposMorphism P)).val.app
            (op (AsSmall.equiv.functor.obj W)) (ULift.up (i.ker.sheafι.val.app (op W) x))) := by
          congr 1
          exact chartIdealInclusion_directImage_section i model hE W x
    _ = ((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
          (op (AsSmall.equiv.functor.obj W))).hom (ULift.up (i.ker.sheafι.val.app (op W) x)) :=
          cast_etaleZariski_laxMonoidalEpsilon P W (ULift.up (i.ker.sheafι.val.app (op W) x))

set_option backward.isDefEq.respectTransparency false in
/-- The chart cotangent ideal inclusion factors as the inverse-image pullback of the canonical
étale ideal inclusion followed by the oplax monoidal unit. -/
theorem chartCotangentIdealInclusion_eq {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    letI := Sheaf.modulePullbackMonoidal (EtaleRing P) A inverseImage
    chartCotangentIdealInclusion i = F.map (chartIdealInclusion i) ≫ Functor.OplaxMonoidal.η F := by
  intro hP hU g A inverseImage F
  let _ := Sheaf.modulePullbackMonoidal (EtaleRing P) A inverseImage
  unfold chartCotangentIdealInclusion chartRealizationUnitIso chartInverseImageUnit
    chartIdealInclusion
  dsimp only [F, inverseImage, A, g, hP, hU, normalChartEtaleModule, Functor.comp_map]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.Monoidal.εIso_inv]
  refine congrArg (fun t => F.map t ≫ Functor.OplaxMonoidal.η F) ?_
  rw [TauCeti.SheafOfModules.sheafificationUnitIso_hom (zariskiLiftedCommRingSheaf.{u,u+1} P).1,
    modulePullback_eta_eq (etaleZariskiRingedToposMorphism P)]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Under a chart cotangent kernel comparison and étale realization of the ideal sheaf,
the kernel value of the pulled-back ideal section is the pulled-back ring section of the
Zariski-to-étale ideal element. -/
theorem cotangentKernelValue_of_isChartCotangentKernelComparison {U P : Scheme.{u}} (i : U ⟶ P) :
    let hP := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P)
    let hU := algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)
    let g := inducedEtaleRingedToposMorphism (schemeStackMap i) hP hU
    let A := (Sheaf.ringedInverseImage g.geometric).obj (EtaleRing P)
    let inverseImage : Sheaf.RingedToposMorphism (EtaleRing P) A := ⟨g.geometric, 𝟙 A⟩
    let F := Sheaf.modulePullback.{u+1} _ _ inverseImage
    let IE := (normalChartEtaleModule P).obj i.ker.sheaf
    let K := cotangentKernelInSourceRing.{u+1} g.structureMap
    ∀ (rP : uliftModulePresheaf.{u+1} P.ringCatSheaf.obj i.ker.sheaf.val ≅
        schemeEtaleZariskiModulePresheaf P IE)
      (k : F.obj IE ≅ K),
      isChartEtaleModuleComparison P i.ker.sheaf IE rP (𝟙 _) →
      isChartCotangentKernelComparison i k →
      ∀ (W : P.Opens) (x : i.ker.sheaf.val.obj (op W))
        {U₀ : AlgebraicSpaceEtaleObject (schemeStack U).toSchPseudofunctor}
        (p : (g.geometric.L.obj ((presheafToSheaf
          (etaleTopology (schemeStack P).toSchPseudofunctor) (Type (u+1))).obj
          (yoneda.obj (OpenAt P W)))).obj.obj (op U₀)),
        cotangentKernelSectionValue g.structureMap
          (k.hom.val.app (op U₀)
            (modulePullbackPointValue inverseImage IE p
              (cast (etaleZariskiDirectImage_obj_eq_top P IE W) (rP.hom.app (op W) (ULift.up x))))) =
          cotangentPulledBackRingSections g.geometric (𝟙 A) p
            (((moduleDirectImageRingMap (etaleZariskiRingedToposMorphism P)).hom.app
              (op (AsSmall.equiv.functor.obj W))).hom
              (ULift.up (i.ker.sheafι.val.app (op W) x))) := by
  refine fun rP k hE hk W x U₀ p => ?_
  unfold isChartCotangentKernelComparison at hk
  rw [chartCotangentIdealInclusion_eq i] at hk
  have hval := cotangentKernelValue_point_of_inclusion_unit
    (inducedEtaleRingedToposMorphism (schemeStackMap i)
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj P))
      (algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj U)))
    ((normalChartEtaleModule P).obj i.ker.sheaf) k (chartIdealInclusion i) hk p
    (cast (etaleZariskiDirectImage_obj_eq_top P ((normalChartEtaleModule P).obj i.ker.sheaf) W)
      (rP.hom.app (op W) (ULift.up x)))
  have hsec := chartIdealInclusion_section i rP hE W x
  exact hval.trans (congrArg (cotangentPulledBackRingSections _ (𝟙 _) p) hsec)

end HodgeAtoms.Stack
