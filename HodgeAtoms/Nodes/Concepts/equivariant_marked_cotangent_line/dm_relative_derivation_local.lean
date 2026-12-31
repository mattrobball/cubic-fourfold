module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_values
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_descent_tools
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_chart_exists
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.dm_relative_derivation_chart_unique
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_morphism.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_ring_map_toSheafify_app
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.sectionwise_value.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.small_chart_family
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.etale_differentials_finite_locally_free_of_zariski
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_comparison_exists.presheaf_realization_derivation

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
  TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Over a point `a` of the inverse image of `V`, pulling functions back along `a` is pullback of
global functions along the section pair attached to `a`. -/
theorem dmPulledRing_sectionPair {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z)) :
    ∃ sp : ((sectionPairFunctor g hX hX').obj V).obj.obj (op Z),
      ∀ s : globalFunctions V.V.obj,
        cotangentPulledBackRingSections
            (inducedEtaleRingedToposMorphism g hX hX').geometric
            (inducedEtaleRingedToposMorphism g hX hX').structureMap a
            (((toSheafify (etaleTopology X.toSchPseudofunctor)
              (structurePresheaf X.toSchPseudofunctor)).app (op V)).hom s) =
          ((toSheafify (etaleTopology X'.toSchPseudofunctor)
            (structurePresheaf X'.toSchPseudofunctor)).app (op Z)).hom
              (globalFunctionsMap sp.1.hom s) := by
  obtain ⟨ι, hι, _⟩ := exists_sheafifiedRepresentableIso_inducedEtale g hX hX'
  let sp : ((sectionPairFunctor g hX hX').obj V).obj.obj (op Z) := (ι.hom.app V).hom.app (op Z) a
  have ha : (ι.inv.app V).hom.app (op Z) sp = a :=
    congrArg (fun m : (yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
        (inducedEtaleGeometricMorphism g hX hX').L).obj V ⟶
          (yoneda ⋙ presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1)) ⋙
            (inducedEtaleGeometricMorphism g hX hX').L).obj V => m.hom.app (op Z) a)
      (ι.hom_inv_id_app V)
  refine ⟨sp, fun s => ?_⟩
  rw [← ha]
  refine (evaluateDirectImageSection_ring _ _ _ _).symm.trans ?_
  have hu := HodgeAtoms.Stack.EtaleDiffLF.inducedEtale_unit_comp_structureMap_public g hX hX'
  rw [Adjunction.homEquiv_unit]
  erw [hu, structureSheafRingMap_toSheafify_app]
  exact (hι V (sectionwiseValue g hX hX' V s) Z sp).trans
    (sectionwiseValue_hom_app_apply g hX hX' V s (op Z) sp)

/-- A point of the inverse image of `V` locally lifts to affine objects lying in a given covering
sieve of `V`. -/
theorem dmPoint_lift_affine {X X' : StackInGroupoids.{u}} (g : StackInGroupoids.Hom X' X)
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (S : Sieve V)
    (hS : S ∈ etaleTopology X.toSchPseudofunctor V)
    (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)
    (a : ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
        ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z)) :
    ∃ R ∈ etaleTopology X'.toSchPseudofunctor Z,
      ∀ ⦃T : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor⦄ (k : T ⟶ Z), R k →
        ∃ (W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (m : W ⟶ V),
          IsAffineEtaleObject W ∧ S m ∧
          ∃ a' : ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
                (yoneda.obj W))).obj.obj (op T),
            ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.map
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
                (yoneda.map m))).hom.app (op T) a' =
            ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.obj
              ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).obj
                (yoneda.obj V))).obj.map k.op a := by
  let S' : Sieve V := Sieve.generate fun W m => IsAffineEtaleObject W ∧ S m
  have hS' : S' ∈ etaleTopology X.toSchPseudofunctor V := by
    refine (etaleTopology X.toSchPseudofunctor).transitive hS S' fun W f hf => ?_
    refine (etaleTopology X.toSchPseudofunctor).superset_covering ?_
      (affineEtale_coversByProperty X.toSchPseudofunctor W)
    rintro W' k ⟨W₀, m, k₀, hW₀, rfl⟩
    exact ⟨W₀, m, k₀ ≫ f, ⟨hW₀, S.downward_closed hf k₀⟩, (Category.assoc _ _ _).symm⟩
  obtain ⟨R, hR, h⟩ := inverseImage_representable_locally_lifts
    (inducedEtaleRingedToposMorphism g hX hX').geometric hS' a
  refine ⟨R, hR, fun T k hk => ?_⟩
  obtain ⟨V', m', ⟨W, k₀, m, ⟨hW, hm⟩, rfl⟩, p', hp'⟩ := h k hk
  refine ⟨W, m, hW, hm, ((inducedEtaleRingedToposMorphism g hX hX').geometric.L.map
    ((presheafToSheaf (etaleTopology X.toSchPseudofunctor) (Type (u + 1))).map
      (yoneda.map k₀))).hom.app (op T) p', ?_⟩
  rw [← hp']
  simp only [Functor.map_comp]
  rfl

/-- Restricting a change of chart along an isomorphism of presheaves. -/
private def dmChartCellCancel {Y : SchPseudofunctor.{u}} {Q₁ Q₂ Q₃ : Scheme.{u}ᵒᵖ ⥤ Type u}
    (a : Q₁ ⟶ Q₂) (e : Q₂ ≅ Q₃) (c : Pseudofunctor.ofPresheaf.{u + 1} Q₂ ⟶ Y) :
    ofPresheafHom (a ≫ e.hom) ≫ (ofPresheafHom e.inv ≫ c) ≅ ofPresheafHom a ≫ c :=
  (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso
    ((Pseudofunctor.ofPresheafMapComp.{u + 1} _ _).symm ≪≫
      eqToIso (congrArg ofPresheafHom (by simp))) c

/-- Precomposing a two-cell of charts with a morphism of presheaves. -/
private def dmChartCellComp {Y Y' : SchPseudofunctor.{u}} {Q₁ Q₂ Q₃ : Scheme.{u}ᵒᵖ ⥤ Type u}
    (a : Q₁ ⟶ Q₂) (b : Q₂ ⟶ Q₃) (c : Pseudofunctor.ofPresheaf.{u + 1} Q₃ ⟶ Y)
    (t : Pseudofunctor.ofPresheaf.{u + 1} Q₂ ⟶ Y') (g : Y' ⟶ Y)
    (i : ofPresheafHom b ≫ c ≅ t ≫ g) :
    ofPresheafHom (a ≫ b) ≫ c ≅ (ofPresheafHom a ≫ t) ≫ g :=
  Bicategory.whiskerRightIso (Pseudofunctor.ofPresheafMapComp.{u + 1} a b) c ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ i ≪≫
    (Bicategory.associator _ _ _).symm

/-- Pullback of global functions of affine charts along a map of the underlying schemes. -/
private theorem dmChartRing_symm_appTop {A F : Scheme.{u}} {W V : Scheme.{u}ᵒᵖ ⥤ Type u}
    (e : yoneda.obj A ≅ W) (f : yoneda.obj F ≅ V) (χ : A ⟶ F) (ρ : W ⟶ V)
    (hρ : yoneda.map χ = e.hom ≫ ρ ≫ f.inv) (b : Γ(F, ⊤)) :
    (globalFunctionsEquivOfIso e.symm).symm (χ.appTop.hom b) =
      globalFunctionsMap ρ ((globalFunctionsEquivOfIso f.symm).symm b) := by
  have hf : (globalFunctionsEquivOfIso f.symm).symm b =
      globalFunctionsMap f.inv ((representedGlobalSectionsEvaluation F).symm b) := by
    apply (globalFunctionsEquivOfIso f.symm).injective
    rw [RingEquiv.apply_symm_apply, globalFunctionsEquivOfIso_apply,
      globalFunctionsMap_comp_apply]
    change b = representedGlobalSectionsEvaluation F (globalFunctionsMap (f.hom ≫ f.inv)
      ((representedGlobalSectionsEvaluation F).symm b))
    rw [f.hom_inv_id, globalFunctionsMap_id_apply, RingEquiv.apply_symm_apply]
  apply (globalFunctionsEquivOfIso e.symm).injective
  rw [RingEquiv.apply_symm_apply, globalFunctionsEquivOfIso_apply, hf,
    globalFunctionsMap_comp_apply, globalFunctionsMap_comp_apply]
  change χ.appTop.hom b = representedGlobalSectionsEvaluation A
    (globalFunctionsMap (e.hom ≫ ρ ≫ f.inv)
      ((representedGlobalSectionsEvaluation F).symm b))
  rw [← hρ, representedGlobalSectionsEvaluation_transport, RingEquiv.apply_symm_apply]

/-- The ring of an object of the small étale site is the ring of global functions. -/
private def dmStructureRingEquiv (X : StackInGroupoids.{u})
    (Z : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) :
    globalFunctions Z.V.obj ≃+*
      (structureSheafCommRing X.toSchPseudofunctor).obj.obj (op Z) :=
  have := isIso_toSheafify_structurePresheaf X
  (asIso ((toSheafify (etaleTopology X.toSchPseudofunctor)
    (structurePresheaf X.toSchPseudofunctor)).app (op Z))).commRingCatIsoToRingEquiv

variable {X Y X' Y' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (hX' : IsDeligneMumford X') (hY' : IsDeligneMumford Y')
    {p : StackInGroupoids.Hom Y X} {p' : StackInGroupoids.Hom Y' X'}
    {f : StackInGroupoids.Hom X' X} {g : StackInGroupoids.Hom Y' Y}
    (cart : IsTwoCartesian g p' p f)

set_option quotPrecheck false in
local notation "𝔐" =>
  (show PresheafOfModulesOfCommRing (structureSheafCommRing Y'.toSchPseudofunctor).obj from
    ((dmModulePullback g hY hY').obj
      (sheafDifferentialPair (inducedEtaleRingedToposMorphism p hX hY).structureMap).1).val)

include hX cart in
/-- A derivation on an affine étale object of the fibre product which kills the functions of an
affine chart of `Y` and of an affine chart of `X'` vanishes. -/
theorem dmSquareDerivation_eq_zero
    (Z : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (hZ : IsAffineEtaleObject Z)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z))
    (E : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (hE : IsAffineEtaleObject E)
    (sq : ((sectionPairFunctor p' hX' hY').obj E).obj.obj (op Z))
    {M : Type*} [AddCommGroup M]
    [Module ((structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z)) M]
    (δ : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) →+ M)
    (hmul : ∀ s t, δ (s * t) = s • δ t + t • δ s)
    (hδV : ∀ b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V),
      δ (cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism g hY hY').geometric
        (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) = 0)
    (hδE : ∀ e : globalFunctions E.V.obj,
      δ (((toSheafify (etaleTopology Y'.toSchPseudofunctor)
        (structurePresheaf Y'.toSchPseudofunctor)).app (op Z)).hom
          (globalFunctionsMap sq.1.hom e)) = 0) :
    δ = 0 := by
  obtain ⟨A, hA, ⟨i⟩⟩ := (isAffineEtaleObject_iff Z).1 hZ
  obtain ⟨B, hB, ⟨j⟩⟩ := (isAffineEtaleObject_iff V).1 hV
  obtain ⟨F, hF, ⟨k⟩⟩ := (isAffineEtaleObject_iff E).1 hE
  let eZ : yoneda.obj A ≅ Z.V.obj := (ObjectProperty.ι _).mapIso i.symm
  let eV : yoneda.obj B ≅ V.V.obj := (ObjectProperty.ι _).mapIso j.symm
  let eE : yoneda.obj F ≅ E.V.obj := (ObjectProperty.ι _).mapIso k.symm
  obtain ⟨sp, hsp⟩ := dmPulledRing_sectionPair g hY hY' V Z a
  let w := etaleRestrict Z i.inv (iso_isEtaleSpaceHom i.symm)
  let v := etaleRestrict V j.inv (iso_isEtaleSpaceHom j.symm)
  let c := etaleRestrict E k.inv (iso_isEtaleSpaceHom k.symm)
  let φ : A ⟶ B := yoneda.preimage (eZ.hom ≫ sp.1.hom ≫ eV.inv)
  let ψ : A ⟶ F := yoneda.preimage (eZ.hom ≫ sq.1.hom ≫ eE.inv)
  have hφ : yoneda.map φ = eZ.hom ≫ sp.1.hom ≫ eV.inv := yoneda.map_preimage _
  have hψ : yoneda.map ψ = eZ.hom ≫ sq.1.hom ≫ eE.inv := yoneda.map_preimage _
  have α : @Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v.v) (w.v.vcomp g) := by
    refine eqToIso (congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m v.v)
      ((HodgeAtoms.schemeStackMap_def φ).trans (congrArg ofPresheafHom
        (hφ.trans (Category.assoc _ _ _).symm)))) ≪≫ ?_
    exact dmChartCellCancel (eZ.hom ≫ sp.1.hom) eV.symm V.v ≪≫
      dmChartCellComp eZ.hom sp.1.hom V.v Z.v g sp.2
  have β : @Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap ψ).vcomp c.v) (w.v.vcomp p') := by
    refine eqToIso (congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m c.v)
      ((HodgeAtoms.schemeStackMap_def ψ).trans (congrArg ofPresheafHom
        (hψ.trans (Category.assoc _ _ _).symm)))) ≪≫ ?_
    exact dmChartCellCancel (eZ.hom ≫ sq.1.hom) eE.symm E.v ≪≫
      dmChartCellComp eZ.hom sq.1.hom E.v Z.v p' sq.2
  let τ : Γ(A, ⊤) ≃+* (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) :=
    (globalFunctionsEquivOfIso eZ.symm).symm.trans (dmStructureRingEquiv Y' Z)
  let : Module Γ(A, ⊤) M := Module.compHom M τ.toRingHom
  let D : Derivation ℤ Γ(A, ⊤) M :=
    Derivation.mk' (δ.comp τ.toRingHom.toAddMonoidHom).toIntLinearMap fun x y => by
      change δ (τ (x * y)) = τ x • δ (τ y) + τ y • δ (τ x)
      rw [map_mul]
      exact hmul _ _
  have hD : D = 0 := by
    refine dmChartDerivation_eq_zero hX cart w.v w.isEtale v.v c.v φ ⟨α⟩ ψ ⟨β⟩ D
      (fun b => ?_) (fun e => ?_)
    · change δ (dmStructureRingEquiv Y' Z
        ((globalFunctionsEquivOfIso eZ.symm).symm (φ.appTop.hom b))) = 0
      rw [dmChartRing_symm_appTop eZ eV φ sp.1.hom hφ b]
      exact (congrArg δ (hsp _)).symm.trans (hδV _)
    · change δ (dmStructureRingEquiv Y' Z
        ((globalFunctionsEquivOfIso eZ.symm).symm (ψ.appTop.hom e))) = 0
      rw [dmChartRing_symm_appTop eZ eE ψ sq.1.hom hψ e]
      exact hδE _
  refine AddMonoidHom.ext fun t => ?_
  have h := DFunLike.congr_fun hD (τ.symm t)
  change δ (τ (τ.symm t)) = 0 at h
  rwa [τ.apply_symm_apply] at h

include cart in
/-- On an affine étale object of the fibre product lying over affine charts of `Y` and `X` there is a
derivation extending `a^*(d b)` on the functions of the chart of `Y` and vanishing on the functions of
affine charts of `X'`. -/
theorem dmSquareDerivation_exists
    (Z : AlgebraicSpaceEtaleObject Y'.toSchPseudofunctor) (hZ : IsAffineEtaleObject Z)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (a : ((inducedEtaleRingedToposMorphism g hY hY').geometric.L.obj
        ((presheafToSheaf (etaleTopology Y.toSchPseudofunctor) (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op Z))
    (R : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hR : IsAffineEtaleObject R)
    (spR : ((sectionPairFunctor p hX hY).obj R).obj.obj (op V)) :
    ∃ δ : (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) →+ (𝔐).obj (op Z),
      (∀ s t, δ (s * t) = s • δ t + t • δ s) ∧
      (∀ b : (structureSheafCommRing Y.toSchPseudofunctor).obj.obj (op V),
        δ (cotangentPulledBackRingSections
          (inducedEtaleRingedToposMorphism g hY hY').geometric
          (inducedEtaleRingedToposMorphism g hY hY').structureMap a b) =
        dmPulledDifferential hX hY hY' p g V Z a b) ∧
      ∀ (E : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor), IsAffineEtaleObject E →
        ∀ (sq : ((sectionPairFunctor p' hX' hY').obj E).obj.obj (op Z))
          (e : globalFunctions E.V.obj),
          δ (((toSheafify (etaleTopology Y'.toSchPseudofunctor)
            (structurePresheaf Y'.toSchPseudofunctor)).app (op Z)).hom
              (globalFunctionsMap sq.1.hom e)) = 0 := by
  obtain ⟨A, hA, ⟨i⟩⟩ := (isAffineEtaleObject_iff Z).1 hZ
  obtain ⟨B, hB, ⟨j⟩⟩ := (isAffineEtaleObject_iff V).1 hV
  obtain ⟨C, hC, ⟨k⟩⟩ := (isAffineEtaleObject_iff R).1 hR
  let eZ : yoneda.obj A ≅ Z.V.obj := (ObjectProperty.ι _).mapIso i.symm
  let eV : yoneda.obj B ≅ V.V.obj := (ObjectProperty.ι _).mapIso j.symm
  let eR : yoneda.obj C ≅ R.V.obj := (ObjectProperty.ι _).mapIso k.symm
  obtain ⟨sp, hsp⟩ := dmPulledRing_sectionPair g hY hY' V Z a
  let w := etaleRestrict Z i.inv (iso_isEtaleSpaceHom i.symm)
  let v := etaleRestrict V j.inv (iso_isEtaleSpaceHom j.symm)
  let c := etaleRestrict R k.inv (iso_isEtaleSpaceHom k.symm)
  let φ : A ⟶ B := yoneda.preimage (eZ.hom ≫ sp.1.hom ≫ eV.inv)
  let h : B ⟶ C := yoneda.preimage (eV.hom ≫ spR.1.hom ≫ eR.inv)
  have hφ : yoneda.map φ = eZ.hom ≫ sp.1.hom ≫ eV.inv := yoneda.map_preimage _
  have hh : yoneda.map h = eV.hom ≫ spR.1.hom ≫ eR.inv := yoneda.map_preimage _
  have α : @Iso ((schemeStack A).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      ((HodgeAtoms.schemeStackMap φ).vcomp v.v) (w.v.vcomp g) := by
    refine eqToIso (congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m v.v)
      ((HodgeAtoms.schemeStackMap_def φ).trans (congrArg ofPresheafHom
        (hφ.trans (Category.assoc _ _ _).symm)))) ≪≫ ?_
    exact dmChartCellCancel (eZ.hom ≫ sp.1.hom) eV.symm V.v ≪≫
      dmChartCellComp eZ.hom sp.1.hom V.v Z.v g sp.2
  have κ : @Iso ((schemeStack B).toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (v.v.vcomp p) ((HodgeAtoms.schemeStackMap h).vcomp c.v) := by
    have h₁ : ofPresheafHom (eV.hom ≫ spR.1.hom) ≫ R.v ≅ v.v ≫ p :=
      dmChartCellComp eV.hom spR.1.hom R.v V.v p spR.2
    refine h₁.symm ≪≫ (dmChartCellCancel (eV.hom ≫ spR.1.hom) eR.symm R.v).symm ≪≫
      eqToIso ?_
    exact (congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m c.v)
      ((HodgeAtoms.schemeStackMap_def h).trans (congrArg ofPresheafHom
        (hh.trans (Category.assoc _ _ _).symm)))).symm
  let τ : Γ(A, ⊤) ≃+* (structureSheafCommRing Y'.toSchPseudofunctor).obj.obj (op Z) :=
    (globalFunctionsEquivOfIso eZ.symm).symm.trans (dmStructureRingEquiv Y' Z)
  let : Module Γ(A, ⊤) ((𝔐).obj (op Z)) := Module.compHom ((𝔐).obj (op Z)) τ.toRingHom
  let κV := globalFunctionsEquivOfIso eV.symm
  let ηV := dmStructureRingEquiv Y V
  let ν : Γ(B, ⊤) →+ (𝔐).obj (op Z) :=
    AddMonoidHom.mk' (fun b => dmPulledDifferential hX hY hY' p g V Z a (ηV (κV.symm b)))
      fun b b' => by
        rw [map_add κV.symm, map_add ηV]
        exact dmPulledDifferential_add hX hY hY' p g V Z a _ _
  have hτ : ∀ b : Γ(B, ⊤), τ (φ.appTop.hom b) =
      cotangentPulledBackRingSections
        (inducedEtaleRingedToposMorphism g hY hY').geometric
        (inducedEtaleRingedToposMorphism g hY hY').structureMap a (ηV (κV.symm b)) := by
    intro b
    change dmStructureRingEquiv Y' Z
      ((globalFunctionsEquivOfIso eZ.symm).symm (φ.appTop.hom b)) = _
    rw [dmChartRing_symm_appTop eZ eV φ sp.1.hom hφ b]
    exact (hsp _).symm
  have hν : ∀ b b' : Γ(B, ⊤),
      ν (b * b') = φ.appTop.hom b • ν b' + φ.appTop.hom b' • ν b := by
    intro b b'
    change dmPulledDifferential hX hY hY' p g V Z a (ηV (κV.symm (b * b'))) =
      τ (φ.appTop.hom b) • ν b' + τ (φ.appTop.hom b') • ν b
    rw [map_mul κV.symm, map_mul ηV, hτ b, hτ b']
    exact dmPulledDifferential_mul hX hY hY' p g V Z a _ _
  have hνR : ∀ s : Γ(C, ⊤), ν (h.appTop.hom s) = 0 := by
    intro s
    change dmPulledDifferential hX hY hY' p g V Z a (ηV (κV.symm (h.appTop.hom s))) = 0
    rw [dmChartRing_symm_appTop eV eR h spR.1.hom hh s]
    exact dmPulledDifferential_vanish hX hY hY' p g R V Z a spR _
  obtain ⟨D, hD₁, hD₂⟩ := dmChartDerivation_exists cart w.v w.isEtale v.v v.isEtale φ ⟨α⟩
    h c.v ⟨κ⟩ ν hν hνR
  refine ⟨(D.toLinearMap.toAddMonoidHom).comp τ.symm.toRingHom.toAddMonoidHom,
    fun s t => ?_, fun b => ?_, fun E hE sq e => ?_⟩
  · change D (τ.symm (s * t)) = s • D (τ.symm t) + t • D (τ.symm s)
    rw [map_mul τ.symm, D.leibniz]
    change τ (τ.symm s) • D (τ.symm t) + τ (τ.symm t) • D (τ.symm s) = _
    rw [τ.apply_symm_apply, τ.apply_symm_apply]
  · have hb : ηV (κV.symm (κV (ηV.symm b))) = b := by
      rw [κV.symm_apply_apply, ηV.apply_symm_apply]
    have hc := hτ (κV (ηV.symm b))
    rw [hb] at hc
    change D (τ.symm _) = _
    rw [← hc, τ.symm_apply_apply, hD₁]
    change dmPulledDifferential hX hY hY' p g V Z a (ηV (κV.symm (κV (ηV.symm b)))) = _
    rw [hb]
  · obtain ⟨F, hF, ⟨l⟩⟩ := (isAffineEtaleObject_iff E).1 hE
    let eE : yoneda.obj F ≅ E.V.obj := (ObjectProperty.ι _).mapIso l.symm
    let c' := etaleRestrict E l.inv (iso_isEtaleSpaceHom l.symm)
    let ψ : A ⟶ F := yoneda.preimage (eZ.hom ≫ sq.1.hom ≫ eE.inv)
    have hψ : yoneda.map ψ = eZ.hom ≫ sq.1.hom ≫ eE.inv := yoneda.map_preimage _
    have β : @Iso ((schemeStack A).toSchPseudofunctor ⟶ X'.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        ((HodgeAtoms.schemeStackMap ψ).vcomp c'.v) (w.v.vcomp p') := by
      refine eqToIso (congrArg (fun m => Pseudofunctor.StrongTrans.vcomp m c'.v)
        ((HodgeAtoms.schemeStackMap_def ψ).trans (congrArg ofPresheafHom
          (hψ.trans (Category.assoc _ _ _).symm)))) ≪≫ ?_
      exact dmChartCellCancel (eZ.hom ≫ sq.1.hom) eE.symm E.v ≪≫
        dmChartCellComp eZ.hom sq.1.hom E.v Z.v p' sq.2
    let κE := globalFunctionsEquivOfIso eE.symm
    have he := dmChartRing_symm_appTop eZ eE ψ sq.1.hom hψ (κE e)
    rw [κE.symm_apply_apply] at he
    have he' : τ (ψ.appTop.hom (κE e)) = ((toSheafify (etaleTopology Y'.toSchPseudofunctor)
        (structurePresheaf Y'.toSchPseudofunctor)).app (op Z)).hom
          (globalFunctionsMap sq.1.hom e) := by
      change dmStructureRingEquiv Y' Z
        ((globalFunctionsEquivOfIso eZ.symm).symm (ψ.appTop.hom (κE e))) = _
      rw [he]
      rfl
    change D (τ.symm _) = 0
    rw [← he', τ.symm_apply_apply]
    exact hD₂ c'.v c'.isEtale ψ ⟨β⟩ _

end HodgeAtoms.Stack
