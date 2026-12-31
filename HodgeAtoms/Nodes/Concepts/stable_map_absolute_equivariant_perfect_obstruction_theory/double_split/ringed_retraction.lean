module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.composite_eta
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackIdIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackCompIso
import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.obstruction_rank.face_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_retraction_points
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.module_pullback_point_value_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.ringed_topos_eta_point_compat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting.simplicial_space_etale_site_reindex_eta
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.change_ideal_coefficients.id_eval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.identity_underlying_transpose

/-! # Maps on differentials for squares and retractions of ringed topoi -/

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

local notation "EtaCompat" f:arg g:arg η:arg =>
  CategoryStruct.comp
    (CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric g)) _ _ (RingedToposMorphism.structureMap g)))
    (NatTrans.app (conjugateEquiv (GeometricMorphism.adj (RingedToposMorphism.geometric g))
      (GeometricMorphism.adj (RingedToposMorphism.geometric f)) η)
        (CategoryTheory.Functor.obj (sheafCompose _ (forget CommRingCat)) _)) =
    CategoryTheory.Functor.map (sheafCompose _ (forget CommRingCat))
      (Adjunction.homEquiv (RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.geometric f)) _ _ (RingedToposMorphism.structureMap f))

variable {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  {A : Sheaf J CommRingCat.{u+1}} {B : Sheaf K CommRingCat.{u+1}}

omit [HasSheafify J AddCommGrpCat.{u+1}] in
/-- Two maps out of relative differentials agree when they agree on the differentials of all
sections. -/
theorem sheafDifferentialPair_hom_ext [HasWeakSheafify J AddCommGrpCat.{u+1}]
    {A₀ : Sheaf J CommRingCat.{u+1}} (φ : A₀ ⟶ A)
    {N : SheafOfModules.{u+1} (ringCatSheaf A)} (a b : (sheafDifferentialPair φ).1 ⟶ N)
    (h : ∀ (V : Cᵒᵖ) (f : A.obj.obj V), a.val.app V ((sheafDifferentialPair φ).2.d f) =
      b.val.app V ((sheafDifferentialPair φ).2.d f)) : a = b := by
  apply (sheafDifferentialPair_universal φ N).1
  apply PresheafOfModulesOfCommRing.Derivation.ext
  funext V
  apply AddMonoidHom.ext
  exact h V

set_option backward.isDefEq.respectTransparency false in
omit [HasSheafify J AddCommGrpCat.{u+1}] [HasSheafify K AddCommGrpCat.{u+1}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- Two maps from relative differentials to a direct image agree when they agree on the
differentials of all sections, evaluated at all points. -/
theorem sheafDifferentialPair_directImage_hom_ext [HasWeakSheafify J AddCommGrpCat.{u+1}]
    {A₀ : Sheaf J CommRingCat.{u+1}} (φ : A₀ ⟶ A)
    (g : RingedToposMorphism A B) {N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (a b : (sheafDifferentialPair φ).1 ⟶ (moduleDirectImage g).obj N)
    (h : ∀ (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (f : A.obj.obj (op V)),
      evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{u+1})).obj N) g.geometric p
        (a.val.app (op V) ((sheafDifferentialPair φ).2.d f)) =
      evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{u+1})).obj N) g.geometric p
        (b.val.app (op V) ((sheafDifferentialPair φ).2.d f))) : a = b := by
  refine sheafDifferentialPair_hom_ext φ a b fun V f => ?_
  exact evaluateDirectImageSection_ext g.geometric (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose K (forget AddCommGrpCat.{u+1})).obj N) (V := V.unop) (fun U p => h V.unop U p f)

/-- Two maps out of a pullback of relative differentials agree when they agree on the values at
all points of the differentials of all sections. -/
theorem modulePullback_differential_hom_ext {A₀ : Sheaf J CommRingCat.{u+1}} (φ : A₀ ⟶ A)
    (g : RingedToposMorphism A B) {N : SheafOfModules.{u+1} (ringCatSheaf B)}
    (a b : (modulePullback A B g).obj (sheafDifferentialPair φ).1 ⟶ N)
    (h : ∀ (V : C) (U : D)
      (p : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (f : A.obj.obj (op V)),
      a.val.app (op U) (modulePullbackPointValue g (sheafDifferentialPair φ).1 p
        ((sheafDifferentialPair φ).2.d f)) =
      b.val.app (op U) (modulePullbackPointValue g (sheafDifferentialPair φ).1 p
        ((sheafDifferentialPair φ).2.d f))) : a = b := by
  refine ((modulePullbackDirectImageAdjunction A B g).homEquiv _ N).injective
    (sheafDifferentialPair_directImage_hom_ext φ g _ _ fun V U p f => ?_)
  have ha := evaluateDirectImageSection_homEquiv g _ N a p ((sheafDifferentialPair φ).2.d f)
  have hb := evaluateDirectImageSection_homEquiv g _ N b p ((sheafDifferentialPair φ).2.d f)
  exact ha.trans ((h V U p f).trans hb.symm)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})] [HasSheafify J AddCommGrpCat.{u+1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- The ring sections pulled back along the identity at the tautological point are the sections
themselves. -/
theorem cotangentPulledBackRingSections_id_unit (V : C) (f : A.obj.obj (op V)) :
    cotangentPulledBackRingSections (RingedToposMorphism.id A).geometric
      (RingedToposMorphism.id A).structureMap
      (((sheafificationAdjunction J (Type (u+1))).unit.app (yoneda.obj V)).app (op V) (𝟙 V)) f =
      f := by
  refine (evaluateDirectImageSection_ring (RingedToposMorphism.id A).geometric
    (RingedToposMorphism.id A).structureMap _ f).symm.trans ?_
  have h : (sheafCompose J (forget CommRingCat.{u+1})).map
      ((RingedToposMorphism.ringedInverseDirectAdjunction
        (RingedToposMorphism.id A).geometric).homEquiv A A (RingedToposMorphism.id A).structureMap) =
      𝟙 _ :=
    (sheafCompose_map_ringedInverseDirect_homEquiv (RingedToposMorphism.id A).geometric A A
      (RingedToposMorphism.id A).structureMap).trans (RingedToposMorphism.id_underlying_transpose A)
  have h' := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h)
    (op V)) f
  exact (congrArg _ h').trans (evaluateDirectImageSection_id_self A
    ((sheafCompose J (forget CommRingCat.{u+1})).obj A) V f)

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
  [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
  [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- A ring section pulled back along a composite comes from the inverse image of the middle ring. -/
theorem cotangentPulledBackRingSections_comp_base {S : Sheaf K CommRingCat.{u+1}}
    (σ : RingedToposMorphism S A) (q : RingedToposMorphism A B) {V U : D}
    (p : ((σ.comp q).geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj
      (yoneda.obj V))).obj.obj (op U)) (f : S.obj.obj (op V)) :
    ∃ z, cotangentPulledBackRingSections (σ.comp q).geometric (σ.comp q).structureMap p f =
      q.structureMap.hom.app (op U) z := by
  have hs : (σ.comp q).structureMap =
      ((RingedToposMorphism.inverseImageCompositionComparison σ.geometric q.geometric).hom.app S ≫
        (ringedInverseImage q.geometric).map σ.structureMap) ≫ q.structureMap :=
    (Category.assoc _ _ _).symm
  rw [hs]
  exact ⟨_, cotangentPulledBackRingSections_comp (σ.comp q).geometric _ q.structureMap V U p f⟩

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})] [HasSheafify J AddCommGrpCat.{u+1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- A square of ringed topoi with sides `q`, `T`, `t`, `q` acts on relative differentials, with its
value on the differential of every pulled back section. -/
theorem exists_differential_squareMap {q : RingedToposMorphism A B} {T : RingedToposMorphism B B}
    {t : RingedToposMorphism A A} (e : RingedToposMorphism.Iso (q.comp T) (t.comp q)) :
    ∃ F : (modulePullback B B T).obj (sheafDifferentialPair q.structureMap).1 ⟶
        (sheafDifferentialPair q.structureMap).1,
      ∀ (V U : D) (p : (T.geometric.L.obj ((presheafToSheaf K (Type (u+1))).obj
          (yoneda.obj V))).obj.obj (op U)) (f : B.obj.obj (op V)),
        F.val.app (op U) (modulePullbackPointValue T _ p
          ((sheafDifferentialPair q.structureMap).2.d f)) =
        (sheafDifferentialPair q.structureMap).2.d
          (cotangentPulledBackRingSections T.geometric T.structureMap p f) := by
  let r := RingedToposMorphism.squareBaseRingMap q q t T e
  obtain ⟨k, _, hk⟩ := exists_ringedToposCotangentDifferential q.structureMap
    q.structureMap T r.val r.property
  let F := ((modulePullbackDirectImageAdjunction B B T).homEquiv _ _).symm k
  refine ⟨F, fun V U p f => ?_⟩
  refine (evaluateDirectImageSection_homEquiv T _ _ F p _).symm.trans ?_
  have hF : (modulePullbackDirectImageAdjunction B B T).homEquiv _ _ F = k :=
    Equiv.apply_symm_apply _ _
  rw [hF]
  exact hk V U p f

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})] [HasSheafify J AddCommGrpCat.{u+1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- Let `q` be a morphism of ringed topoi and `T` an endomorphism of its source lying over an
endomorphism of its target. Then the action of `T` on relative differentials is a retraction of
the map induced by a transformation from the identity to `T`, and it kills the map induced by a
transformation to `T` from a composite through `q`. -/
theorem exists_differential_retraction {q : RingedToposMorphism A B} {T : RingedToposMorphism B B}
    {t : RingedToposMorphism A A} (e : RingedToposMorphism.Iso (q.comp T) (t.comp q))
    (σ : RingedToposMorphism B A)
    (ι : (RingedToposMorphism.id B).geometric.L ⟶ T.geometric.L)
    (hι : EtaCompat (RingedToposMorphism.id B) T ι)
    (κ : (σ.comp q).geometric.L ⟶ T.geometric.L) (hκ : EtaCompat (σ.comp q) T κ) :
    ∃ F : (modulePullback B B T).obj (sheafDifferentialPair q.structureMap).1 ⟶
        (sheafDifferentialPair q.structureMap).1,
      (modulePullbackMapOfEta ι hι).app _ ≫ F = (modulePullbackIdIso B).hom.app _ ∧
      (modulePullbackMapOfEta κ hκ).app _ ≫ F = 0 := by
  obtain ⟨F, hF⟩ := exists_differential_squareMap e
  refine ⟨F, ?_, ?_⟩
  · rw [← cancel_epi ((modulePullbackIdIso B).inv.app _), Iso.inv_hom_id_app]
    apply sheafDifferentialPair_hom_ext q.structureMap
    intro V f
    have h₁ := modulePullbackIdIso_inv_pointValue B (sheafDifferentialPair q.structureMap).1 V.unop
      ((sheafDifferentialPair q.structureMap).2.d f)
    have h₂ := modulePullbackMapOfEta_pointValue ι hι (sheafDifferentialPair q.structureMap).1
      (((sheafificationAdjunction K (Type (u+1))).unit.app (yoneda.obj V.unop)).app V (𝟙 V.unop))
      ((sheafDifferentialPair q.structureMap).2.d f)
    refine (congrArg (fun x => F.val.app V (((modulePullbackMapOfEta ι hι).app _).val.app V x))
      h₁).trans ((congrArg (fun x => F.val.app V x) h₂).trans ((hF _ _ _ f).trans ?_))
    refine congrArg (sheafDifferentialPair q.structureMap).2.d ?_
    exact (DFunLike.congr_fun (cotangentPulledBackRingSections_conjugate_eq ι _ _ hι _) f).trans
      (cotangentPulledBackRingSections_id_unit V.unop f)
  · apply modulePullback_differential_hom_ext
    intro V U p f
    refine (congrArg (fun x => F.val.app (op U) x) (modulePullbackMapOfEta_pointValue κ hκ
      _ p _)).trans ((hF _ _ _ f).trans ?_)
    obtain ⟨z, hz⟩ := cotangentPulledBackRingSections_comp_base σ q p f
    refine (congrArg (sheafDifferentialPair q.structureMap).2.d
      ((DFunLike.congr_fun (cotangentPulledBackRingSections_conjugate_eq κ _ _ hκ p) f).trans
        hz)).trans ?_
    exact (sheafDifferentialPair q.structureMap).2.d_app z

omit [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}] in
/-- The composition comparison of module pullbacks is natural in the first morphism with respect
to ring-compatible maps of inverse images. -/
theorem modulePullbackCompIso_mapOfEta_right {E : Type (u+1)} [SmallCategory E]
    {H : GrothendieckTopology E} [H.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify H AddCommGrpCat.{u+1}] [H.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {S : Sheaf H CommRingCat.{u+1}}
    {f f' : RingedToposMorphism A B} (g : RingedToposMorphism B S)
    (η : f.geometric.L ⟶ f'.geometric.L) (hη : EtaCompat f f' η)
    (hη' : EtaCompat (f.comp g) (f'.comp g) (Functor.whiskerRight η g.geometric.L :
      (f.comp g).geometric.L ⟶ (f'.comp g).geometric.L))
    (M : SheafOfModules.{u+1} (ringCatSheaf A)) :
    (modulePullbackMapOfEta (f := f.comp g) (f' := f'.comp g)
      (Functor.whiskerRight η g.geometric.L :
        (f.comp g).geometric.L ⟶ (f'.comp g).geometric.L) hη').app M ≫ (modulePullbackCompIso f' g).hom.app M =
      (modulePullbackCompIso f g).hom.app M ≫
        (modulePullback B S g).map ((modulePullbackMapOfEta η hη).app M) := by
  rw [← cancel_epi ((modulePullbackCompIso f g).inv.app M), Iso.inv_hom_id_app_assoc]
  apply modulePullback_modulePullback_hom_ext f g
  intro V W X s p m
  have hs : ∀ (P : Sheaf K (Type (u+1))) (P' : Sheaf K (Type (u+1))) (k : P ⟶ P')
      (x : P.obj.obj (op W)),
      ((sheafificationAdjunction K (Type (u+1))).homEquiv (yoneda.obj W) P').symm
        (yonedaEquiv.symm (k.hom.app (op W) x)) =
      ((sheafificationAdjunction K (Type (u+1))).homEquiv (yoneda.obj W) P).symm
        (yonedaEquiv.symm x) ≫ k := by
    intro P P' k x
    rw [← yonedaEquiv_symm_naturality_right]
    exact (sheafificationAdjunction K _).homEquiv_naturality_right_symm _ _
  have h₁ := modulePullbackPointValue_compIso_inv f g M s p m
  have h₂ := modulePullbackPointValue_naturality g ((modulePullbackMapOfEta η hη).app M) p
    (modulePullbackPointValue f M s m)
  rw [modulePullbackMapOfEta_pointValue η hη M s m] at h₂
  refine Eq.trans ?_ h₂.symm
  refine (congrArg (fun x => ((modulePullbackCompIso f' g).hom.app M).val.app (op X)
    (((modulePullbackMapOfEta (f := f.comp g) (f' := f'.comp g)
      (Functor.whiskerRight η g.geometric.L :
        (f.comp g).geometric.L ⟶ (f'.comp g).geometric.L) hη').app M).val.app (op X) x)) h₁).trans ?_
  refine (congrArg (fun x => ((modulePullbackCompIso f' g).hom.app M).val.app (op X) x)
    (modulePullbackMapOfEta_pointValue (f := f.comp g) (f' := f'.comp g)
      (Functor.whiskerRight η g.geometric.L :
        (f.comp g).geometric.L ⟶ (f'.comp g).geometric.L) hη' M _ m)).trans ?_
  refine Eq.trans ?_ (modulePullbackPointValue_compIso f' g M _ p m)
  refine congrArg (fun x => ((modulePullbackCompIso f' g).hom.app M).val.app (op X)
    (modulePullbackPointValue (f'.comp g) M x m)) ?_
  rw [hs]
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom
    (g.geometric.L.map_comp _ (η.app _))) (op X)) p).symm

end HodgeAtoms.Stack
