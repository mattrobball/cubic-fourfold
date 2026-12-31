module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.derivation_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.ringed_topos_cotangent_differential_of_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.cotangent_pulled_back_sections_comp
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.qc_face_cartesian.pullback_point_values
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.derivation_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_values
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.face_local_transpose
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public section
namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Sheaf
open TauCeti.SheafOfModules (ringCatSheaf)

universe u
set_option backward.isDefEq.respectTransparency false

/-- Maps out of pulled back differentials agree if they agree on all pulled back generators. -/
theorem traceKernel_modulePullback_differential_ext
    {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {B : Sheaf J CommRingCat.{u + 1}} {A R : Sheaf K CommRingCat.{u + 1}}
    (p : A ⟶ R) (d : RingedToposMorphism R B)
    (M : SheafOfModules.{u + 1} (ringCatSheaf B))
    (k j : (modulePullback R B d).obj (sheafDifferentialPair p).1 ⟶ M)
    (h : ∀ (V : D) (U : C)
      (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
        (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
      (k.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p).2.d z)) =
      (j.val.app (op U)).hom (modulePullbackPointValue d _ q
        ((sheafDifferentialPair p).2.d z))) : k = j := by
  let Ω := (sheafDifferentialPair p).1
  let adj := modulePullbackDirectImageAdjunction R B d
  have aux (a b : Ω ⟶ (moduleDirectImage d).obj M)
      (hab : ∀ (V : D) (U : C)
        (q : (d.geometric.L.obj ((presheafToSheaf K (Type (u + 1))).obj
          (yoneda.obj V))).obj.obj (op U)) (z : R.obj.obj (op V)),
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M) d.geometric q (a.val.app (op V)
          ((sheafDifferentialPair p).2.d z)) =
        evaluateDirectImageSection (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
          sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M) d.geometric q (b.val.app (op V)
          ((sheafDifferentialPair p).2.d z))) : a = b := by
    apply (sheafDifferentialPair_universal p ((moduleDirectImage d).obj M)).1
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext V
    apply AddMonoidHom.ext
    intro z
    simp only [PresheafOfModulesOfCommRing.Derivation.postcomp_d_apply]
    exact evaluateDirectImageSection_ext d.geometric
      (F := (SheafOfModules.toSheaf (ringCatSheaf B) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).obj M)
      fun U q => hab V.unop U q z
  refine (adj.homEquiv Ω M).injective (aux _ _ ?_)
  intro V U q z
  exact (evaluateDirectImageSection_homEquiv d Ω M k q
    ((sheafDifferentialPair p).2.d z)).trans
      ((h V U q z).trans
        (evaluateDirectImageSection_homEquiv d Ω M j q
          ((sheafDifferentialPair p).2.d z)).symm)

/-- The inverse on pulled back differential generators. -/
theorem traceKernel_inverse_differential_values
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} {A' B' : Sheaf K CommRingCat.{u+1}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso a] [IsIso g.structureMap]
    (M : SheafOfModules.{u+1} (ringCatSheaf B'))
    (l : (sheafDifferentialPair φ).1 ⟶ (moduleDirectImage g).obj M) :
    let N := (sheafDifferentialPair φ').1
    ∃ j : N ⟶ M, ∀ (V : C) (U : D)
      (t : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      (j.val.app (op U)).hom ((sheafDifferentialPair φ').2.d (g.structureMap.hom.app (op U)
        (cotangentPulledBackRingSections g.geometric (𝟙 _) t x))) =
        evaluateDirectImageSection
          (F := (SheafOfModules.toSheaf (ringCatSheaf B') ⋙
            sheafCompose K (forget AddCommGrpCat.{u+1})).obj M)
          g.geometric t (l.val.app (op V) ((sheafDifferentialPair φ).2.d x)) := by
  intro N
  let Δ : PresheafOfModulesOfCommRing.Derivation'
      (((moduleDirectImage g).obj M).val) φ.hom := (sheafDifferentialPair φ).2.postcomp l.val
  obtain ⟨δ, hδ⟩ := derivation_restrictScalars_of_directImage_local g M φ Δ
  obtain ⟨j, hj⟩ := traceKernel_derivation_transport _ _ _ _ comm M δ
  exact ⟨j, fun V U t x => (hj _ _).trans (hδ t x)⟩

/-- The inverse on pulled back differential generators. -/
theorem traceKernel_inverse_differential_unit
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} {A' B' : Sheaf K CommRingCat.{u+1}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso a] [IsIso g.structureMap] :
    let Ω := (sheafDifferentialPair φ).1
    let N := (sheafDifferentialPair φ').1
    let M := (modulePullback B B' g).obj Ω
    ∃ j : N ⟶ M, ∀ (V : C) (U : D)
      (t : (g.geometric.L.obj ((presheafToSheaf J (Type (u+1))).obj (yoneda.obj V))).obj.obj (op U))
      (x : B.obj.obj (op V)),
      (j.val.app (op U)).hom ((sheafDifferentialPair φ').2.d (g.structureMap.hom.app (op U)
        (cotangentPulledBackRingSections g.geometric (𝟙 _) t x))) =
        modulePullbackPointValue g Ω t ((sheafDifferentialPair φ).2.d x) := by
  intro Ω N M
  let adj := modulePullbackDirectImageAdjunction B B' g
  obtain ⟨j, hj⟩ := traceKernel_inverse_differential_values φ φ' g a comm M (adj.unit.app Ω)
  refine ⟨j, fun V U t x => (hj V U t x).trans ?_⟩
  rw [modulePullbackPointValue_eq, modulePullbackUnitOnTypes_section]
  rfl

/-- For an inverse-image square with both ring comparisons invertible,
the map of differentials obtained from the simplicial cotangent map is an
isomorphism. Its inverse is the transpose of the universal derivation. -/
theorem traceKernel_differential_iso_of_invertible_square
    {C D : Type (u+1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u+1})]
    [HasSheafify J AddCommGrpCat.{u+1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    [HasSheafify K AddCommGrpCat.{u+1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u+1}]
    {A B : Sheaf J CommRingCat.{u+1}} {A' B' : Sheaf K CommRingCat.{u+1}}
    (φ : A ⟶ B) (φ' : A' ⟶ B') (g : RingedToposMorphism B B')
    (a : (ringedInverseImage g.geometric).obj A ⟶ A')
    (comm : (ringedInverseImage g.geometric).map φ ≫ g.structureMap = a ≫ φ')
    [IsIso a] [IsIso g.structureMap] :
    let Ω := (sheafDifferentialPair φ).1
    let N := (sheafDifferentialPair φ').1
    let adj := modulePullbackDirectImageAdjunction B B' g
    let d := (exists_ringedToposCotangentDifferential φ φ' g a comm).choose
    IsIso ((adj.homEquiv Ω N).symm d) := by
  intro Ω N adj d
  let M := (modulePullback B B' g).obj Ω
  let k : M ⟶ N := (adj.homEquiv Ω N).symm d
  let p := (sheafDifferentialPair φ).2
  let q := (sheafDifferentialPair φ').2
  obtain ⟨j,hj⟩ := traceKernel_inverse_differential_unit φ φ' g a comm
  have hd := (exists_ringedToposCotangentDifferential φ φ' g a comm).choose_spec.2
  have he : adj.homEquiv Ω N k = d := (adj.homEquiv Ω N).apply_symm_apply _
  dsimp only [adj] at he
  refine ⟨j, ?_, ?_⟩
  · apply traceKernel_modulePullback_differential_ext φ g M (k ≫ j) (𝟙 _)
    intro V U t x
    have hk := evaluateDirectImageSection_homEquiv g Ω N k t (p.d x)
    rw [he] at hk
    have hc := cotangentPulledBackRingSections_comp g.geometric (𝟙 _) g.structureMap V U t x
    rw [Category.id_comp] at hc
    have hkt := hk.symm.trans ((hd V U t x).trans (congrArg (fun z => q.d z) hc))
    exact (congrArg (j.val.app (op U)).hom hkt).trans (hj V U t x)
  · apply (sheafDifferentialPair_universal φ' N).injective
    apply PresheafOfModulesOfCommRing.Derivation.ext
    funext U
    apply AddMonoidHom.ext
    intro x
    let z := (inv g.structureMap).hom.app U x
    have ez : g.structureMap.hom.app U z = x :=
      congrArg (fun t => t.hom.app U x) (IsIso.inv_hom_id g.structureMap)
    let Δ := q.postcomp (j ≫ k).val
    change Δ.d x = q.d x
    rw [← ez]
    apply eq_of_forall_pullback_data g N z
    intro W f V t y hy
    have h₁ := Δ.d_map f.op (g.structureMap.hom.app U z)
    have h₂ := q.d_map f.op (g.structureMap.hom.app U z)
    refine h₁.symm.trans (Eq.trans ?_ h₂)
    have h₃ : B'.obj.map f.op (g.structureMap.hom.app U z) =
        g.structureMap.hom.app (op W) (cotangentPulledBackRingSections.{u+1} g.geometric (𝟙 ((ringedInverseImage g.geometric).obj B)) t y) :=
      (congrArg (fun m => m z) (g.structureMap.hom.naturality f.op).symm).trans
        (congrArg (g.structureMap.hom.app (op W)) hy.symm)
    erw [h₃]
    have hk := evaluateDirectImageSection_homEquiv g Ω N k t (p.d y)
    rw [he] at hk
    have hc := cotangentPulledBackRingSections_comp g.geometric (𝟙 _) g.structureMap V W t y
    rw [Category.id_comp] at hc
    have hkt := hk.symm.trans ((hd V W t y).trans (congrArg (fun z => q.d z) hc))
    exact (congrArg (k.val.app (op W)).hom (hj V W t y)).trans hkt

end HodgeAtoms.Stack
