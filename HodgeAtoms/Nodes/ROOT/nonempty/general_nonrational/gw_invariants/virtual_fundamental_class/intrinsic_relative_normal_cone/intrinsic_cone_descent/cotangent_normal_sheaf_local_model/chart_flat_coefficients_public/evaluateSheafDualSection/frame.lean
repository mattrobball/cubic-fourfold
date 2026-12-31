module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.point_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# Sections of the dual of a pulled back module, read on a frame
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped BigOperators

namespace HodgeAtoms.Stack

universe w u

section Site

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}}

/-- The value of a finite sum of maps of sheaves of modules at a section is the sum of the values. -/
private theorem sum_val_app {M N : SheafOfModules.{w} (ringCatSheaf R)} {I : Type*} (A : Finset I)
    (f : I → (M ⟶ N)) (W : C) (m : M.val.obj (op W)) :
    (∑ i ∈ A, f i).val.app (op W) m = ∑ i ∈ A, (f i).val.app (op W) m :=
  map_sum (AddMonoidHom.mk' (fun g : M ⟶ N => (g.val.app (op W)).hom m) fun _ _ => rfl) f A

/-- Evaluation of a linear combination of sections. -/
private theorem evaluateSheafDualSection_sum_smul_left {M : SheafOfModules.{w} (ringCatSheaf R)} {I : Type*}
    (A : Finset I) (W : C) (c : I → (ringCatSheaf R).obj.obj (op W)) (s : I → M.val.obj (op W))
    (x : (SheafOfModules.dual M).val.obj (op W)) :
    evaluateSheafDualSection R M W (∑ i ∈ A, c i • s i) x =
      ∑ i ∈ A, c i * evaluateSheafDualSection R M W (s i) x := by
  refine (map_sum (AddMonoidHom.mk' (fun t : M.val.obj (op W) => evaluateSheafDualSection R M W t x)
    fun a b => evaluateSheafDualSection_add_left a b x) (fun i => c i • s i) A).trans ?_
  exact Finset.sum_congr rfl fun i _ => evaluateSheafDualSection_smul_left (c i) (s i) x

/-- A map from a module to the unit module gives a section of the dual, whose values are those of the map. -/
private theorem exists_dualSection_of_map {M : SheafOfModules.{w} (ringCatSheaf R)}
    (π : M ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))) (W : C) :
    ∃ x : (SheafOfModules.dual M).val.obj (op W), ∀ m : M.val.obj (op W),
      evaluateSheafDualSection R M W m x = π.val.app (op W) m := by
  let O := 𝟙_ (SheafOfModules.{w} (ringCatSheaf R))
  refine ⟨(SheafOfModules.ihomObjEquiv M O W).symm
    ((SheafOfModules.overFunctor (ringCatSheaf R) W).map π), fun m => ?_⟩
  refine (evaluateSheafDualSection_eq M W m _).trans ?_
  exact congrArg (fun k : M.over W ⟶ O.over W => k.val.app (op (Over.mk (𝟙 W))) m)
    ((SheafOfModules.ihomObjEquiv M O W).apply_symm_apply _)

/-- Every linear combination, with coefficients in the sections of the ring over `W`, of maps from a module to
the unit module is given by a section of the dual over `W`. -/
theorem exists_dualSection_combination {M : SheafOfModules.{w} (ringCatSheaf R)} {I : Type*} [Fintype I]
    (π : I → (M ⟶ 𝟙_ (SheafOfModules.{w} (ringCatSheaf R)))) (W : C)
    (c : I → (ringCatSheaf R).obj.obj (op W)) :
    ∃ x : (SheafOfModules.dual M).val.obj (op W), ∀ m : M.val.obj (op W),
      evaluateSheafDualSection R M W m x =
        ∑ i, c i * (show (ringCatSheaf R).obj.obj (op W) from (π i).val.app (op W) m) := by
  choose x hx using fun i => exists_dualSection_of_map (π i) W
  refine ⟨∑ i, c i • x i, fun m => ?_⟩
  refine (map_sum (AddMonoidHom.mk' (fun t => evaluateSheafDualSection R M W m t)
    fun a b => evaluateSheafDualSection_add m a b) (fun i => c i • x i) Finset.univ).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (evaluateSheafDualSection_smul (c i) m (x i)).trans (congrArg (c i * ·) (hx i m))

end Site

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- Every section of the pullback of the unit module is a multiple of the pullback of the section `1`. -/
private theorem unit_section_eq_smul (φ : RingedToposMorphism R S) {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (e : ((modulePullback R S φ).obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))).val.obj (op U)) :
    ∃ c : (ringCatSheaf S).obj.obj (op U), e = c • modulePullbackPointValue φ
      (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))) q (1 : (ringCatSheaf R).obj.obj (op V)) := by
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  let η := Functor.OplaxMonoidal.η (modulePullback R S φ)
  have hinj : ∀ a, (inv η).val.app (op U) (η.val.app (op U) a) = a := fun a =>
    congrArg (fun k : (modulePullback R S φ).obj (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R))) ⟶ _ =>
      k.val.app (op U) a) (IsIso.hom_inv_id η)
  let c : (ringCatSheaf S).obj.obj (op U) := η.val.app (op U) e
  refine ⟨c, ?_⟩
  refine (hinj e).symm.trans (Eq.trans ?_ (hinj _))
  refine congrArg ((inv η).val.app (op U)) ?_
  refine Eq.symm ((map_smul (η.val.app (op U)).hom c _).trans ?_)
  have key : ∀ t : (ringCatSheaf S).obj.obj (op U), t = 1 → c * t = c := by
    rintro _ rfl
    exact mul_one c
  exact key _ ((pointValue_unit φ q (1 : (ringCatSheaf R).obj.obj (op V))).trans
    (map_one (cotangentPulledBackRingSections φ.geometric φ.structureMap q)))

/-- Let the identity of `N` be the sum of the composites of maps `π i` to the unit module with maps `ι i` from
the unit module. Every section of the pullback of `N` is a linear combination of the pullbacks of the sections
`ι i 1` at any given point. -/
theorem modulePullback_section_eq_sum_frame (φ : RingedToposMorphism R S) [(modulePullback R S φ).Additive]
    {N : SheafOfModules.{u + 1} (ringCatSheaf R)} {I : Type*} [Fintype I]
    (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ N))
    (π : I → (N ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) (h : ∑ i, π i ≫ ι i = 𝟙 N) {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (m : ((modulePullback R S φ).obj N).val.obj (op U)) :
    ∃ c : I → (ringCatSheaf S).obj.obj (op U), m = ∑ i, c i • modulePullbackPointValue φ N q
      ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V))) := by
  let P := modulePullback R S φ
  have h1 : ∑ i, P.map (π i) ≫ P.map (ι i) = 𝟙 (P.obj N) := by
    rw [← P.map_id, ← h, P.map_sum]
    exact Finset.sum_congr rfl fun i _ => (P.map_comp _ _).symm
  choose c hc using fun i => unit_section_eq_smul φ q ((P.map (π i)).val.app (op U) m)
  refine ⟨c, ?_⟩
  have h2 : m = ∑ i, (P.map (π i) ≫ P.map (ι i)).val.app (op U) m :=
    (congrArg (fun k : P.obj N ⟶ P.obj N => k.val.app (op U) m) h1).symm.trans
      (sum_val_app Finset.univ (fun i => P.map (π i) ≫ P.map (ι i)) U m)
  refine h2.trans (Finset.sum_congr rfl fun i _ => ?_)
  refine (congrArg ((P.map (ι i)).val.app (op U)).hom (hc i)).trans ?_
  refine (map_smul ((P.map (ι i)).val.app (op U)).hom (c i) _).trans ?_
  exact congrArg (c i • ·) (modulePullbackPointValue_naturality φ (ι i) q _)

/-- Two sections of the dual of the pullback of `N` which have the same values at the pullbacks, at one point, of
the sections of a frame of `N` are equal. -/
theorem evaluateSheafDualSection_ext_frame (φ : RingedToposMorphism R S) [(modulePullback R S φ).Additive]
    {N : SheafOfModules.{u + 1} (ringCatSheaf R)} {I : Type*} [Fintype I]
    (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ N))
    (π : I → (N ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) (h : ∑ i, π i ≫ ι i = 𝟙 N) {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (x y : (SheafOfModules.dual ((modulePullback R S φ).obj N)).val.obj (op U))
    (hxy : ∀ i, evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q
          ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) x =
        evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q
          ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) y) : x = y := by
  refine evaluateSheafDualSection_ext x y fun U' g s => ?_
  obtain ⟨c, hc⟩ := modulePullback_section_eq_sum_frame φ ι π h
    ((φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.map g.op q) s
  have key : ∀ z : (SheafOfModules.dual ((modulePullback R S φ).obj N)).val.obj (op U),
      evaluateSheafDualSection S ((modulePullback R S φ).obj N) U' s
          ((SheafOfModules.dual ((modulePullback R S φ).obj N)).val.map g.op z) =
        ∑ i, c i * (ringCatSheaf S).obj.map g.op (evaluateSheafDualSection S ((modulePullback R S φ).obj N) U
          (modulePullbackPointValue φ N q ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) z) := by
    intro z
    refine (congrArg (fun t => evaluateSheafDualSection S ((modulePullback R S φ).obj N) U' t
      ((SheafOfModules.dual ((modulePullback R S φ).obj N)).val.map g.op z)) hc).trans ?_
    refine (evaluateSheafDualSection_sum_smul_left Finset.univ U' c _ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_
    exact (congrArg (fun t => evaluateSheafDualSection S ((modulePullback R S φ).obj N) U' t
      ((SheafOfModules.dual ((modulePullback R S φ).obj N)).val.map g.op z))
        (modulePullbackPointValue_restrict φ N g q _)).trans (evaluateSheafDualSection_map g _ z)
  refine (key x).trans (Eq.trans ?_ (key y).symm)
  exact Finset.sum_congr rfl fun i _ => congrArg (fun r => c i * (ringCatSheaf S).obj.map g.op r) (hxy i)

/-- For maps `π i` from `N` to the unit module and sections `c i` of the ring over `U`, there is a section of the
dual of the pullback of `N` over `U` whose value at the pullback of a section `s` of `N` at any point `q` is the
sum of the products of `c i` with the pullback at `q` of the ring section `π i s`. -/
theorem exists_pullback_dualSection_combination (φ : RingedToposMorphism R S)
    {N : SheafOfModules.{u + 1} (ringCatSheaf R)} {I : Type*} [Fintype I]
    (π : I → (N ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) {U : D}
    (c : I → (ringCatSheaf S).obj.obj (op U)) :
    ∃ x : (SheafOfModules.dual ((modulePullback R S φ).obj N)).val.obj (op U), ∀ {V : C}
      (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
      (s : N.val.obj (op V)),
      evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q s) x =
        ∑ i, c i * (show (ringCatSheaf S).obj.obj (op U) from
          cotangentPulledBackRingSections φ.geometric φ.structureMap q ((π i).val.app (op V) s)) := by
  letI : (modulePullback R S φ).Monoidal := modulePullbackMonoidal R S φ
  obtain ⟨x, hx⟩ := exists_dualSection_combination
    (fun i => (modulePullback R S φ).map (π i) ≫ Functor.OplaxMonoidal.η (modulePullback R S φ)) U c
  refine ⟨x, fun {V} q s => (hx _).trans (Finset.sum_congr rfl fun i _ => congrArg (c i * ·) ?_)⟩
  refine (congrArg ((Functor.OplaxMonoidal.η (modulePullback R S φ)).val.app (op U))
    (modulePullbackPointValue_naturality φ (π i) q s)).trans ?_
  exact pointValue_unit φ q _

end HodgeAtoms.Stack
