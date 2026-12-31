module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.frame
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.chart_flat_coefficients_public.evaluateSheafDualSection.laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.relative_cech_augmentation_pullback_face_cartesian.point_ext

/-!
# Boundaries in the dual of a pulled back two-term complex, read on frames
-/

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite MonoidalCategory MonoidalClosed
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped BigOperators

namespace HodgeAtoms.Stack

universe u

variable {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
  [HasWeakSheafify J AddCommGrpCat.{u + 1}] [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  [HasSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
  {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}

/-- The value of the pullback of a dual section along the pullback of `δ : N₁ ⟶ N₀` at the pullback of a section
`s` of `N₁` is its value at the pullback of `δ s`. -/
private theorem evaluate_pre_pullback (φ : RingedToposMorphism R S) {N₁ N₀ : SheafOfModules.{u + 1} (ringCatSheaf R)}
    (δ : N₁ ⟶ N₀) {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (s : N₁.val.obj (op V)) (a : (SheafOfModules.dual ((modulePullback R S φ).obj N₀)).val.obj (op U)) :
    evaluateSheafDualSection S ((modulePullback R S φ).obj N₁) U (modulePullbackPointValue φ N₁ q s)
        (((pre ((modulePullback R S φ).map δ)).app
          (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)))).val.app (op U) a) =
      evaluateSheafDualSection S ((modulePullback R S φ).obj N₀) U
        (modulePullbackPointValue φ N₀ q (δ.val.app (op V) s)) a :=
  (evaluateSheafDualSection_pre ((modulePullback R S φ).map δ) _ a).trans
    (congrArg (fun t => evaluateSheafDualSection S ((modulePullback R S φ).obj N₀) U t a)
      (modulePullbackPointValue_naturality φ δ q s))

/-- The value of a dual section of the pullback of `N` at the pullback of any section `s` of `N` in terms of its
values on a frame. -/
theorem evaluate_eq_sum_frame (φ : RingedToposMorphism R S) {N : SheafOfModules.{u + 1} (ringCatSheaf R)}
    {I : Type*} [Fintype I] (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ N))
    (π : I → (N ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) (h : ∑ i, π i ≫ ι i = 𝟙 N) {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (s : N.val.obj (op V)) (a : (SheafOfModules.dual ((modulePullback R S φ).obj N)).val.obj (op U)) :
    evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q s) a =
      ∑ i, evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q
          ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) a *
        (show (ringCatSheaf S).obj.obj (op U) from
          cotangentPulledBackRingSections φ.geometric φ.structureMap q ((π i).val.app (op V) s)) := by
  have hs : s = ∑ i, (show (ringCatSheaf R).obj.obj (op V) from (π i).val.app (op V) s) •
      (ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)) := by
    refine (congrArg (fun k : N ⟶ N => k.val.app (op V) s) h).symm.trans ?_
    refine (map_sum (AddMonoidHom.mk' (fun g : N ⟶ N => (g.val.app (op V)).hom s) fun _ _ => rfl)
      (fun i => π i ≫ ι i) Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_)
    let r : (ringCatSheaf R).obj.obj (op V) := (π i).val.app (op V) s
    refine Eq.trans ?_ (map_smul ((ι i).val.app (op V)).hom r (1 : (ringCatSheaf R).obj.obj (op V)))
    exact congrArg ((ι i).val.app (op V)).hom (mul_one r).symm
  let ev : N.val.obj (op V) →+ (ringCatSheaf S).obj.obj (op U) := AddMonoidHom.mk'
    (fun t => evaluateSheafDualSection S ((modulePullback R S φ).obj N) U (modulePullbackPointValue φ N q t) a)
    fun t t' => (congrArg (fun z => evaluateSheafDualSection S ((modulePullback R S φ).obj N) U z a)
      ((modulePullbackPointValue_linear φ N q).1 t t')).trans (evaluateSheafDualSection_add_left _ _ a)
  refine (congrArg ev hs).trans ((map_sum ev _ Finset.univ).trans (Finset.sum_congr rfl fun i _ => ?_))
  refine (congrArg (fun z => evaluateSheafDualSection S ((modulePullback R S φ).obj N) U z a)
    ((modulePullbackPointValue_linear φ N q).2 _ _)).trans ?_
  exact (evaluateSheafDualSection_smul_left _ _ a).trans
    (mul_comm (G := S.obj.obj (op U)) _ _)

/-- Let `δ : N₁ ⟶ N₀` be a map of modules with frames, `q` a point and `ξ` a section of the dual of the pullback
of `N₁`. Then `ξ` comes from a section of the dual of the pullback of `N₀` exactly when there are functions `c j`
such that the value of `ξ` on the frame section `s i` of `N₁` is the sum of the products of `c j` with the pullback of
the coefficient of `δ (s i)` on the frame of `N₀`. -/
theorem exists_pre_eq_iff_frame (φ : RingedToposMorphism R S) [(modulePullback R S φ).Additive]
    {N₁ N₀ : SheafOfModules.{u + 1} (ringCatSheaf R)} (δ : N₁ ⟶ N₀) {I I' : Type*} [Fintype I] [Fintype I']
    (ι : I → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ N₁))
    (π : I → (N₁ ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) (h : ∑ i, π i ≫ ι i = 𝟙 N₁)
    (ι' : I' → (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)) ⟶ N₀))
    (π' : I' → (N₀ ⟶ 𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf R)))) (h' : ∑ j, π' j ≫ ι' j = 𝟙 N₀)
    {V : C} {U : D}
    (q : (φ.geometric.L.obj ((presheafToSheaf J (Type (u + 1))).obj (yoneda.obj V))).obj.obj (op U))
    (ξ : (SheafOfModules.dual ((modulePullback R S φ).obj N₁)).val.obj (op U)) :
    (∃ a : (SheafOfModules.dual ((modulePullback R S φ).obj N₀)).val.obj (op U),
      ((pre ((modulePullback R S φ).map δ)).app
        (𝟙_ (SheafOfModules.{u + 1} (ringCatSheaf S)))).val.app (op U) a = ξ) ↔
    ∃ c : I' → (ringCatSheaf S).obj.obj (op U), ∀ i,
      evaluateSheafDualSection S ((modulePullback R S φ).obj N₁) U (modulePullbackPointValue φ N₁ q
          ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) ξ =
        ∑ j, c j * (show (ringCatSheaf S).obj.obj (op U) from
          cotangentPulledBackRingSections φ.geometric φ.structureMap q ((π' j).val.app (op V)
            (δ.val.app (op V) ((ι i).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))))) := by
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun j => evaluateSheafDualSection S ((modulePullback R S φ).obj N₀) U (modulePullbackPointValue φ N₀ q
      ((ι' j).val.app (op V) (1 : (ringCatSheaf R).obj.obj (op V)))) a, fun i => ?_⟩
    exact (evaluate_pre_pullback φ δ q _ a).trans (evaluate_eq_sum_frame φ ι' π' h' q _ a)
  · rintro ⟨c, hc⟩
    obtain ⟨a, ha⟩ := exists_pullback_dualSection_combination φ π' (U := U) c
    refine ⟨a, evaluateSheafDualSection_ext_frame φ ι π h q _ ξ fun i => ?_⟩
    exact (evaluate_pre_pullback φ δ q _ a).trans ((ha q _).trans (hc i).symm)

end HodgeAtoms.Stack
