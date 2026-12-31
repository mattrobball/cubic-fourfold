module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.point_data
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.simplicial_space_etale_ringed_morphism
public import StacksFrontier.CategoryTheory.Sites.Point.ModuleStalkDerived
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.degree_zero_augmentation
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_rank.degree_chart_iso
import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.obstruction_rank.differential_rank.scheme_smooth_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_descent_module_counit_affine_levelwise.relative_cech_counit_section_bijective_of_split_chart.relative_cech_counit_reflect_bijective_of_split.simplicial_degree_module_restriction.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_augmented_topos.relative_cotangent_etale_pullback_covering_public.degreeInclusion.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cech_split_pullback_sections.relative_cech_identity_chart_comparison.relative_cech_vertical_chart_sections.degree_value
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.Concepts.ulift_discrete_hom_subsingleton
import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.comparison_exists_unique.pullback_exists
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatStalk
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open Stacks (moduleStalkGerm ringStalkGerm commRingSheafToRingSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u w

local notation "Ringed" a:arg =>
  SimplicialSpaceEtaleSite.ringedToposMorphism a
    (SimplicialSpaceEtaleSite.pullbackFunctor_isSiteMorphism a)

local notation "SpaceMap" m:arg =>
  HodgeAtoms.Stack.ofPresheafHom
    (InducedCategory.Hom.hom m : AlgSpace.toPresheaf.obj _ ⟶ AlgSpace.toPresheaf.obj _)

/-- Spanning half of `stalk_free_of_chart_basis`: the germs of the chart basis span the stalk. -/
private theorem stalk_span_of_chart_basis
    {D : Type (u + 1)} [SmallCategory.{u + 1} D] {Ktop : GrothendieckTopology D}
    {E : Type (u + 1)} [SmallCategory.{u + 1} E]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (q : Ktop.Point)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf S))
    (r : ℕ)
    (H : E ⥤ D) (V_et : E) (y₀ : q.fiber.obj (H.obj V_et))
    (b : ∀ (W : E), (W ⟶ V_et) → ULift.{u + 1} (Fin r) → M'.val.obj (op (H.obj W)))
    (hb_nat : ∀ {W' W : E} (g : W' ⟶ W) (f : W ⟶ V_et) (j : ULift.{u + 1} (Fin r)),
      (M'.val.map (H.map g).op).hom (b W f j) = b W' (g ≫ f) j)
    (hb_bij : ∀ (W : E) (f : W ⟶ V_et),
      Function.Bijective (Fintype.linearCombination
        (↥((ringCatSheaf S).obj.obj (op (H.obj W)))) (b W f)))
    (hlift : ∀ (A_c : E) (W : D) (_ : q.fiber.obj W) (f : W ⟶ H.obj A_c),
      ∃ (W_c : E) (f_c : W_c ⟶ A_c) (e : H.obj W_c ≅ W), e.hom ≫ f = H.map f_c) :
    let β : ULift.{u + 1} (Fin r) → ↥(Stacks.moduleStalk q S M') :=
      fun j => Stacks.moduleStalkGerm q S M' (H.obj V_et) y₀ (b V_et (𝟙 V_et) j)
    ⊤ ≤ Submodule.span ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      (Set.range β) := by
  intro β
  have hgerm_b : ∀ (W_c : E) (f_c : W_c ⟶ V_et) (w_c : q.fiber.obj (H.obj W_c)),
      q.fiber.map (H.map f_c) w_c = y₀ → ∀ j : ULift.{u + 1} (Fin r),
        Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (b W_c f_c j) = β j := by
    intro W_c f_c w_c hwc j
    have hr := Stacks.moduleStalkGerm_restrict q S M' (H.map f_c) w_c (b V_et (𝟙 V_et) j)
    rw [hwc, hb_nat f_c (𝟙 V_et) j, Category.comp_id] at hr
    exact hr
  rintro m -
  obtain ⟨U₀, x, s, rfl⟩ := Stacks.moduleStalkGerm_jointly_surjective q S M' m
  obtain ⟨W, w, g, p, hg, hp⟩ :=
    Stacks.exists_common_neighborhood₂ q
      (fun _ : PUnit.{1} => U₀) (fun _ : PUnit.{1} => H.obj V_et) (fun _ => x) (fun _ => y₀)
  have hgU : q.fiber.map (g PUnit.unit) w = x := hg PUnit.unit
  have hpY : q.fiber.map (p PUnit.unit) w = y₀ := hp PUnit.unit
  obtain ⟨W_c, f_c, e, he⟩ := hlift V_et W w (p PUnit.unit)
  let w_c : q.fiber.obj (H.obj W_c) := q.fiber.map e.inv w
  have hew : q.fiber.map e.hom w_c = w := by
    change (q.fiber.map e.inv ≫ q.fiber.map e.hom) w = w
    rw [← q.fiber.map_comp, e.inv_hom_id, q.fiber.map_id]
    rfl
  have hgWc : q.fiber.map (e.hom ≫ g PUnit.unit) w_c = x := by
    rw [q.fiber.map_comp]
    change q.fiber.map (g PUnit.unit) (q.fiber.map e.hom w_c) = x
    rw [hew, hgU]
  have hfWc : q.fiber.map (H.map f_c) w_c = y₀ := by
    rw [← he, q.fiber.map_comp]
    change q.fiber.map (p PUnit.unit) (q.fiber.map e.hom w_c) = y₀
    rw [hew, hpY]
  have hm : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
        ((M'.val.map (e.hom ≫ g PUnit.unit).op).hom s) =
      Stacks.moduleStalkGerm q S M' U₀ x s := by
    rw [Stacks.moduleStalkGerm_restrict q S M' (e.hom ≫ g PUnit.unit) w_c s, hgWc]
  rw [← hm]
  obtain ⟨c, hc⟩ := (hb_bij W_c f_c).2 ((M'.val.map (e.hom ≫ g PUnit.unit).op).hom s)
  rw [Fintype.linearCombination_apply] at hc
  have hmap : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
        (∑ i, c i • b W_c f_c i) =
      ∑ i, Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (c i • b W_c f_c i) :=
    _root_.map_sum _ _ _
  have key : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
        ((M'.val.map (e.hom ≫ g PUnit.unit).op).hom s) =
      ∑ i, Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (c i • b W_c f_c i) :=
    (congrArg (Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c) hc.symm).trans hmap
  refine key ▸ Submodule.sum_mem _ fun j _ => ?_
  have hsm : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (c j • b W_c f_c j) =
      ringStalkGerm q S (H.obj W_c) w_c (c j) • β j := by
    show Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
        ((c j : ↥((commRingSheafToRingSheaf S).obj.obj (op (H.obj W_c)))) •
          (b W_c f_c j : M'.val.obj (op (H.obj W_c)))) = _
    calc Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
          ((c j : ↥((commRingSheafToRingSheaf S).obj.obj (op (H.obj W_c)))) •
            (b W_c f_c j : M'.val.obj (op (H.obj W_c))))
        = ringStalkGerm q S (H.obj W_c) w_c (c j) •
            Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (b W_c f_c j) :=
          Stacks.moduleStalkGerm_smul q S M' (H.obj W_c) w_c _ _
      _ = ringStalkGerm q S (H.obj W_c) w_c (c j) • β j :=
          congrArg (fun z => ringStalkGerm q S (H.obj W_c) w_c (c j) • z)
            (hgerm_b W_c f_c w_c hfWc j)
  refine hsm ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Linear independence half of `stalk_free_of_chart_basis`. -/
private theorem stalk_linearIndependent_of_chart_basis
    {D : Type (u + 1)} [SmallCategory.{u + 1} D] {Ktop : GrothendieckTopology D}
    {E : Type (u + 1)} [SmallCategory.{u + 1} E]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (q : Ktop.Point)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf S))
    (r : ℕ)
    (H : E ⥤ D) (V_et : E) (y₀ : q.fiber.obj (H.obj V_et))
    (b : ∀ (W : E), (W ⟶ V_et) → ULift.{u + 1} (Fin r) → M'.val.obj (op (H.obj W)))
    (hb_nat : ∀ {W' W : E} (g : W' ⟶ W) (f : W ⟶ V_et) (j : ULift.{u + 1} (Fin r)),
      (M'.val.map (H.map g).op).hom (b W f j) = b W' (g ≫ f) j)
    (hb_bij : ∀ (W : E) (f : W ⟶ V_et),
      Function.Bijective (Fintype.linearCombination
        (↥((ringCatSheaf S).obj.obj (op (H.obj W)))) (b W f)))
    (hlift : ∀ (A_c : E) (W : D) (_ : q.fiber.obj W) (f : W ⟶ H.obj A_c),
      ∃ (W_c : E) (f_c : W_c ⟶ A_c) (e : H.obj W_c ≅ W), e.hom ≫ f = H.map f_c) :
    let β : ULift.{u + 1} (Fin r) → ↥(Stacks.moduleStalk q S M') :=
      fun j => Stacks.moduleStalkGerm q S M' (H.obj V_et) y₀ (b V_et (𝟙 V_et) j)
    LinearIndependent ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj) β := by
  intro β
  classical
  let I₀ := ULift.{u + 1} (Fin r)
  have hgerm_b : ∀ (W_c : E) (f_c : W_c ⟶ V_et) (w_c : q.fiber.obj (H.obj W_c)),
      q.fiber.map (H.map f_c) w_c = y₀ → ∀ j : I₀,
        Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (b W_c f_c j) = β j := by
    intro W_c f_c w_c hwc j
    have hr := Stacks.moduleStalkGerm_restrict q S M' (H.map f_c) w_c (b V_et (𝟙 V_et) j)
    rw [hwc, hb_nat f_c (𝟙 V_et) j, Category.comp_id] at hr
    exact hr
  rw [Fintype.linearIndependent_iff]
  intro c hc
  choose U₁ ξ₁ a₁ ha₁ using fun j => Stacks.ringStalkGerm_jointly_surjective q S (c j)
  obtain ⟨W, w, g, p, hg, hp⟩ :=
    Stacks.exists_common_neighborhood₂ q
      (fun _ : PUnit.{1} => H.obj V_et) U₁ (fun _ => y₀) ξ₁
  have hgY : q.fiber.map (g PUnit.unit) w = y₀ := hg PUnit.unit
  obtain ⟨W_c, f_c, e, he⟩ := hlift V_et W w (g PUnit.unit)
  let w_c : q.fiber.obj (H.obj W_c) := q.fiber.map e.inv w
  have hew : q.fiber.map e.hom w_c = w := by
    change (q.fiber.map e.inv ≫ q.fiber.map e.hom) w = w
    rw [← q.fiber.map_comp, e.inv_hom_id, q.fiber.map_id]
    rfl
  have hfWc : q.fiber.map (H.map f_c) w_c = y₀ := by
    rw [← he, q.fiber.map_comp]
    change q.fiber.map (g PUnit.unit) (q.fiber.map e.hom w_c) = y₀
    rw [hew, hgY]
  have hp₁ : ∀ j, q.fiber.map (e.hom ≫ p j) w_c = ξ₁ j := fun j => by
    rw [q.fiber.map_comp]
    change q.fiber.map (p j) (q.fiber.map e.hom w_c) = ξ₁ j
    rw [hew, hp j]
  let a : I₀ → ↥((ringCatSheaf S).obj.obj (op (H.obj W_c))) :=
    fun j => (ringCatSheaf S).obj.map (e.hom ≫ p j).op (a₁ j)
  have ha : ∀ j, ringStalkGerm q S (H.obj W_c) w_c (a j) = c j := fun j =>
    (Stacks.ringStalkGerm_restrict q S (e.hom ≫ p j) w_c (a₁ j)).trans
      (by rw [hp₁ j]; exact ha₁ j)
  have hcW : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (∑ j, a j • b W_c f_c j) = 0 := by
    have hmapg : Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (∑ j, a j • b W_c f_c j) =
        ∑ j, Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (a j • b W_c f_c j) :=
      _root_.map_sum _ _ _
    have hterm : ∀ j, Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (a j • b W_c f_c j) =
        c j • β j := fun j => by
      show Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
          ((a j : ↥((commRingSheafToRingSheaf S).obj.obj (op (H.obj W_c)))) •
            (b W_c f_c j : M'.val.obj (op (H.obj W_c)))) = _
      calc Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c
            ((a j : ↥((commRingSheafToRingSheaf S).obj.obj (op (H.obj W_c)))) •
              (b W_c f_c j : M'.val.obj (op (H.obj W_c))))
          = ringStalkGerm q S (H.obj W_c) w_c (a j) •
              Stacks.moduleStalkGerm q S M' (H.obj W_c) w_c (b W_c f_c j) :=
            Stacks.moduleStalkGerm_smul q S M' (H.obj W_c) w_c _ _
        _ = ringStalkGerm q S (H.obj W_c) w_c (a j) • β j :=
            congrArg (fun z => ringStalkGerm q S (H.obj W_c) w_c (a j) • z)
              (hgerm_b W_c f_c w_c hfWc j)
        _ = c j • β j := congrArg (fun z => z • β j) (ha j)
    exact hmapg.trans ((Finset.sum_congr rfl fun j _ => hterm j).trans hc)
  obtain ⟨W'', g'', w', hg'', res⟩ :=
    Stacks.exists_restrict_eq_zero_of_moduleStalkGerm_eq_zero q S M' (H.obj W_c) w_c _ hcW
  obtain ⟨W''_c, g''_c, e'', he''⟩ := hlift W_c W'' w' g''
  let w''_c : q.fiber.obj (H.obj W''_c) := q.fiber.map e''.inv w'
  have he''w : q.fiber.map e''.hom w''_c = w' := by
    change (q.fiber.map e''.inv ≫ q.fiber.map e''.hom) w' = w'
    rw [← q.fiber.map_comp, e''.inv_hom_id, q.fiber.map_id]
    rfl
  have hg''c : q.fiber.map (H.map g''_c) w''_c = w_c := by
    rw [← he'', q.fiber.map_comp]
    change q.fiber.map g'' (q.fiber.map e''.hom w''_c) = w_c
    rw [he''w, hg'']
  have res' : (M'.val.map (H.map g''_c).op).hom (∑ j, a j • b W_c f_c j) = 0 := by
    rw [← he'', op_comp, PresheafOfModules.map_comp_apply]
    change (M'.val.map e''.hom.op).hom ((M'.val.map g''.op).hom (∑ j, a j • b W_c f_c j)) = 0
    rw [res]
    exact map_zero _
  let a'' : I₀ → ↥((ringCatSheaf S).obj.obj (op (H.obj W''_c))) :=
    fun j => ((ringCatSheaf S).obj.map (H.map g''_c).op).hom (a j)
  have hsum : (∑ j, a'' j • b W''_c (g''_c ≫ f_c) j) = 0 := by
    have hterm2 : ∀ j, (M'.val.map (H.map g''_c).op).hom (a j • b W_c f_c j) =
        a'' j • b W''_c (g''_c ≫ f_c) j := fun j => by
      have h2 := PresheafOfModules.map_smul M'.val (H.map g''_c).op (a j) (b W_c f_c j)
      rw [hb_nat g''_c f_c j] at h2
      exact h2
    have hmap_sum : (M'.val.map (H.map g''_c).op).hom (∑ j, a j • b W_c f_c j) =
        ∑ j, (M'.val.map (H.map g''_c).op).hom (a j • b W_c f_c j) :=
      _root_.map_sum _ _ _
    exact (Finset.sum_congr rfl fun j _ => (hterm2 j).symm).trans (hmap_sum.symm.trans res')
  have h0 : Fintype.linearCombination
      (↥((ringCatSheaf S).obj.obj (op (H.obj W''_c))))
      (b W''_c (g''_c ≫ f_c)) a'' = 0 := hsum
  have ha'' : a'' = 0 := (hb_bij W''_c (g''_c ≫ f_c)).1 (h0.trans (map_zero _).symm)
  intro j
  have hj : a'' j = 0 := by
    have hj0 := congrFun ha'' j
    simpa only [Pi.zero_apply] using hj0
  have hr1 : ringStalkGerm q S (H.obj W''_c) w''_c (a'' j) = 0 := by
    rw [hj]; exact map_zero _
  rw [Stacks.ringStalkGerm_restrict q S (H.map g''_c) w''_c (a j), hg''c, ha j] at hr1
  exact hr1

/-- An `R`-module in `ModuleCat R` equipped with a finite linearly independent spanning family
indexed by `I` is isomorphic to the free module `I → R`. -/
private theorem moduleCat_nonempty_iso_pi_of_basis {R : Type w} [Ring R] (N : ModuleCat.{w} R)
    (I : Type w) [Fintype I] [DecidableEq I] (β : I → N)
    (hli : LinearIndependent R β) (hspan : ⊤ ≤ Submodule.span R (Set.range β)) :
    Nonempty (N ≅ ModuleCat.of R (I → R)) := by
  let e : ↥N ≃ₗ[R] (I → R) := (Module.Basis.mk hli hspan).equivFun
  exact ⟨{ hom := ModuleCat.ofHom e.toLinearMap
           inv := ModuleCat.ofHom e.symm.toLinearMap
           hom_inv_id := ModuleCat.hom_ext (by
             show e.symm.toLinearMap ∘ₗ e.toLinearMap = LinearMap.id
             exact LinearMap.ext fun x => e.symm_apply_apply x)
           inv_hom_id := ModuleCat.hom_ext (by
             show e.toLinearMap ∘ₗ e.symm.toLinearMap = LinearMap.id
             exact LinearMap.ext fun x => e.apply_symm_apply x) }⟩

/-- Abstract stalk-freeness criterion: if a module sheaf `M'` on a site `(D, Ktop)` admits a
functorial rank-`r` basis over objects coming from a functor `H : E ⥤ D` over a chart `V_et`
whose image has a fiber point `y₀` at `q`, and every refinement of any `H.obj A_c` in the fiber
of `q` lifts along `H`, then the stalk of `M'` at `q` is free of rank `r`. -/
private theorem stalk_free_of_chart_basis
    {D : Type (u + 1)} [SmallCategory.{u + 1} D] {Ktop : GrothendieckTopology D}
    {E : Type (u + 1)} [SmallCategory.{u + 1} E]
    (S : Sheaf Ktop CommRingCat.{u + 1})
    (q : Ktop.Point)
    (M' : SheafOfModules.{u + 1} (ringCatSheaf S))
    (r : ℕ)
    (H : E ⥤ D) (V_et : E) (y₀ : q.fiber.obj (H.obj V_et))
    (b : ∀ (W : E), (W ⟶ V_et) → ULift.{u + 1} (Fin r) → M'.val.obj (op (H.obj W)))
    (hb_nat : ∀ {W' W : E} (g : W' ⟶ W) (f : W ⟶ V_et) (j : ULift.{u + 1} (Fin r)),
      (M'.val.map (H.map g).op).hom (b W f j) = b W' (g ≫ f) j)
    (hb_bij : ∀ (W : E) (f : W ⟶ V_et),
      Function.Bijective (Fintype.linearCombination
        (↥((ringCatSheaf S).obj.obj (op (H.obj W)))) (b W f)))
    (hlift : ∀ (A_c : E) (W : D) (_ : q.fiber.obj W) (f : W ⟶ H.obj A_c),
      ∃ (W_c : E) (f_c : W_c ⟶ A_c) (e : H.obj W_c ≅ W), e.hom ≫ f = H.map f_c) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q S).obj M' ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)) := by
  let β : ULift.{u + 1} (Fin r) → ↥(Stacks.moduleStalk q S M') :=
    fun j => Stacks.moduleStalkGerm q S M' (H.obj V_et) y₀ (b V_et (𝟙 V_et) j)
  have hspan : ⊤ ≤ Submodule.span ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj)
      (Set.range β) :=
    stalk_span_of_chart_basis S q M' r H V_et y₀ b hb_nat hb_bij hlift
  have hli : LinearIndependent
      ↥((q.presheafFiber (A := CommRingCat.{u + 1})).obj S.obj) β :=
    stalk_linearIndependent_of_chart_basis S q M' r H V_et y₀ b hb_nat hb_bij hlift
  exact moduleCat_nonempty_iso_pi_of_basis (Stacks.moduleStalk q S M')
    (ULift.{u + 1} (Fin r)) β hli hspan

/-- Under `hlevel`, any morphism `f : W ⟶ H.obj A_c` in `SimplicialSpaceEtaleSite U` from an
object `W` with a nonempty fiber at `q` stays at simplicial degree `n` and lifts along
`H = sliceChartFunctor hUn Z_U ⋙ Over.forget Z_U ⋙ degreeInclusion U n`. -/
private theorem lift_total_hom_to_chart
    {U : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}}
    (q : (SimplicialSpaceEtaleSite.topology U).Point) (n : SemiSimplexCategoryᵒᵖ)
    (hlevel : ∀ X : SimplicialSpaceEtaleSite U, Nonempty (q.fiber.obj X) →
      X.obj.right.unop.len ≤ n.unop.len)
    (Z_U : AlgebraicSpaceEtaleObject (ofAlgSpace (U.obj n)).toSchPseudofunctor)
    (A_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor)
    (W : SimplicialSpaceEtaleSite U) (w : q.fiber.obj W)
    (f : W ⟶ (sliceChartFunctor (algebraicSpace_isDeligneMumford (U.obj n)) Z_U ⋙
      Over.forget Z_U ⋙ SimplicialSpaceEtaleSite.degreeInclusion U n).obj A_c) :
    let hUn := algebraicSpace_isDeligneMumford (U.obj n)
    let H := sliceChartFunctor hUn Z_U ⋙ Over.forget Z_U ⋙
      SimplicialSpaceEtaleSite.degreeInclusion U n
    ∃ (W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor)
      (f_c : W_c ⟶ A_c) (e : H.obj W_c ≅ W), e.hom ≫ f = H.map f_c := by
  intro hUn H
  have hle1 : n.unop.len ≤ W.obj.right.unop.len := by
    have hinj := (SemiSimplexCategory.homEquiv f.hom.right.unop).injective
    have hcard := Fintype.card_le_of_injective _ hinj
    rw [Fintype.card_fin, Fintype.card_fin] at hcard
    exact Nat.le_of_succ_le_succ hcard
  have hle2 : W.obj.right.unop.len ≤ n.unop.len := hlevel W ⟨w⟩
  have hW_deg : W.obj.right = n :=
    Opposite.unop_injective (SemiSimplexCategory.ext (le_antisymm hle2 hle1))
  rcases W with ⟨⟨W_left, W_right, W_hom⟩, hW_et⟩
  dsimp only at hW_deg
  subst W_right
  let W_tot : SimplicialSpaceEtaleSite U := ⟨⟨W_left, n, W_hom⟩, hW_et⟩
  let W_n : AlgebraicSpaceEtaleObject (ofAlgSpace (U.obj n)).toSchPseudofunctor :=
    ⟨W_left, SpaceMap W_hom, (isEtaleSpaceHom_iff _).1 hW_et⟩
  have hW_eq : (SimplicialSpaceEtaleSite.degreeInclusion U n).obj W_n = W_tot :=
    SimplicialSpaceEtaleSite.degreeInclusion_obj_of_total W_tot
  have _ : (SimplicialSpaceEtaleSite.degreeInclusion U n).Full := degreeInclusion_full U n
  let f_tot : (SimplicialSpaceEtaleSite.degreeInclusion U n).obj W_n ⟶
      (SimplicialSpaceEtaleSite.degreeInclusion U n).obj (sliceChartObj Z_U A_c) :=
    eqToHom hW_eq ≫ f
  let f_n : W_n ⟶ sliceChartObj Z_U A_c :=
    (SimplicialSpaceEtaleSite.degreeInclusion U n).preimage f_tot
  have hf_n : (SimplicialSpaceEtaleSite.degreeInclusion U n).map f_n = f_tot :=
    Functor.map_preimage _ f_tot
  have hφ_et : IsEtaleSpaceHom f_n.φ := etaleSiteHom_isEtale (ofAlgSpace (U.obj n)) hUn f_n
  let W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor :=
    ⟨W_n.V, (SpaceMap f_n.φ).vcomp A_c.v,
      compositionRepresentableEtale _ _ ((isEtaleSpaceHom_iff _).1 hφ_et) A_c.isEtale⟩
  let f_c : W_c ⟶ A_c := ⟨f_n.φ, Iso.refl _⟩
  -- Build the isomorphism `sliceChartObj Z_U W_c ≅ W_n` with `φ = 𝟙 W_n.V`.
  have hsub : ∀ {T : LocallyDiscrete Scheme.{u}ᵒᵖ}
      {a b : (ofAlgSpace (U.obj n)).toSchPseudofunctor.obj T} (h₁ h₂ : a ⟶ b), h₁ = h₂ :=
    fun h₁ h₂ => uliftDiscrete_hom_subsingleton h₁ h₂
  have hpt : ∀ (T : Scheme.{u}ᵒᵖ) (x : W_n.V.obj.obj T),
      (((sliceChartObj Z_U W_c).v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) =
      ((W_n.v.app ⟨T⟩).toFunctor.obj (ULift.up (Discrete.mk x))) := by
    intro T x
    have hf_iso := (f_n.α T x).hom
    have heq := Pseudofunctor.ofPresheaf.eq_of_hom (X := T) hf_iso
    exact congrArg (fun z => ULift.up (Discrete.mk z)) heq.symm
  let e_hom_iso : @Iso ((ofAlgSpace W_n.V).toSchPseudofunctor ⟶
      (ofAlgSpace (U.obj n)).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((SpaceMap (𝟙 W_n.V)).vcomp W_n.v) (sliceChartObj Z_U W_c).v :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (hpt T.as x.down.as).symm)
        (fun _ => hsub _ _)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; exact hsub _ _)
  let e_inv_iso : @Iso ((ofAlgSpace W_n.V).toSchPseudofunctor ⟶
      (ofAlgSpace (U.obj n)).toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory
      ((SpaceMap (𝟙 W_n.V)).vcomp (sliceChartObj Z_U W_c).v) W_n.v :=
    Pseudofunctor.StrongTrans.isoMk
      (fun T => Cat.Hom.isoMk (NatIso.ofComponents
        (fun x => eqToIso (hpt T.as x.down.as))
        (fun _ => hsub _ _)))
      (fun _ => by apply Cat.Hom₂.ext; ext _; exact hsub _ _)
  let e_n : sliceChartObj Z_U W_c ≅ W_n :=
    { hom := ⟨𝟙 W_n.V, e_hom_iso.symm⟩
      inv := ⟨𝟙 W_n.V, e_inv_iso.symm⟩
      hom_inv_id := EtaleSiteHom.ext_α (Category.id_comp _)
        (fun _ _ => heq_of_eq (hsub _ _))
      inv_hom_id := EtaleSiteHom.ext_α (Category.id_comp _)
        (fun _ _ => heq_of_eq (hsub _ _)) }
  have hcomp_n : e_n.hom ≫ f_n = sliceChartMorphism hUn Z_U f_c :=
    EtaleSiteHom.ext_α (Category.id_comp _) (fun _ _ => heq_of_eq (hsub _ _))
  let e : H.obj W_c ≅ W_tot :=
    (SimplicialSpaceEtaleSite.degreeInclusion U n).mapIso e_n ≪≫ eqToIso hW_eq
  refine ⟨W_c, f_c, e, ?_⟩
  change ((SimplicialSpaceEtaleSite.degreeInclusion U n).map e_n.hom ≫ eqToHom hW_eq) ≫ f =
    (SimplicialSpaceEtaleSite.degreeInclusion U n).map (sliceChartMorphism hUn Z_U f_c)
  rw [Category.assoc, show eqToHom hW_eq ≫ f = f_tot from rfl, ← hf_n]
  exact ((SimplicialSpaceEtaleSite.degreeInclusion U n).map_comp e_n.hom f_n).symm.trans
    (congrArg (SimplicialSpaceEtaleSite.degreeInclusion U n).map hcomp_n)

/-- At a point of the total small etale site over a geometric point `ξ` of `U_n`, the relative
differentials of `t : U ⟶ V` have a free stalk of rank `r` when `t_n` has an etale chart at `ξ` of
relative dimension `r`. -/
theorem stalk_sheafDifferentialPair_free_of_chart
    {U V : SemiSimplexCategoryᵒᵖ ⥤ AlgSpace.{u}} (t : U ⟶ V)
    (q : (SimplicialSpaceEtaleSite.topology U).Point) (n : SemiSimplexCategoryᵒᵖ)
    {K : Type u} [Field K] (ξ : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶ U.obj n)
    (hq : IsTotalSitePointOver q n ξ)
    (hlevel : ∀ X : SimplicialSpaceEtaleSite U, Nonempty (q.fiber.obj X) →
      X.obj.right.unop.len ≤ n.unop.len)
    (r : ℕ)
    (c : SpaceHomDimensionChart (t.app n) ξ r) :
    Nonempty ((Stacks.sheafModuleFiberOfCommRing q
        (SimplicialSpaceEtaleSite.structureSheaf U)).obj
          (sheafDifferentialPair (Ringed t).structureMap).1 ≅
      ModuleCat.of _ (ULift.{u + 1} (Fin r) →
        (q.presheafFiber (A := CommRingCat.{u + 1})).obj
          (SimplicialSpaceEtaleSite.structureSheaf U).obj)) := by
  let hUn := algebraicSpace_isDeligneMumford (U.obj n)
  let hVn := algebraicSpace_isDeligneMumford (V.obj n)
  let hS := schemeStack_isDeligneMumford c.source
  let hT := schemeStack_isDeligneMumford c.target
  let R_tot := SimplicialSpaceEtaleSite.structureSheaf U
  let M_tot := (sheafDifferentialPair (Ringed t).structureMap).1
  let Z_U : AlgebraicSpaceEtaleObject (ofAlgSpace (U.obj n)).toSchPseudofunctor :=
    ⟨AlgSpace.ofScheme.obj c.source, SpaceMap c.sourceMap, (isEtaleSpaceHom_iff _).1 c.source_etale⟩
  let Rc := inducedEtaleRingedToposMorphism (EtaleDiffLF.schemeStackHom c.chart) hT hS
  let M_c := (sheafDifferentialPair Rc.structureMap).1
  -- Step 1: Identify the chart restriction of `M_tot` with `M_c`.
  obtain ⟨e_deg⟩ := degreeRestriction_sheafDifferentialPair_iso t n
  obtain ⟨e_chart⟩ := chartSlice_sheafDifferentialPair_iso (t.app n) c.sourceMap c.targetMap
    c.source_etale c.target_etale c.chart c.comm
  let L := (normalChartSliceModules hUn Z_U).obj
    (((SimplicialSpaceEtaleSite.degreeModuleRestriction U n).obj M_tot).over Z_U)
  let e_comb : L ≅ M_c :=
    (normalChartSliceModules hUn Z_U).mapIso ((SheafOfModules.overFunctor _ Z_U).mapIso e_deg) ≪≫
      e_chart
  -- Step 2: Obtain a free rank-`r` basis of `M_c` over an affine open `V₀` around `c.lift`.
  have _ : SmoothOfRelativeDimension r c.chart := c.smooth
  let base : Spec (CommRingCat.of K) := IsLocalRing.closedPoint K
  obtain ⟨V₀, hVaff, hyV, σ, hσIso⟩ :=
    exists_affine_free_rank_etale_differentials c.chart r (c.lift base)
  let V_et : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor :=
    EtaleDiffLF.affineOpenEtaleObj hVaff
  -- Step 3: Lift `ξ` to `H.obj V_et` and get a fiber element `y₀ : q.fiber.obj (H.obj V_et)`.
  let H := sliceChartFunctor hUn Z_U ⋙ Over.forget Z_U ⋙
    SimplicialSpaceEtaleSite.degreeInclusion U n
  have hsubT : Subsingleton (Spec (CommRingCat.of K)) := by
    refine ⟨fun x y => PrimeSpectrum.ext ?_⟩
    have _ : (x : PrimeSpectrum K).asIdeal.IsPrime := x.isPrime
    have _ : (y : PrimeSpectrum K).asIdeal.IsPrime := y.isPrime
    exact (Ideal.eq_bot_of_prime (x : PrimeSpectrum K).asIdeal).trans
      (Ideal.eq_bot_of_prime (y : PrimeSpectrum K).asIdeal).symm
  have _ : IsOpenImmersion hVaff.fromSpec := hVaff.isOpenImmersion_fromSpec
  have hrange : Set.range c.lift ⊆ Set.range hVaff.fromSpec := by
    rintro _ ⟨y, rfl⟩
    rw [Subsingleton.elim y base, hVaff.range_fromSpec]
    exact hyV
  let liftV : Spec (CommRingCat.of K) ⟶ Spec Γ(c.source, V₀) :=
    IsOpenImmersion.lift hVaff.fromSpec c.lift hrange
  have hliftV : liftV ≫ hVaff.fromSpec = c.lift :=
    IsOpenImmersion.lift_fac hVaff.fromSpec c.lift hrange
  have hY₀_lift : (AlgSpace.ofScheme.map liftV : AlgSpace.ofScheme.obj (Spec (CommRingCat.of K)) ⟶
      (H.obj V_et).obj.left) ≫ (H.obj V_et).obj.hom = ξ := by
    have hY₀_hom : (H.obj V_et).obj.hom = AlgSpace.ofScheme.map hVaff.fromSpec ≫ c.sourceMap := by
      apply InducedCategory.hom_ext
      change homOfStrongTrans ((sliceChartObj Z_U V_et).v) = _
      have h1 : (sliceChartObj Z_U V_et).v =
          ofPresheafHom (yoneda.map hVaff.fromSpec ≫ c.sourceMap.hom) :=
        (ofPresheafHom_comp_algSpace (A := AlgSpace.ofScheme.obj (Spec Γ(c.source, V₀)))
          (B := AlgSpace.ofScheme.obj c.source) (C := U.obj n)
          (yoneda.map hVaff.fromSpec) c.sourceMap.hom).symm
      rw [h1]
      rfl
    rw [hY₀_hom]
    calc
      AlgSpace.ofScheme.map liftV ≫ (AlgSpace.ofScheme.map hVaff.fromSpec ≫ c.sourceMap)
          = (AlgSpace.ofScheme.map liftV ≫ AlgSpace.ofScheme.map hVaff.fromSpec) ≫ c.sourceMap :=
            (Category.assoc _ _ _).symm
      _ = AlgSpace.ofScheme.map (liftV ≫ hVaff.fromSpec) ≫ c.sourceMap := by
            rw [← Functor.map_comp]
      _ = ξ := by rw [hliftV, c.lift_comp]
  have hy₀_ne : Nonempty (q.fiber.obj (H.obj V_et)) := by
    have hne := hq.nonempty_fiber (H.obj V_et).obj.left (H.obj V_et).obj.hom (H.obj V_et).property
      (AlgSpace.ofScheme.map liftV) hY₀_lift
    have heq : (⟨{ left := (H.obj V_et).obj.left, right := n, hom := (H.obj V_et).obj.hom },
        (H.obj V_et).property⟩ : SimplicialSpaceEtaleSite U) = H.obj V_et := rfl
    exact heq ▸ hne
  obtain ⟨y₀⟩ := hy₀_ne
  -- Step 4: Transport the basis `σ` along `e_comb.inv` to `M_tot` on `H`.
  let R_S := structureSheafCommRing (schemeStack c.source).toSchPseudofunctor
  let ρ_app (W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor) :
      R_S.obj.obj (op W_c) ≅ R_tot.obj.obj (op (H.obj W_c)) :=
    ((sheafToPresheaf _ _).mapIso (normalChartSliceStructureIso hUn Z_U).symm).app (op W_c) ≪≫
      ((simplicialDegreeStructureSheafIso (X := U) n).app
        (op ((sliceChartFunctor hUn Z_U).obj W_c).left))
  have hL_eq : L =
      let _ : (SimplicialSpaceEtaleSite.degreeInclusion U n).IsContinuous
          (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          (SimplicialSpaceEtaleSite.topology U) :=
        ⟨fun H' => (isSheaf_iff_isSheaf_of_type _ _).1
          (SimplicialSpaceEtaleSite.degreeInclusion_isSheaf U n H')⟩
      let Sdeg := structureSheafCommRing (ofAlgSpace (U.obj n)).toSchPseudofunctor
      let Sp := ((SimplicialSpaceEtaleSite.degreeInclusion U n).sheafPushforwardContinuous
        CommRingCat.{u + 1} (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor)
        (SimplicialSpaceEtaleSite.topology U)).obj R_tot
      let φdeg : ringCatSheaf Sdeg ⟶
          ((SimplicialSpaceEtaleSite.degreeInclusion U n).sheafPushforwardContinuous
            RingCat.{u + 1} (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor)
            (SimplicialSpaceEtaleSite.topology U)).obj (ringCatSheaf R_tot) :=
        (sheafCompose (etaleTopology (ofAlgSpace (U.obj n)).toSchPseudofunctor)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
          (⟨(simplicialDegreeStructureSheafIso (X := U) n).hom⟩ : Sdeg ⟶ Sp)
      (normalChartSliceModules hUn Z_U).obj
        (((SheafOfModules.pushforward.{u + 1} φdeg).obj M_tot).over Z_U) := by
    dsimp only [L]
    rw [SimplicialSpaceEtaleSite.degreeModuleRestriction_eq U n]
  let eL_comb := eqToIso hL_eq.symm ≪≫ e_comb
  let b (W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor)
      (f_c : W_c ⟶ V_et) (j : ULift.{u + 1} (Fin r)) :
      M_tot.val.obj (op (H.obj W_c)) :=
    (eL_comb.inv.val.app (op W_c)).hom ((σ j).eval (op (Over.mk f_c)))
  have hb_nat : ∀ {W'_c W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor}
      (g_c : W'_c ⟶ W_c) (f_c : W_c ⟶ V_et) (j : ULift.{u + 1} (Fin r)),
      (M_tot.val.map (H.map g_c).op).hom (b W_c f_c j) = b W'_c (g_c ≫ f_c) j := by
    intro W'_c W_c g_c f_c j
    have hnat := PresheafOfModules.naturality_apply eL_comb.inv.val g_c.op
      ((σ j).eval (op (Over.mk f_c)))
    have hsec := PresheafOfModules.sections_property (σ j)
      (op (Over.homMk g_c (U := Over.mk (g_c ≫ f_c)) (V := Over.mk f_c) rfl))
    exact hnat.symm.trans (congrArg (eL_comb.inv.val.app (op W'_c)).hom hsec)
  have hb_bij : ∀ (W_c : AlgebraicSpaceEtaleObject (ofAlgSpace Z_U.V).toSchPseudofunctor)
      (f_c : W_c ⟶ V_et),
      Function.Bijective (Fintype.linearCombination
        (↥((ringCatSheaf R_tot).obj.obj (op (H.obj W_c)))) (b W_c f_c)) := by
    intro W_c f_c
    let R_Sc := ((ringCatSheaf R_S).over (EtaleDiffLF.affineOpenEtaleObj hVaff)).obj.obj
      (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff)))
    have hbij_c : Function.Bijective (Fintype.linearCombination (↥R_Sc)
        (fun k => (σ k).eval (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff))))) :=
      TauCeti.SheafOfModules.bijective_linearCombination_of_isIso
        (R := R_S.over (EtaleDiffLF.affineOpenEtaleObj hVaff)) (hs := hσIso) σ
        (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff)))
    have hbij_e : Function.Bijective (eL_comb.inv.val.app (op W_c)).hom := by
      refine Function.bijective_iff_has_inverse.mpr ⟨(eL_comb.hom.val.app (op W_c)).hom, ?_, ?_⟩
      · intro x
        exact congrArg (fun f => (f.val.app (op W_c)).hom x) eL_comb.inv_hom_id
      · intro x
        exact congrArg (fun f => (f.val.app (op W_c)).hom x) eL_comb.hom_inv_id
    let eR : ↥R_Sc ≃+* ↥((ringCatSheaf R_tot).obj.obj (op (H.obj W_c))) :=
      (ρ_app W_c).commRingCatIsoToRingEquiv
    have hcomp_bij : Function.Bijective
        (fun c : ULift.{u + 1} (Fin r) → ↥((ringCatSheaf R_tot).obj.obj (op (H.obj W_c))) =>
          (eL_comb.inv.val.app (op W_c)).hom
            (Fintype.linearCombination (↥R_Sc)
              (fun k => (σ k).eval (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff))))
              (fun k => eR.symm (c k)))) :=
      hbij_e.comp (hbij_c.comp (Equiv.arrowCongr (Equiv.refl _) eR.symm.toEquiv).bijective)
    have hfun_eq :
        (fun c : ULift.{u + 1} (Fin r) → ↥((ringCatSheaf R_tot).obj.obj (op (H.obj W_c))) =>
          (eL_comb.inv.val.app (op W_c)).hom
            (Fintype.linearCombination (↥R_Sc)
              (fun k => (σ k).eval (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff))))
              (fun k => eR.symm (c k)))) =
        Fintype.linearCombination
          (↥((ringCatSheaf R_tot).obj.obj (op (H.obj W_c)))) (b W_c f_c) := by
      funext c
      rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply]
      have hms : (eL_comb.inv.val.app (op W_c)).hom
          (∑ k : ULift.{u + 1} (Fin r),
            eR.symm (c k) • (σ k).eval
              (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff)))) =
          ∑ k : ULift.{u + 1} (Fin r),
            (eL_comb.inv.val.app (op W_c)).hom
              (eR.symm (c k) • (σ k).eval
                (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff)))) :=
        _root_.map_sum (eL_comb.inv.val.app (op W_c)).hom _ _
      refine hms.trans (Finset.sum_congr rfl fun k _ => ?_)
      have hsm : (eL_comb.inv.val.app (op W_c)).hom
          (eR.symm (c k) • (σ k).eval
            (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff)))) =
          eR (eR.symm (c k)) • b W_c f_c k :=
        (eL_comb.inv.val.app (op W_c)).hom.map_smul (eR.symm (c k))
          ((σ k).eval (op (Over.mk (f_c : W_c ⟶ EtaleDiffLF.affineOpenEtaleObj hVaff))))
      refine hsm.trans ?_
      rw [eR.apply_symm_apply]
    exact hfun_eq ▸ hcomp_bij
  -- Step 5: Apply the abstract stalk-freeness criterion.
  exact stalk_free_of_chart_basis R_tot q M_tot r H V_et y₀ b hb_nat hb_bij
    (fun A_c W w f => lift_total_hom_to_chart q n hlevel Z_U A_c W w f)

end HodgeAtoms.Stack
