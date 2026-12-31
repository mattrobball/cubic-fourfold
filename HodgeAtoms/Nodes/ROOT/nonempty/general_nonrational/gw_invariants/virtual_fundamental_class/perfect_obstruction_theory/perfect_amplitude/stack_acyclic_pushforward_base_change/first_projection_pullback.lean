module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.stack_acyclic_pushforward_base_change.scheme_case
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.finite_locally_free_has_finite_local_bases
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.modulePullbackPreservesFiniteLocalGenerators
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.nfold_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_naturality_hom_app
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.AlgebraicGeometry.Cohomology.Fiber.BaseChange
import HodgeAtoms.Nodes.«def».stack_layer.users.prestable_curves.space_representation_iso_over_base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.space_rep_bicategorical_equivalence_public.bicategoricalEquivalence.bicategoricalEquivalence_hom_app_obj
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open HodgeAtoms.SchemeEtaleZariski

namespace HodgeAtoms.Stack

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] CategoryTheory.uliftCategory
attribute [local irreducible] Sheaf.moduleDirectImage Sheaf.modulePullback

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

local notation "ℂₛ" => Spec (CommRingCat.of ℂ)
local notation "RingEt[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Oet[" X "]" => ringCatSheaf (RingEt[X])
set_option quotPrecheck false in
local notation "ModEt[" X "]" => SheafOfModules.{1} (Oet[X])
set_option quotPrecheck false in
local notation "DerEt[" X "]" => DerivedCategory.{1} (ModEt[X])
set_option quotPrecheck false in
local notation "single₀[" X "]" => DerivedCategory.singleFunctor (ModEt[X]) 0

/-- Transport of a naturality square along a bijection of index sets: if the square holds at
`inv x` for every `x`, it holds at every point `x₀ = inv (hom x₀)`, for any proofs of the object
equalities that occur in it. -/
theorem transported_square {C D : Type*} [Category C] [Category D] {Fw : C ⥤ D}
    {X Y X' Y' W : Type*} {a : X → C} {r : Y → C} {a' : X' → D} {r' : Y' → D}
    {mX : X → X'} {mY : Y → Y'} {N : ∀ x, a' (mX x) ⟶ Fw.obj (a x)}
    {N0 : ∀ y, r' (mY y) ⟶ Fw.obj (r y)} {inv : W → X} {hom : X → W} {pr : W → Y}
    (hinv : ∀ x, inv (hom x) = x) (hhom : ∀ x, hom (inv x) = x)
    (hf : ∀ x, a (inv x) = r (pr x))
    (hsq : ∀ x, ∃ (Z : D) (p : Z = r' (mY (pr x))) (q : Z = a' (mX (inv x))),
      eqToHom p ≫ N0 (pr x) = eqToHom q ≫ N (inv x) ≫ Fw.map (eqToHom (hf x)))
    (x₀ : X) {Z Z' : D} (p : Z = a' (mX x₀)) (q' : Z = Z') (q : Z' = r' (mY (pr (hom x₀))))
    (s : r (pr (hom x₀)) = a x₀) :
    eqToHom p ≫ N x₀ ≫ 𝟙 _ =
      eqToHom q' ≫ eqToHom q ≫ N0 (pr (hom x₀)) ≫ 𝟙 _ ≫ Fw.map (eqToHom s) := by
  subst q'
  simp only [Category.comp_id, Category.id_comp, eqToHom_refl]
  obtain ⟨x, rfl⟩ : ∃ x, inv x = x₀ := ⟨_, hinv x₀⟩
  have key : ∀ y (_ : y = x) (q : Z = r' (mY (pr y))) (s : r (pr y) = a (inv x)),
      eqToHom q ≫ N0 (pr y) ≫ Fw.map (eqToHom s) = eqToHom p ≫ N (inv x) := by
    intro y hy q s
    subst hy
    obtain ⟨Z', p', q', h⟩ := hsq y
    subst p'
    have h' : N0 (pr y) = eqToHom q' ≫ N (inv y) ≫ Fw.map (eqToHom (hf y)) := by
      simpa using h
    subst q
    rw [h']
    simp [eqToHom_map]
  exact (key _ (hhom x) q s).symm

/-- First projection compatibility for a pulled-back representation: the first
projection of the pulled-back representation, transported along the space
isomorphism, is the first projection of the original representation precomposed
with the pullback projection. -/
theorem firstProjection_pullback_iso {F G : SchPseudofunctor.{0}} (ν : F.StrongTrans G)
    {U V : Scheme.{0}} (p : (schemeStack U).toSchPseudofunctor.StrongTrans G)
    (R0 : SpaceRep ν p) (h : V ⟶ U) (Rc : SpaceRep ν ((HodgeAtoms.schemeStackMap h).vcomp p))
    (eRc : Rc.space ≅ pullback R0.toBase (yoneda.map h))
    (hfRc : ∀ (b : Scheme.{0}ᵒᵖ) (x : (pullback R0.toBase (yoneda.map h)).obj b),
      ((Rc.equiv b).obj (ULift.up (Discrete.mk (eRc.inv.app b x)))).fst =
        ((R0.equiv b).obj (ULift.up (Discrete.mk ((pullback.fst R0.toBase (yoneda.map h)).app b x)))).fst)
    (hnatRc : ∀ {b b' : Scheme.{0}ᵒᵖ} (w : b ⟶ b') (x : (pullback R0.toBase (yoneda.map h)).obj b),
      eqToHom (hfRc b' ((pullback R0.toBase (yoneda.map h)).map w x)) ≫
        eqToHom (congrArg (fun y => ((R0.equiv b').obj (ULift.up (Discrete.mk y))).fst)
          ((pullback.fst R0.toBase (yoneda.map h)).naturality_apply w x)) ≫
        ((R0.naturality w).hom.app (ULift.up (Discrete.mk ((pullback.fst R0.toBase (yoneda.map h)).app b x)))).fst =
      eqToHom (congrArg (fun y => ((Rc.equiv b').obj (ULift.up (Discrete.mk y))).fst) (eRc.inv.naturality_apply w x)) ≫
        ((Rc.naturality w).hom.app (ULift.up (Discrete.mk (eRc.inv.app b x)))).fst ≫
        (F.map w.toLoc).toFunctor.map (eqToHom (hfRc b x))) :
    Nonempty (ofPresheafHom eRc.hom ≫ ofPresheafHom (pullback.fst R0.toBase (yoneda.map h)) ≫
        R0.bicategoricalEquivalence.hom ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} ν p ≅
      Rc.bicategoricalEquivalence.hom ≫
        TauCeti.Stack.twoFiberProduct.fst.{1, 0} ν ((HodgeAtoms.schemeStackMap h).vcomp p)) := by
  classical
  have hinv : ∀ (b : Scheme.{0}ᵒᵖ) (x0 : Rc.space.obj b), eRc.inv.app b (eRc.hom.app b x0) = x0 := by
    intro b x0
    exact ConcreteCategory.congr_hom (NatTrans.congr_app eRc.hom_inv_id b) x0
  refine ⟨Pseudofunctor.StrongTrans.isoMk (fun b => ?_) (fun {a₀ b₀} f => ?_)⟩
  · obtain ⟨b⟩ := b
    refine Cat.Hom.isoMk (NatIso.ofComponents (fun x => eqToIso ?_) (fun {x y} k => ?_))
    · have h1 := hfRc b (eRc.hom.app b x.down.as)
      rw [hinv] at h1
      exact h1.symm
    · obtain rfl : x = y := ULift.ext (Discrete.ext (hom_eq _ k))
      have hk : k = 𝟙 _ := Discrete.hom_eq
      rw [hk]
      simp
  · obtain ⟨b⟩ := a₀
    obtain ⟨b'⟩ := b₀
    obtain ⟨w⟩ := f
    ext ⟨⟨x0⟩⟩
    have hw : (⟨w⟩ : LocallyDiscrete.mk b ⟶ LocallyDiscrete.mk b') = w.toLoc := rfl
    rw [hw]
    have hnatHom : ∀ {P Q : Scheme.{0}ᵒᵖ ⥤ Type} (φ : P ⟶ Q)
        (y : (Pseudofunctor.ofPresheaf.{1} P).obj ⟨b⟩),
        ((ofPresheafHom φ).naturality w.toLoc).hom.toNatTrans.app y =
          eqToHom (congrArg (fun t => (ULift.up (Discrete.mk t) : (Pseudofunctor.ofPresheaf.{1} Q).obj ⟨b'⟩)) (φ.naturality_apply w y.down.as)) :=
      fun φ y => rfl
    have hnatFst : ∀ (z : (TauCeti.Stack.twoFiberProduct ν ((HodgeAtoms.schemeStackMap h).vcomp p)).obj ⟨b⟩),
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} ν ((HodgeAtoms.schemeStackMap h).vcomp p)).naturality
          w.toLoc).hom.toNatTrans.app z = 𝟙 _ := fun z => rfl
    have hnatFst0 : ∀ (z : (TauCeti.Stack.twoFiberProduct ν p).obj ⟨b⟩),
        ((TauCeti.Stack.twoFiberProduct.fst.{1, 0} ν p).naturality
          w.toLoc).hom.toNatTrans.app z = 𝟙 _ := fun z => rfl
    simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
      Pseudofunctor.StrongTrans.comp_naturality_hom_app, Pseudofunctor.StrongTrans.whiskerLeft_as_app,
      Pseudofunctor.StrongTrans.whiskerRight_as_app,
      SpaceRep.bicategoricalEquivalence_hom_naturality_hom_app,
      eqToHom_map, Functor.map_comp, Category.assoc,
      Cat.Hom.isoMk_hom, CategoryTheory.NatIso.ofComponents_hom_app, eqToIso.hom,
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor, CategoricalPullback.π₁_map,
      hnatHom, hnatFst, hnatFst0]
    simp only [NatTrans.toCatHom₂]
    simp only [CategoryTheory.NatIso.ofComponents_hom_app, eqToIso.hom,
      TauCeti.Stack.twoFiberProduct.fst_app_toFunctor, CategoricalPullback.π₁_map,
      Category.comp_id, Category.id_comp]
    have hsq := fun (Z Z' : ↑(F.obj ⟨b'⟩)) p q' q s => transported_square (Z := Z) (Z' := Z')
      (Fw := (F.map w.toLoc).toFunctor)
      (a := fun y => ((Rc.equiv b).obj (ULift.up (Discrete.mk y))).fst)
      (r := fun y => ((R0.equiv b).obj (ULift.up (Discrete.mk y))).fst)
      (a' := fun y => ((Rc.equiv b').obj (ULift.up (Discrete.mk y))).fst)
      (r' := fun y => ((R0.equiv b').obj (ULift.up (Discrete.mk y))).fst)
      (mX := fun y => Rc.space.map w y) (mY := fun y => R0.space.map w y)
      (N := fun y => ((Rc.naturality w).hom.app (ULift.up (Discrete.mk y))).fst)
      (N0 := fun y => ((R0.naturality w).hom.app (ULift.up (Discrete.mk y))).fst)
      (inv := fun x => eRc.inv.app b x) (hom := fun x => eRc.hom.app b x)
      (pr := fun x => (pullback.fst R0.toBase (yoneda.map h)).app b x)
      (hinv b)
      (fun x => ConcreteCategory.congr_hom (NatTrans.congr_app eRc.inv_hom_id b) x)
      (fun x => hfRc b x)
      (fun x => ⟨_, _, _, (eqToHom_trans_assoc _ _ _).symm.trans
        ((hnatRc w x))⟩) x0 p q' q s
    exact hsq _ _ _ _ _ _

end HodgeAtoms.Stack
