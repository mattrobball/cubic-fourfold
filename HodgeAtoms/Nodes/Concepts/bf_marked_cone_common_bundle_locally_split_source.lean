module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Bicategory.LocallyDiscrete
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_relative_dimension
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.Concepts.relative_behrend_fantechi_cone_presentation_public.quotient_chart.etale_chart
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection_public.delta_flat
import HodgeAtoms.Nodes.change.localized_trivial_action_betti_pure_dim
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.chart_atlas_length_transport
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.pure_comp_of_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.point_zero_obstruction_and_cone.equivalence_representable
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import StacksFrontier.AlgebraicGeometry.Descent.SurjectiveEtaleDescent
import StacksFrontier.AlgebraicGeometry.Descent.EtaleLocal.Fiber
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

local instance bfSplitStrongTransCategory (X Y : SchPseudofunctor.{u}) :
    Category (Pseudofunctor.StrongTrans X Y) :=
  CategoryTheory.Pseudofunctor.StrongTrans.homCategory (B := LocallyDiscrete Scheme.{u}ᵒᵖ)
    (C := Cat.{u, u + 1}) (F := X) (G := Y)

/-- The projection `P ×_M T ⟶ N ×_M T` induced by a map `q : P ⟶ N`, built from the
right-map lift and two swaps. -/
noncomputable def twoFiberProductCompMap
    {P N M : StackInGroupoids.{u}} (f : StackInGroupoids.Hom N M)
    (q : StackInGroupoids.Hom P N) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor) :
    (TauCeti.Stack.twoFiberProduct.{u + 1, u} (q.vcomp f) t).StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t) :=
  (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (q.vcomp f) t).vcomp
    ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} t f
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t (q.vcomp f))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t (q.vcomp f) ≫ q)
        (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} t q
          (Iso.refl (q.vcomp f)))).vcomp
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} t f))

/-- The swap of a 2-fibre product is representable with every property holding for identities. -/
theorem isRepresentableWith_swap_twoFiberProduct
    {X Y Z : StackInGroupoids.{u}}
    (α : StackInGroupoids.Hom X Z) (β : StackInGroupoids.Hom Y Z)
    {P : MorphismProperty Scheme.{u}} (hP : ∀ T : Scheme.{u}, P (𝟙 T)) :
    IsRepresentableWith (HoldsViaSome P)
      (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β) := by
  exact isRepresentableWith_holdsViaSome_of_app_isEquivalence
    (fun S => (twoFibreProductStack α β).isGroupoid S)
    (fun S => (twoFibreProductStack β α).isGroupoid S)
    (TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} α β)
    (fun b => TauCeti.Stack.twoFiberProduct.isEquivalence_swap_app _ _ (LocallyDiscrete.mk b))
    P hP

/-- The fibre-product comparison map induced by `q` is representable and étale, and
surjective. -/
theorem twoFiberProductCompMap_isRepresentableWith
    {P N M : StackInGroupoids.{u}} {f : StackInGroupoids.Hom N M}
    {q : StackInGroupoids.Hom P N}
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor) :
    IsRepresentableWith (HoldsViaSome @Etale) (twoFiberProductCompMap f q t) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (twoFiberProductCompMap f q t) := by
  let κmap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} t f
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t (q.vcomp f))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t (q.vcomp f) ≫ q)
      (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} t q
        (Iso.refl (q.vcomp f)))
  have hκE : IsRepresentableWith (HoldsViaSome @Etale) κmap :=
    twoFiberProduct_rightMap_isRepresentableWith t (β' := q.vcomp f) (κ := q)
      (Iso.refl (q.vcomp f)) (schemeStack T).isGroupoid N.isGroupoid P.isGroupoid hqE
  have hκS : IsRepresentableWith (HoldsViaSome @Surjective) κmap :=
    twoFiberProduct_rightMap_isRepresentableWith t (β' := q.vcomp f) (κ := q)
      (Iso.refl (q.vcomp f)) (schemeStack T).isGroupoid N.isGroupoid P.isGroupoid hqS
  let s1 := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (q.vcomp f) t
  have hs1E : IsRepresentableWith (HoldsViaSome @Etale) s1 :=
    isRepresentableWith_swap_twoFiberProduct (q.vcomp f) t (fun _ => inferInstance)
  have hs1S : IsRepresentableWith (HoldsViaSome @Surjective) s1 :=
    isRepresentableWith_swap_twoFiberProduct (q.vcomp f) t (fun _ => inferInstance)
  let s2 := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} t f
  have hs2E : IsRepresentableWith (HoldsViaSome @Etale) s2 :=
    isRepresentableWith_swap_twoFiberProduct t f (fun _ => inferInstance)
  have hs2S : IsRepresentableWith (HoldsViaSome @Surjective) s2 :=
    isRepresentableWith_swap_twoFiberProduct t f (fun _ => inferInstance)
  constructor
  · exact compositionRepresentableEtale s1 (κmap.vcomp s2) hs1E
      (compositionRepresentableEtale κmap s2 hκE hs2E)
  · exact compositionRepresentableSurjective s1 (κmap.vcomp s2) hs1E hs1S
      (compositionRepresentableSurjective κmap s2 hκE hκS hs2S)

/-- The comparison map over the 2-fibre product commutes with the projection to the base scheme
up to a 2-isomorphism. -/
noncomputable def twoFiberProductCompMap_snd_iso
    {P N M : StackInGroupoids.{u}} (f : StackInGroupoids.Hom N M)
    (q : StackInGroupoids.Hom P N) {T : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor) :
    (twoFiberProductCompMap f q t).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ≅
      TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t := by
  let κmap := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} t f
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t (q.vcomp f))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t (q.vcomp f) ≫ q)
      (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} t q
        (Iso.refl (q.vcomp f)))
  let s1 := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} (q.vcomp f) t
  let s2 := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} t f
  dsimp only [twoFiberProductCompMap]
  exact (α_ s1 (κmap.vcomp s2) (TauCeti.Stack.twoFiberProduct.snd f t)) ≪≫
    Bicategory.whiskerLeftIso s1 (α_ κmap s2 (TauCeti.Stack.twoFiberProduct.snd f t)) ≪≫
    Bicategory.whiskerLeftIso s1 (Bicategory.whiskerLeftIso κmap
      (TauCeti.Stack.twoFiberProduct.swapCompSnd.{u + 1, u} t f)) ≪≫
    Bicategory.whiskerLeftIso s1
      (TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} t f
        (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} t (q.vcomp f))
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} t (q.vcomp f) ≫ q)
        (TauCeti.Stack.twoFiberProduct.mapRightSquareIso.{u + 1, u} t q
          (Iso.refl (q.vcomp f)))) ≪≫
    TauCeti.Stack.twoFiberProduct.swapCompFst.{u + 1, u} (q.vcomp f) t

set_option backward.isDefEq.respectTransparency.types false in
/-- Underlying scheme morphisms of the two composites agree: composing a map into
`P ×_M T` with the comparison map and the base projection is the same scheme map as
projecting directly. -/
theorem preimage_homOfStrongTrans_twoFiberProductCompMap
    {P N M : StackInGroupoids.{u}} (f : StackInGroupoids.Hom N M)
    (q : StackInGroupoids.Hom P N) {T A : Scheme.{u}}
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor)
    (a : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (q.vcomp f) t)) :
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
      ((a.vcomp (twoFiberProductCompMap f q t)).vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))) =
    yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
      (a.vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t))) := by
  let π' := twoFiberProductCompMap f q t
  have h_assoc : (a.vcomp π').vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) =
      a.vcomp (π'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) :=
    strongTrans_vcomp_assoc a π' (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)
  let e2 : a.vcomp (π'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)) ≅
      a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t) :=
    @CategoryTheory.Bicategory.whiskerLeftIso SchPseudofunctor.{u} _
      (schemeStack A).toSchPseudofunctor
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} (q.vcomp f) t)
      (schemeStack T).toSchPseudofunctor
      a
      (π'.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t)
      (twoFiberProductCompMap_snd_iso f q t)
  have hb_eq : (a.vcomp π').vcomp
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) ≅
      a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t) :=
    eqToIso h_assoc ≪≫ e2
  exact preimage_homOfStrongTrans_eq_of_iso hb_eq

/-- Flatness and pure relative dimension descend through a common surjective étale cover of two
atlases over the same target. -/
theorem flat_and_pure_of_common_cover
    {C U A T : Scheme.{u}} (φ : U ⟶ T) (τ : A ⟶ T)
    (c₁ : C ⟶ U) (c₂ : C ⟶ A)
    (hc1E : Etale c₁) (hc1S : Surjective c₁)
    (hc2E : Etale c₂) (hcEq : c₁ ≫ φ = c₂ ≫ τ) {d : ℕ}
    (hτflat : Flat τ) (hτpure : PureRelativeDimension d τ)
    (hτlft : LocallyOfFiniteType τ) :
    Flat φ ∧ PureRelativeDimension d φ := by
  haveI : Etale c₁ := hc1E
  haveI : Surjective c₁ := hc1S
  haveI : Etale c₂ := hc2E
  haveI : Flat τ := hτflat
  haveI : LocallyOfFiniteType τ := hτlft
  constructor
  · haveI : Flat c₂ := inferInstance
    haveI : Flat (c₁ ≫ φ) := by
      rw [hcEq]
      infer_instance
    exact Flat.of_comp_surjective c₁ φ
  · haveI : LocallyQuasiFinite c₂ := inferInstance
    haveI : PureRelativeDimension 0 c₂ := inferInstance
    have hc2τpure : PureRelativeDimension d (c₂ ≫ τ) := by
      have h := pureRelativeDimension_comp_of_flat c₂ τ 0 d
        (inferInstance : Flat c₂) (inferInstance : LocallyOfFiniteType c₂)
        hτlft (inferInstance : PureRelativeDimension 0 c₂) hτpure
      simpa using h
    have hφlft : LocallyOfFiniteType φ := by
      apply Stacks.AlgebraicGeometry.locallyOfFiniteType_of_comp_surjective_etale
        c₁ φ hc1S hc1E
      rw [hcEq]
      infer_instance
    haveI : LocallyOfFiniteType φ := hφlft
    have hcompPure : PureRelativeDimension d (c₁ ≫ φ) := by
      rw [hcEq]
      exact hc2τpure
    exact pureRelativeDimension_of_etale_surjective_comp c₁ φ hc1S hcompPure

/-- For a fixed base change to a scheme, flatness and pure relative dimension of the comparison
map `P ×_M T ⟶ N ×_M T` over the base scheme descend from the composite `P ⟶ M ⟶ T`. -/
theorem twoFiberProduct_atlas_flat_and_pure
    {P N M : StackInGroupoids.{u}} (f : StackInGroupoids.Hom N M)
    (q : StackInGroupoids.Hom P N)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    {d : ℕ}
    (hflat : IsFlatMorphismDMStacks (q.vcomp f))
    (hpure : IsPureRelativeDimensionDMStacks (q.vcomp f) d)
    (hlft : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor)
        (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (q.vcomp f) t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      LocallyOfFiniteType
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t)))))
    (T : Scheme.{u})
    (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor) :
    (∃ (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
        IsRepresentableWith (HoldsViaSome @Etale) p ∧
          IsRepresentableWith (HoldsViaSome @Surjective) p) ∧
      (∀ (U : Scheme.{u})
          (p : (schemeStack U).toSchPseudofunctor.StrongTrans
            (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
          IsRepresentableWith (HoldsViaSome @Etale) p →
          IsRepresentableWith (HoldsViaSome @Surjective) p →
          Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
            (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) ∧
          PureRelativeDimension d
            (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
              (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))))) := by
  classical
  obtain ⟨A, a, haE, haS⟩ := (hpure T t).1
  obtain ⟨hπE, hπS⟩ :=
    twoFiberProductCompMap_isRepresentableWith (f := f) (q := q) hqE hqS t
  let b := a.vcomp (twoFiberProductCompMap f q t)
  have hbE : IsRepresentableWith (HoldsViaSome @Etale) b :=
    compositionRepresentableEtale a (twoFiberProductCompMap f q t) haE hπE
  have hbS : IsRepresentableWith (HoldsViaSome @Surjective) b :=
    compositionRepresentableSurjective a (twoFiberProductCompMap f q t) haE haS hπS
  let σ : A ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
    (a.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t)))
  let τ : A ⟶ T := yoneda.preimage (homOfStrongTrans (X := yoneda.obj A) (Y := yoneda.obj T)
    (b.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))
  have hτσ : τ = σ :=
    preimage_homOfStrongTrans_twoFiberProductCompMap f q t a
  have hσflat : Flat σ := hflat T t A a haE haS
  have hσpure : PureRelativeDimension d σ := (hpure T t).2 A a haE haS
  have hσlft : LocallyOfFiniteType σ := hlft T t A a haE haS
  have hτflat : Flat τ := by
    rw [hτσ]
    exact hσflat
  have hτpure : PureRelativeDimension d τ := by
    rw [hτσ]
    exact hσpure
  have hτlft : LocallyOfFiniteType τ := by
    rw [hτσ]
    exact hσlft
  refine ⟨⟨A, b, hbE, hbS⟩, ?_⟩
  intro U p hpE hpS
  obtain ⟨C, c₁, c₂, hc1E, hc1S, hc2E, _hc2S, hcEq⟩ :=
    delta_flat_common_cover_over_base
      (T := T) (G := twoFibreProductStack f t)
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t) p b hpE hpS hbE hbS
  exact flat_and_pure_of_common_cover
    (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
      (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))))
    τ c₁ c₂ hc1E hc1S hc2E hcEq hτflat hτpure hτlft

/-- Flatness and pure relative dimension of a map `f` descend from those of `q ≫ f` when
`q` is representable, étale and surjective. The pure relative dimension part also assumes that
the composite is locally of finite type on every atlas. -/
theorem isFlat_and_pure_of_representable_etale_surjective_comp
    {P N M : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom N M) (q : StackInGroupoids.Hom P N)
    (hqE : IsRepresentableWith (HoldsViaSome @Etale) q)
    (hqS : IsRepresentableWith (HoldsViaSome @Surjective) q)
    {d : ℕ}
    (hflat : IsFlatMorphismDMStacks (q.vcomp f))
    (hpure : IsPureRelativeDimensionDMStacks (q.vcomp f) d)
    (hlft : ∀ (T : Scheme.{u})
        (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor)
        (U : Scheme.{u})
        (p : (schemeStack U).toSchPseudofunctor.StrongTrans
          (TauCeti.Stack.twoFiberProduct.{u + 1, u} (q.vcomp f) t)),
      IsRepresentableWith (HoldsViaSome @Etale) p →
      IsRepresentableWith (HoldsViaSome @Surjective) p →
      LocallyOfFiniteType
        (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
          (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} (q.vcomp f) t))))) :
    IsFlatMorphismDMStacks f ∧ IsPureRelativeDimensionDMStacks f d := by
  classical
  have hstep : ∀ (T : Scheme.{u})
      (t : (schemeStack T).toSchPseudofunctor.StrongTrans M.toSchPseudofunctor),
      (∃ (U : Scheme.{u})
          (p : (schemeStack U).toSchPseudofunctor.StrongTrans
            (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
          IsRepresentableWith (HoldsViaSome @Etale) p ∧
            IsRepresentableWith (HoldsViaSome @Surjective) p) ∧
        (∀ (U : Scheme.{u})
            (p : (schemeStack U).toSchPseudofunctor.StrongTrans
              (TauCeti.Stack.twoFiberProduct.{u + 1, u} f t)),
            IsRepresentableWith (HoldsViaSome @Etale) p →
            IsRepresentableWith (HoldsViaSome @Surjective) p →
            Flat (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
              (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t)))) ∧
            PureRelativeDimension d
              (yoneda.preimage (homOfStrongTrans (X := yoneda.obj U) (Y := yoneda.obj T)
                (p.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} f t))))) := fun T t =>
    twoFiberProduct_atlas_flat_and_pure (d := d) f q hqE hqS hflat hpure hlft T t
  refine ⟨?_, ?_⟩
  · intro T t U p hpE hpS
    exact ((hstep T t).2 U p hpE hpS).1
  · intro T t
    exact ⟨(hstep T t).1, fun U p hpE hpS => ((hstep T t).2 U p hpE hpS).2⟩

end HodgeAtoms.Stack
