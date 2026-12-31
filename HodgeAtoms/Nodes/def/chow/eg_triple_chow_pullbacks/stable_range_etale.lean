module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.representability_for_artin_clauses_transport
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_yoneda
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.two_fiber_over_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison_public.schemeStackCartesianComparison
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv_fields
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_atlas_reduced_dimension.etale_atlas_common_cover
import StacksFrontier.AlgebraicGeometry.Curves.FiniteEtaleCoverConstantField
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleLocalDimension
import StacksFrontier.Topology.Dimension.LocalKrullDim

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

section StableRangeEtale

/-- A morphism of scheme stacks `h_U ⟶ h_B` is determined on points by its value at `𝟙 U`:
it sends `g : W ⟶ U` to `g` followed by that value. -/
lemma schemeStackHom_pt_eq {U B : Scheme.{u}}
    (t : (schemeStack U).toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor)
    (W : Scheme.{u}) (g : W ⟶ U) :
    ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g⟩⟩).down.as =
      g ≫ ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).down.as := by
  have hnat := (Cat.Hom.toNatIso (t.naturality g.op.toLoc)).hom.app ⟨⟨𝟙 U⟩⟩
  have h1 := Discrete.eq_of_hom hnat
  change ((t.app ⟨op W⟩).toFunctor.obj ⟨⟨g ≫ 𝟙 U⟩⟩).down.as =
    g ≫ ((t.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩).down.as at h1
  simpa [Category.comp_id] using h1

/-- Two étale surjective atlases of the same stack have the same Krull dimension. -/
lemma etale_atlases_krullDim_eq {Z : StackInGroupoids.{u}}
    {U₁ U₂ : Scheme.{u}}
    (p₁ : StackInGroupoids.Hom (schemeStack U₁) Z)
    (p₂ : StackInGroupoids.Hom (schemeStack U₂) Z)
    (hp₁_et : IsRepresentableWith (HoldsViaSome @Etale) p₁)
    (hp₁_surj : IsRepresentableWith (HoldsViaSome @Surjective) p₁)
    (hp₂_et : IsRepresentableWith (HoldsViaSome @Etale) p₂)
    (hp₂_surj : IsRepresentableWith (HoldsViaSome @Surjective) p₂) :
    topologicalKrullDim U₁ = topologicalKrullDim U₂ := by
  obtain ⟨V, f₁, f₂, hf₁_et, hf₁_surj, hf₂_et, hf₂_surj⟩ :=
    etaleAtlas_common_cover p₁ p₂ hp₁_et hp₁_surj hp₂_et hp₂_surj
  have hEq : ∀ {A B : Scheme.{u}} (f : A ⟶ B) (_ : Etale f) (hs : Surjective f),
      topologicalKrullDim A = topologicalKrullDim B := by
    intro A B f _ hs
    apply le_antisymm
    · exact Stacks.AlgebraicGeometry.topologicalKrullDim_le_of_etale f
    · rw [Stacks.TopologicalSpace.topologicalKrullDim_eq_iSup_localKrullDim]
      refine iSup_le fun x => ?_
      obtain ⟨w, rfl⟩ := hs.surj x
      rw [← Stacks.TopologicalSpace.topologicalKrullDimAt_eq_localKrullDim,
        ← Stacks.AlgebraicGeometry.topologicalKrullDimAt_eq_of_etale f w]
      exact (iInf_le _ ⟨Set.univ, Set.mem_univ _, isOpen_univ⟩).trans
        (le_of_eq (Homeomorph.Set.univ _).isHomeomorph.topologicalKrullDim_eq)
  exact (hEq f₁ hf₁_et hf₁_surj).symm.trans (hEq f₂ hf₂_et hf₂_surj)

/-- Generic base change of a representable morphism: if `p : P₀ ⟶ Z` is representable with a
property, then so is the composite `Q ⟶ Q' ⟶ (p ≫ m) ×_D E ≃ Z ×_D E ×_Z P₀ ⟶ m ×_D E`, for
any equivalence `Q ≃ Q'` and fibrewise equivalence `Q' ⟶ (p ≫ m) ×_D E`. -/
private lemma egRep_baseChange {P₀ Z D E Q Q' : SchPseudofunctor.{u}}
    (hP₀ : IsGroupoidValued P₀) (p : P₀ ⟶ Z) (m : Z ⟶ D) (k : E ⟶ D)
    (hZE : IsGroupoidValued (TauCeti.Stack.twoFiberProduct.{u + 1, u} m k))
    (E₁ : Bicategory.Equivalence Q Q')
    (c : Q' ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} (p ≫ m) k)
    (hc : ∀ X, (c.app X).toFunctor.IsEquivalence) :
    ∃ q : Q ⟶ TauCeti.Stack.twoFiberProduct.{u + 1, u} m k,
      ∀ Pr : BaseHomProperty.{u}, IsRepresentableWith Pr p → IsRepresentableWith Pr q := by
  obtain ⟨G, hG, -⟩ := overEquiv_symm (twoFiber_paste_overEquiv p m k)
  let sw := TauCeti.Stack.twoFiberProduct.swap.{u + 1, u} p
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m k)
  let T := c ≫ G ≫ sw
  have hT : ∀ X, (T.app X).toFunctor.IsEquivalence := fun X => by
    have := hc X
    have := hG X
    have hGs : ((G ≫ sw).app X).toFunctor.IsEquivalence :=
      Functor.isEquivalence_trans (G.app X).toFunctor (sw.app X).toFunctor
    exact Functor.isEquivalence_trans (c.app X).toFunctor ((G ≫ sw).app X).toFunctor
  have := hT
  let ET := Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence T
  refine ⟨E₁.hom.vcomp (T.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m k) p)), fun Pr hp => ?_⟩
  have h1 := twoFiberProductFst_isRepresentableWith_gen
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} m k) p hZE hP₀ hp
  have h2 := IsRepresentableWith.comp_equivalence ET h1
  rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom] at h2
  exact IsRepresentableWith.comp_equivalence E₁ h2

/-- Pulling back an étale surjective atlas `p : schemeStack U ⟶ Z` along a scheme morphism
`g : W ⟶ B` over a morphism `m : Z ⟶ schemeStack B` gives an étale surjective atlas
`schemeStack (pullback f g) ⟶ twoFiberProduct m (schemeStackMap g)`. -/
lemma etale_surj_baseChange_scheme {Z : StackInGroupoids.{u}} {U B W : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (m : StackInGroupoids.Hom Z (schemeStack B))
    (f : U ⟶ B)
    (hf : ∀ (T : Scheme.{u}) (h : T ⟶ U),
      ((m.app ⟨op T⟩).toFunctor.obj ((p.app ⟨op T⟩).toFunctor.obj ⟨⟨h⟩⟩)).down.as = h ≫ f)
    (g : W ⟶ B) :
    ∃ q : StackInGroupoids.Hom (schemeStack (pullback f g : Scheme.{u}))
        (StackInGroupoids.twoFiberProduct m (schemeStackMap g)),
      IsRepresentableWith (HoldsViaSome @Etale) q ∧
      IsRepresentableWith (HoldsViaSome @Surjective) q := by
  let hmf : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U).toSchPseudofunctor) (G := (schemeStack B).toSchPseudofunctor))
      (p.vcomp m) (schemeStackMap f) :=
    strongTrans_iso_of_discrete (B := U) (P := (schemeStack U).toSchPseudofunctor)
      (Z := (schemeStack B).toSchPseudofunctor)
      (idB := ⟨⟨𝟙 U⟩⟩) (ptObj := fun _ a => a.down.as)
      (hmap := fun _ a => by
        cases a with | up a => cases a with | mk a =>
          change (⟨⟨a ≫ 𝟙 U⟩⟩ : ULift.{u + 1} (Discrete (_ ⟶ U))) = ⟨⟨a⟩⟩
          rw [Category.comp_id])
      (hcomp := fun _ _ => rfl)
      (heq := fun _ {a b} φ => by
        have h : a.down.as = b.down.as := Discrete.eq_of_hom (show a.down ⟶ b.down from φ)
        cases a with | up a => cases b with | up b => cases a; cases b; cases h; rfl)
      (hsub := fun _ _ _ => ⟨fun φ ψ => Discrete.hom_eq⟩)
      (p.vcomp m) (schemeStackMap f)
      (discreteCat_iso_of_eq (by
        change ((m.app ⟨op U⟩).toFunctor.obj ((p.app ⟨op U⟩).toFunctor.obj ⟨⟨𝟙 U⟩⟩)).down.as =
          𝟙 U ≫ f
        exact hf U (𝟙 U)))
  obtain ⟨e, -, -, -⟩ := schemeStackCartesianComparison f g (pullback.snd f g) (pullback.fst f g)
    (IsPullback.of_hasPullback f g)
  obtain ⟨F₁, hF₁, -, -⟩ := twoFiber_leftIso_overEquiv hmf.symm
    (schemeStackMap g)
  obtain ⟨q, hq⟩ := egRep_baseChange (schemeStack U).isGroupoid p m (schemeStackMap g)
    (StackInGroupoids.twoFiberProduct m (schemeStackMap g)).isGroupoid e F₁ hF₁
  exact ⟨q, hq _ hp_et, hq _ hp_surj⟩

/-- Pushing an étale surjective atlas forward along a fibrewise equivalence preserves étaleness
and surjectivity. -/
lemma etale_surj_comp_equiv {Z₁ Z₂ : StackInGroupoids.{u}} {U : Scheme.{u}}
    (p : StackInGroupoids.Hom (schemeStack U) Z₁)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p)
    (e : StackInGroupoids.Hom Z₁ Z₂) (he : e.IsFiberwiseEquiv) :
    IsRepresentableWith (HoldsViaSome @Etale) (p.vcomp e) ∧
      IsRepresentableWith (HoldsViaSome @Surjective) (p.vcomp e) := by
  have heInst : ∀ b : LocallyDiscrete Scheme.{u}ᵒᵖ, (e.app b).toFunctor.IsEquivalence :=
    fun ⟨⟨T⟩⟩ => (StackInGroupoids.Hom.isFiberwiseEquiv_iff e).mp he T
  let E := @Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence _ _ _ _ e heInst
  have h1 := (isRepresentableWith_vcomp_equivalence_hom_iff (HoldsViaSome @Etale) E p).mp hp_et
  have h2 := (representability_for_artin_clauses_transport E U p).2.2.mp hp_surj
  exact ⟨h1, h2⟩

end StableRangeEtale

end HodgeAtoms.Stack
