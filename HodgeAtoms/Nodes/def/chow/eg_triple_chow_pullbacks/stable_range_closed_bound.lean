module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_over
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_atlas_generic_point
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.chart_local_dvr.closed_chart_atlas

/-! # Dimension bound for the closed part of the bundle

If a stack `Y` over a field has an étale atlas `U_Y`, and a closed substack `Z_E` of some stack is
equivalent to `Y ×_{B} Z` for a scheme map `j : Z → B` of relative dimension at most `n`, then every
nonempty integral closed substack of `Z_E` has dimension at most `dim U_Y + n`, and `Z` is nonempty.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Dimension bound for integral closed substacks of a closed substack `Z_E` equivalent to the
base change `Y ×_B Z` of a scheme map `j : Z ⟶ B` of relative dimension at most `n`. -/
theorem eg_closedPart_dim_bound {K : Type u} [Field K]
    {Y V : StackOver (Spec (CommRingCat.of K))} {B_a : Over (Spec (CommRingCat.of K))}
    (ψ : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))))
    (U_Y : Scheme.{u}) (p_Y : StackInGroupoids.Hom (schemeStack U_Y) Y.X)
    (hp_et : IsRepresentableWith (HoldsViaSome @Etale) p_Y)
    (hp_surj : IsRepresentableWith (HoldsViaSome @Surjective) p_Y)
    (s_Y : U_Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType s_Y]
    {Z_ab : Scheme.{u}} (j : Z_ab ⟶ B_a.left) [LocallyOfFiniteType j] (n : ℕ)
    [RelativeDimensionLE n j]
    (Z_E : ClosedSubstack V.X)
    (e_closed : StackOver.Hom
      (StackOver.twoFibreProduct ψ
        (StackOver.Hom.mk' (schemeStackMap j) (fun T x => by
          change (pt (yoneda.obj Z_ab) x ≫ j) ≫ B_a.hom =
            pt (yoneda.obj Z_ab) x ≫ (j ≫ B_a.hom)
          rw [Category.assoc]) :
          StackOver.Hom
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map (j ≫ B_a.hom))))
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom)))))
      (Z_E.toStackOver V))
    (he_closed : e_closed.left.IsFiberwiseEquiv)
    (W' : IntegralSubstack.IntegralClosedSubstack (Z_E.toStackOver V))
    (hW' : W'.dimension ≠ ⊥) :
    Nonempty Z_ab ∧ W'.dimension ≤ topologicalKrullDim U_Y + ((n : ℕ∞) : WithBot ℕ∞) := by
  let f_Y : U_Y ⟶ B_a.left :=
    ((p_Y.vcomp ψ.left).app ⟨op U_Y⟩ |>.toFunctor.obj ⟨⟨𝟙 U_Y⟩⟩).down.as
  have hf_Y : ∀ (T : Scheme.{u}) (h : T ⟶ U_Y),
      ((ψ.left.app ⟨op T⟩).toFunctor.obj ((p_Y.app ⟨op T⟩).toFunctor.obj ⟨⟨h⟩⟩)).down.as =
        h ≫ f_Y := fun T h =>
    schemeStackHom_pt_eq (B := B_a.left) (p_Y.vcomp ψ.left) T h
  obtain ⟨q_Z, hqZ_et, hqZ_surj⟩ :=
    etale_surj_baseChange_scheme p_Y hp_et hp_surj ψ.left f_Y hf_Y j
  let U_Z : Scheme.{u} := pullback f_Y j
  let p_Z : StackInGroupoids.Hom (schemeStack U_Z) (Z_E.toStackOver V).X :=
    q_Z.vcomp e_closed.left
  obtain ⟨hpZ_et, hpZ_surj⟩ := etale_surj_comp_equiv q_Z hqZ_et hqZ_surj e_closed.left he_closed
  obtain ⟨B_Z, j_BZ, hBZ_cl, e_BZ, -, -⟩ :=
    IntegralSubstack.exists_closed_atlas_genericPoint (Z_E.toStackOver V) W' hW' U_Z p_Z
      hpZ_et hpZ_surj
  obtain ⟨p_BZ, hpBZ_et, hpBZ_surj⟩ :=
    IntegralSubstack.closed_chart_atlas (Z_E.toStackOver V) W'.W U_Z p_Z hpZ_et hpZ_surj B_Z e_BZ
  have hdim_eq : topologicalKrullDim B_Z = W'.dimension :=
    W'.dimension_eq_atlas B_Z p_BZ hpBZ_et hpBZ_surj
  have hBZ_le : topologicalKrullDim B_Z ≤ topologicalKrullDim U_Z :=
    hBZ_cl.isClosedEmbedding.isInducing.topologicalKrullDim_le
  have hZne : Nonempty Z_ab := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have : IsEmpty U_Z := ⟨fun w => IsEmpty.false (pullback.snd f_Y j w)⟩
    have : IsEmpty B_Z := ⟨fun w => IsEmpty.false (j_BZ w)⟩
    have hbot : topologicalKrullDim B_Z = ⊥ := by
      rw [topologicalKrullDim, Order.krullDim_eq_bot_iff]
      exact ⟨fun C => IsEmpty.false C.isIrreducible.nonempty.some⟩
    exact hW' (hdim_eq ▸ hbot)
  refine ⟨hZne, ?_⟩
  have : IsLocallyNoetherian U_Y := LocallyOfFiniteType.isLocallyNoetherian s_Y
  have : IsLocallyNoetherian U_Z :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f_Y j)
  have hUZ : topologicalKrullDim U_Z ≤ topologicalKrullDim U_Y + ((n : ℕ∞) : WithBot ℕ∞) :=
    topologicalKrullDim_le_add_of_relativeDimensionLE (pullback.fst f_Y j)
  rw [← hdim_eq]
  exact hBZ_le.trans hUZ

end HodgeAtoms.Stack
