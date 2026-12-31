module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_equivariant_chow_group_public.mixed
public import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.bundle_open_complement_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.dimension_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.geometric_point
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_triv_iso
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_etale
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_closed_bound
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_common_atlas
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.stable_range_mixed_atlas
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.stackActionMixedQuotientToBase.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_map.api
import TauCeti.AlgebraicGeometry.Morphisms.RelativeDimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits MonoidalCategory CartesianMonoidalCategory
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Main stable-range vanishing theorem for `eg_triple_chow_pullbacks`:
in the stable range `d - v < b.codim`, the closed substack `Z_E ⊂ V_E` over `Y = a.common c q`
has no integral closed substacks of dimension `k + b.pair.dimension` (where
`k = v + a.pair.dimension - t + c.pair.dimension`) when `0 ≤ k + b.pair.dimension`. -/
theorem eg_zero_cycles_in_complement
    {K : Type u} [Field K] (t : ℕ)
    (X : FppfSliceStack (Spec (CommRingCat.of K)))
    (A : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X.val)
    (hX : IsSeparatedDMFiniteType (StackOver.ofSlice X.val X.property.1 X.property.2))
    (v : ℤ)
    (h : EdidinGrahamChowComparisons
      (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A) v
      (sSup {m : ℤ | ∃ x : GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X,
        HasDimensionAt (StackOver.ofSlice X.val X.property.1 X.property.2) x m}))
    (hXne : Nonempty (GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X))
    (a b c : EdidinGrahamStablePair (K := K) t v
      (sSup {m : ℤ | ∃ x : GeometricPoint (StackOver.ofSlice X.val X.property.1 X.property.2).X,
        HasDimensionAt (StackOver.ofSlice X.val X.property.1 X.property.2) x m}))
    (M_Y : StackFiniteLocallyFreeModule (a.common c
      (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection
      (a.common c (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).X
      (h.comparisonDM a c).1 b.pair.dimension M_Y)
    (Z_E : ClosedSubstack bundle.total)
    (E_ab Ω_ab Z_ab : Scheme.{u})
    (π_Eab : E_ab ⟶ a.pair.quotient.left)
    (ι_Ω : Ω_ab ⟶ E_ab) [IsOpenImmersion ι_Ω]
    (ι_Z : Z_ab ⟶ E_ab) [AlgebraicGeometry.IsClosedImmersion ι_Z]
    (hπ_Eab_lft : LocallyOfFiniteType π_Eab)
    (hZ_range : Set.range ι_Z = (Set.range ι_Ω)ᶜ)
    (e_closed : StackOver.Hom
      (StackOver.twoFibreProduct
        (Over.homMk ((a.commonFst c (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).left ≫
          (StackOver.twoFibreProductSnd (stackActionQuotientForget
            (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A) a.classifying).left)
          (by
            rw [Category.assoc, Over.w (StackOver.twoFibreProductSnd _ _)]
            exact Over.w (a.commonFst c _)))
        (StackOver.Hom.mk' (schemeStackMap (ι_Z ≫ π_Eab)) (fun T x => by
          change (pt (yoneda.obj Z_ab) x ≫ (ι_Z ≫ π_Eab)) ≫ a.pair.quotient.hom =
            pt (yoneda.obj Z_ab) x ≫ ((ι_Z ≫ π_Eab) ≫ a.pair.quotient.hom)
          rw [Category.assoc]) :
          StackOver.Hom
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map ((ι_Z ≫ π_Eab) ≫ a.pair.quotient.hom))))
            (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom)))))
      (Z_E.toStackOver ⟨bundle.total, bundle.proj.vcomp
        (a.common c (stackActionQuotientForget (TauCeti.SplitTorus.groupScheme K (ULift (Fin t))) X A)).toBase⟩))
    (he_closed : e_closed.left.IsFiberwiseEquiv)
    (X_Vb X_Ub : FppfSliceStack (Spec (CommRingCat.of K)))
    (A_Vb : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Vb.val)
    (A_Ub : CoherentGroupPresheafAction
      (yonedaGrp.obj (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))) X_Ub.val)
    (hAVb : A_Vb.action =
      (@schemeActionPoints (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
          Spec (CommRingCat.of K)))
        b.pair.action ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (hAUb : letI := b.pair.action
      A_Ub.action =
      (@schemeActionPoints (Spec (CommRingCat.of K))
        (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        b.pair.openTorsor.E b.pair.openTorsor.act ⋙ discreteCat.{u, u + 1}).toPseudofunctor')
    (t_V0 : StackInGroupoids.Hom (schemeStack E_ab)
      (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X)
    (t_U0 : StackInGroupoids.Hom (schemeStack Ω_ab)
      (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Ub A_Ub a.pair.quotient a.pair.torsorObject).X)
    (ht_V0 : t_V0.IsFiberwiseEquiv)
    (ht_U0 : t_U0.IsFiberwiseEquiv)
    (ht_U0_j0 : letI := b.pair.action
      Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack Ω_ab).toSchPseudofunctor)
        (G := (stackActionMixedQuotient (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
          X_Vb A_Vb a.pair.quotient a.pair.torsorObject).X.toSchPseudofunctor))
      (t_U0.vcomp (stackActionMixedQuotientMap (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Ub A_Ub a.pair.quotient a.pair.torsorObject X_Vb A_Vb
        (eqToHom hAUb ≫
          @schemeActionMapStrongTrans (Spec (CommRingCat.of K))
            (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
            b.pair.openTorsor.E
            (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
              Spec (CommRingCat.of K)))
            b.pair.openTorsor.act b.pair.action
            b.pair.openTorsor.eps b.pair.openTorsor.isEquivariant ≫
          eqToHom hAVb.symm)).left)
      ((schemeStackMap ι_Ω).vcomp t_V0)))
    (ht_V0_Ba : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack E_ab).toSchPseudofunctor)
        (G := (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map a.pair.quotient.hom))).X.toSchPseudofunctor))
      (t_V0.vcomp (stackActionMixedQuotientToBase (TauCeti.SplitTorus.groupScheme K (ULift (Fin t)))
        X_Vb A_Vb a.pair.quotient a.pair.torsorObject).left)
      (schemeStackMap π_Eab))) :
    let S := Spec (CommRingCat.of K)
    let Tgrp := TauCeti.SplitTorus.groupScheme K (ULift (Fin t))
    let q := stackActionQuotientForget Tgrp X A
    let Y := a.common c q
    let V_E : StackOver S := ⟨bundle.total, bundle.proj.vcomp Y.toBase⟩
    let k : ℤ := v + a.pair.dimension - t + c.pair.dimension
    ∀ W' : IntegralSubstack.IntegralClosedSubstack (Z_E.toStackOver V_E),
      W'.dimension = WithBot.some (Int.toNat (k + (b.pair.dimension : ℤ)) : ℕ∞) →
        ¬ 0 ≤ k + (b.pair.dimension : ℤ) := by
  intro S Tgrp q Y V_E k W' hW' hk
  let X₀ := StackOver.ofSlice X.val X.property.1 X.property.2
  let d : ℤ := sSup {m : ℤ | ∃ x : GeometricPoint X₀.X, HasDimensionAt X₀ x m}
  have hk_eq : k = v + (a.pair.dimension : ℤ) - (t : ℤ) + (c.pair.dimension : ℤ) := rfl
  let _ : ModObj (Grp.X Tgrp) (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K))) := b.pair.action
  let _ : ModObj (Grp.X Tgrp) b.pair.openTorsor.E := b.pair.openTorsor.act
  let _ : IsModHom (Grp.X Tgrp) b.pair.openTorsor.eps := b.pair.openTorsor.isEquivariant
  have hW'_ne : W'.dimension ≠ ⊥ := by rw [hW']; exact WithBot.coe_ne_bot
  have hW'_eq : W'.dimension =
      ((Int.toNat (k + (b.pair.dimension : ℤ)) : ℕ∞) : WithBot ℕ∞) := hW'
  -- Étale atlas of the mixed space of `a` with `dim U' + t ≤ d.toNat + a.pair.dimension`.
  obtain ⟨hd0, U', p', hp'_et, hp'_surj, hdim_U'⟩ :=
    eg_mixed_atlas_dim_bound t X A hX hXne a (h.mixedDM a).1
  -- Étale atlas of the common space `Y = a.common c q` over `U'`.
  obtain ⟨U_Y, p_Y, s_Y, hpY_et, hpY_surj, hsY_lft, hdim_UY⟩ :=
    eg_common_atlas_dim_bound h a c U' p' hp'_et hp'_surj
  have : LocallyOfFiniteType s_Y := hsY_lft
  -- Trivialize `E_ab ×_{B_a} U_a ≅ V_b × U_a` over `U_a`, matching open parts.
  obtain ⟨e, he_snd, he_open⟩ := eg_open_pair_trivialization t v d a b E_ab Ω_ab π_Eab ι_Ω
    X_Vb X_Ub A_Vb A_Ub hAVb hAUb t_V0 t_U0 ht_V0 ht_U0 ht_U0_j0 ht_V0_Ba
  have : IsOpenImmersion b.pair.openTorsor.eps.left := b.pair.isOpen
  have : Surjective a.pair.torsorObject.π.left := a.pair.torsorObject.isTorsor.isSurjective
  have : LocallyOfFiniteType π_Eab := hπ_Eab_lft
  have : LocallyOfFiniteType (ι_Z ≫ π_Eab) := inferInstance
  have : LocallyOfFiniteType ((AffineSpace (ULift.{u} (Fin b.pair.dimension))
      (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K)) := inferInstance
  have : LocallyOfFiniteType (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension))
      (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K))).hom :=
    inferInstanceAs (LocallyOfFiniteType ((AffineSpace (ULift.{u} (Fin b.pair.dimension))
      (Spec (CommRingCat.of K))) ↘ Spec (CommRingCat.of K)))
  -- Hence `Z_ab ⟶ B_a` has relative dimension at most `b.pair.dimension - b.codim`.
  obtain ⟨hZ_empty, hZ_reldim⟩ := eg_closed_complement_relDim
    (Over.mk ((AffineSpace (ULift.{u} (Fin b.pair.dimension)) (Spec (CommRingCat.of K))) ↘
      Spec (CommRingCat.of K))) b.pair.openTorsor.eps.left b.pair.codimension
    a.pair.torsorObject.π.left a.pair.torsorObject.E.hom π_Eab ι_Ω ι_Z hZ_range e he_snd he_open
  have : TauCeti.AlgebraicGeometry.RelativeDimensionLE (b.pair.dimension - b.codim)
      (ι_Z ≫ π_Eab) := hZ_reldim
  -- Bound `W'.dimension` by `dim U_Y + (b.pair.dimension - b.codim)`.
  let B_a := a.pair.quotient
  let ψ_Ba : StackOver.Hom Y (StackOver.ofAlgSpace (Over.mk (AlgSpace.ofScheme.map B_a.hom))) :=
    Over.homMk ((a.commonFst c q).left ≫ (StackOver.twoFibreProductSnd q a.classifying).left)
      (by
        rw [Category.assoc, Over.w (StackOver.twoFibreProductSnd q a.classifying)]
        exact Over.w (a.commonFst c q))
  obtain ⟨hZne, hW'_le⟩ := eg_closedPart_dim_bound (Y := Y) (V := V_E) (B_a := a.pair.quotient) ψ_Ba U_Y p_Y hpY_et hpY_surj s_Y
    (ι_Z ≫ π_Eab) (b.pair.dimension - b.codim) Z_E e_closed he_closed W' hW'_ne
  -- Final arithmetic contradiction in the stable range `d - v < b.codim`.
  have htotal :
      ((Int.toNat (k + (b.pair.dimension : ℤ)) : ℕ∞) : WithBot ℕ∞) + ((t : ℕ∞) : WithBot ℕ∞) ≤
      ((d.toNat : ℕ∞) : WithBot ℕ∞) + ((a.pair.dimension : ℕ∞) : WithBot ℕ∞) +
        ((c.pair.dimension : ℕ∞) : WithBot ℕ∞) +
        (((b.pair.dimension - b.codim : ℕ) : ℕ∞) : WithBot ℕ∞) := by
    calc ((Int.toNat (k + (b.pair.dimension : ℤ)) : ℕ∞) : WithBot ℕ∞) + ((t : ℕ∞) : WithBot ℕ∞)
        = W'.dimension + ((t : ℕ∞) : WithBot ℕ∞) := by rw [← hW'_eq]
      _ ≤ (topologicalKrullDim U_Y +
          (((b.pair.dimension - b.codim : ℕ) : ℕ∞) : WithBot ℕ∞)) +
          ((t : ℕ∞) : WithBot ℕ∞) := add_le_add hW'_le le_rfl
      _ ≤ ((topologicalKrullDim U' + ((c.pair.dimension : ℕ∞) : WithBot ℕ∞)) +
          (((b.pair.dimension - b.codim : ℕ) : ℕ∞) : WithBot ℕ∞)) +
          ((t : ℕ∞) : WithBot ℕ∞) := add_le_add (add_le_add hdim_UY le_rfl) le_rfl
      _ = (topologicalKrullDim U' + ((t : ℕ∞) : WithBot ℕ∞)) +
          ((c.pair.dimension : ℕ∞) : WithBot ℕ∞) +
          (((b.pair.dimension - b.codim : ℕ) : ℕ∞) : WithBot ℕ∞) := by ac_rfl
      _ ≤ (((d.toNat : ℕ∞) : WithBot ℕ∞) + ((a.pair.dimension : ℕ∞) : WithBot ℕ∞)) +
          ((c.pair.dimension : ℕ∞) : WithBot ℕ∞) +
          (((b.pair.dimension - b.codim : ℕ) : ℕ∞) : WithBot ℕ∞) :=
          add_le_add (add_le_add hdim_U' le_rfl) le_rfl
  have htotal_nat :
      Int.toNat (k + (b.pair.dimension : ℤ)) + t ≤
      d.toNat + a.pair.dimension + c.pair.dimension + (b.pair.dimension - b.codim) := by
    exact_mod_cast htotal
  have hsr : d - v < (b.codim : ℤ) := b.stableRange
  have hd0' : 0 ≤ d := hd0
  by_cases hle : b.codim ≤ b.pair.dimension
  · have hsub : ((b.pair.dimension - b.codim : ℕ) : ℤ) =
        (b.pair.dimension : ℤ) - (b.codim : ℤ) := by omega
    omega
  · have hlt : b.pair.dimension < b.codim := by omega
    exact (hZ_empty hlt).false hZne.some

end HodgeAtoms.Stack
