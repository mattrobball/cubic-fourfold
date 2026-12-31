module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».affine_good_quotient_gm.gluing.separated
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.birational_cobordism.action_on_closed_points
import TauCeti.AlgebraicGeometry.GroupScheme.Diagonalizable.MultiplicativeType
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced

/-!
# Invariant functions for torus actions

A function on a reduced scheme with an action of the rank-one torus over an algebraically closed
field is invariant if it is fixed by all translations.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace HodgeAtoms

open ClosedPointAction

variable {K : Type} [Field K] [IsAlgClosed K]

local notation "𝐆" => Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))

private theorem app_appLE_eq {Z P V : Scheme} (q : Z ⟶ P) (b : P ⟶ V) (y : Z ⟶ V)
    (h : q ≫ b = y) {O : V.Opens} {W : P.Opens} (hb : W ≤ b ⁻¹ᵁ O) (hT : q ⁻¹ᵁ W ≤ y ⁻¹ᵁ O)
    (s : Γ(V, O)) : q.app W (b.appLE O W hb s) = y.appLE O (q ⁻¹ᵁ W) hT s := by
  subst h
  rw [Scheme.Hom.app_eq_appLE, ← ConcreteCategory.comp_apply, Scheme.Hom.appLE_comp_appLE]

private theorem app_appLE_eq_of_fixed {Z P V : Scheme} (q : Z ⟶ P) (a : P ⟶ V) (y : Z ⟶ V)
    (e : V ⟶ V) (h : q ≫ a = y ≫ e) {O : V.Opens} {W : P.Opens} (ha : W ≤ a ⁻¹ᵁ O)
    (hO : O ≤ e ⁻¹ᵁ O) (hT : q ⁻¹ᵁ W ≤ y ⁻¹ᵁ O) (s : Γ(V, O)) (hs : e.appLE O O hO s = s) :
    q.app W (a.appLE O W ha s) = y.appLE O (q ⁻¹ᵁ W) hT s := by
  rw [app_appLE_eq q a (y ≫ e) h ha (hT.trans (y.preimage_mono hO)),
    ← Scheme.Hom.appLE_comp_appLE y e O O _ hO hT, ConcreteCategory.comp_apply, hs]

private theorem notMem_basicOpen_of_app_eq_zero {Z P : Scheme} (q : Z ⟶ P) {W : P.Opens}
    (s : Γ(P, W)) (h : q.app W s = 0) (z : Z) : q z ∉ P.basicOpen s := by
  intro hz
  have h1 : z ∈ q ⁻¹ᵁ P.basicOpen s := hz
  rw [Scheme.preimage_basicOpen, h, Scheme.basicOpen_zero] at h1
  exact h1

/-- Two sections of a reduced scheme over an open are equal if their pullbacks along all points
with values in the base field agree. -/
theorem eq_of_forall_point {P : Scheme} (p : P ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType p] [IsReduced P] {W : P.Opens} (s t : Γ(P, W))
    (h : ∀ q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk p,
      q.left.app W s = q.left.app W t) : s = t := by
  have : JacobsonSpace P := LocallyOfFiniteType.jacobsonSpace p
  rw [← sub_eq_zero, ← basicOpen_eq_bot_iff]
  by_contra hne
  have hn : ((P.basicOpen (s - t) : P.Opens) : Set P).Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    exact fun h0 => hne (TopologicalSpace.Opens.ext h0)
  obtain ⟨w, hw, hwc⟩ := nonempty_inter_closedPoints hn (P.basicOpen (s - t)).2.isLocallyClosed
  let q : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk p := (closedPointEquiv p).symm ⟨w, hwc⟩
  have hq : q.left (IsLocalRing.closedPoint K) = w := by
    rw [← closedPointEquiv_val, Equiv.apply_symm_apply]
  refine notMem_basicOpen_of_app_eq_zero q.left (s - t) ?_ (IsLocalRing.closedPoint K) ?_
  · rw [map_sub]
    exact sub_eq_zero.mpr (h q)
  · rw [hq]
    exact hw

/-- A function on an open of a reduced scheme with a torus action over an algebraically closed
field is invariant if it is fixed by all translations. -/
theorem sectionsAgree_of_translation {V : Scheme} (v : V ⟶ Spec (CommRingCat.of K))
    [LocallyOfFiniteType v] [IsReduced V]
    [ModObj (Grp.X (TauCeti.SplitTorus.groupScheme K (Fin 1))) (Over.mk v)] {O : V.Opens}
    (s : Γ(V, O)) (hO : ∀ u : Kˣ, O ≤ (translation v u).hom.left ⁻¹ᵁ O)
    (hs : ∀ u : Kˣ, (translation v u).hom.left.appLE O O (hO u) s = s) :
    SectionsAgree (γ[𝐆, Over.mk v]).left (snd 𝐆 (Over.mk v)).left s := by
  rw [sectionsAgree_iff]
  intro W ha hb
  have hG : LocallyOfFiniteType (𝐆).hom :=
    TauCeti.DiagonalizableGroup.locallyOfFiniteType_groupScheme K _
  have hfg : AddGroup.FG (Fin 1 →₀ ℤ) := Module.Finite.iff_addGroup_fg.mp inferInstance
  have hsm : Smooth (𝐆).hom := TauCeti.GroupScheme.IsSplitTorus.smooth
    (TauCeti.GroupScheme.IsSplitTorus.of_iso
      (TauCeti.GroupScheme.isSplitTorus_diagonalizable (Fin 1 →₀ ℤ))
      (TauCeti.GroupScheme.diagonalizableSpecIso (Fin 1 →₀ ℤ) K))
  have hlft : LocallyOfFiniteType (𝐆 ⊗ Over.mk v).hom := by
    change LocallyOfFiniteType (Limits.pullback.fst (𝐆).hom v ≫ (𝐆).hom)
    infer_instance
  have hred : IsReduced (𝐆 ⊗ Over.mk v).left :=
    (Limits.pullback.snd (𝐆).hom v).isReduced_of_smooth
  refine eq_of_forall_point (𝐆 ⊗ Over.mk v).hom _ _ fun q => ?_
  let g : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ 𝐆 := q ≫ fst 𝐆 (Over.mk v)
  let y : 𝟙_ (Over (Spec (CommRingCat.of K))) ⟶ Over.mk v := q ≫ snd 𝐆 (Over.mk v)
  have hact : q ≫ γ[𝐆, Over.mk v] = y ≫ (translation v (pointsEquiv g)).hom := by
    rw [translation, TauCeti.comp_translation_hom, toUnit_unit, Category.id_comp,
      MulEquiv.symm_apply_apply, Hom.smul_def]
    congr 1
    exact (lift_comp_fst_snd q).symm
  have hactl : q.left ≫ (γ[𝐆, Over.mk v]).left =
      y.left ≫ (translation v (pointsEquiv g)).hom.left := congrArg Over.Hom.left hact
  have hsnd : q.left ≫ (snd 𝐆 (Over.mk v)).left = y.left := rfl
  have hT : q.left ⁻¹ᵁ W ≤ y.left ⁻¹ᵁ O := q.left.preimage_mono hb
  exact (app_appLE_eq_of_fixed q.left _ y.left _ hactl ha (hO _) hT s (hs _)).trans
    (app_appLE_eq q.left _ y.left hsnd hb hT s).symm

end HodgeAtoms
