module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.iritani.torus_gromov_witten.roof_pair.torus_chow
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_self_intersection.flat_pullback_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.equiv_is_proper_flat_pure_dim_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.empty_and_degree_zero.chow_pushforward_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_identity_public.dmStackProperIdentity
import HodgeAtoms.Nodes.change.geometric_borel_descendant_value.vertical_twist_push
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open HodgeAtoms.Stack
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false

theorem verticalTwistDescent
    {Q B X Y : StackOver S} (q : StackOver.Hom Q (quotientStackOver (T).X (Over.mk (𝟙 S))))
    (c : StackOver.Hom B (quotientStackOver (T).X (Over.mk (𝟙 S))))
    (hX : IsSeparatedDMFiniteType X) (hY : IsSeparatedDMFiniteType Y)
    (f : StackOver.Hom X Y) (hf : IsProperMorphismDMStacks hX hY f)
    {P : Scheme.{0}} (F : StackInGroupoids.Hom X.X (schemeStack P))
    (G : StackInGroupoids.Hom Y.X (schemeStack P)) :
    let M := StackOver.twoFibreProduct q c
    X = M →
    ∀ (u : StackInGroupoids.Hom M.X Y.X), HEq f.left u →
    ∀ (τ : StackOver.Hom M M),
    τ.left.vcomp (StackOver.twoFibreProductSnd q c).left = (StackOver.twoFibreProductSnd q c).left →
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := M.X.toSchPseudofunctor) (G := Q.X.toSchPseudofunctor))
        (τ.left.vcomp (StackOver.twoFibreProductFst q c).left)
        (StackOver.twoFibreProductFst q c).left) →
    τ.left.IsFiberwiseEquiv →
    (∀ (U : Scheme.{0}) (z : X.X.toSchPseudofunctor.obj ⟨op U⟩)
      (w : M.X.toSchPseudofunctor.obj ⟨op U⟩),
      HEq z ((τ.left.app ⟨op U⟩).toFunctor.obj w) →
      (F.app ⟨op U⟩).toFunctor.obj z =
        (G.app ⟨op U⟩).toFunctor.obj ((u.app ⟨op U⟩).toFunctor.obj w)) →
    ∃ (v : StackOver.Hom X Y) (hv : IsProperMorphismDMStacks hX hY v),
      (∀ (U : Scheme.{0}) (z : X.X.toSchPseudofunctor.obj ⟨op U⟩),
        (F.app ⟨op U⟩).toFunctor.obj z =
          (G.app ⟨op U⟩).toFunctor.obj ((v.left.app ⟨op U⟩).toFunctor.obj z)) ∧
      ∀ t, chowProperPushforward ℂ t hX hY v hv = chowProperPushforward ℂ t hX hY f hf := by
  intro M hXeq u hu τ hb hq heq hpt
  subst hXeq
  have hfu : f.left = u := eq_of_heq hu
  subst hfu
  obtain ⟨σ, hσeq, ⟨eστ⟩, ⟨eτσ⟩⟩ :=
    HodgeAtoms.Stack.StackOver.exists_inverse_of_isFiberwiseEquiv τ heq
  have hσp : IsProperMorphismDMStacks hX hX σ :=
    (HodgeAtoms.Stack.equiv_isProper_flat_pureDimensionZero hX hX σ hσeq).1
  have hτp : IsProperMorphismDMStacks hX hX τ :=
    (HodgeAtoms.Stack.equiv_isProper_flat_pureDimensionZero hX hX τ heq).1
  refine ⟨(show M.toOver ⟶ Y.toOver from σ ≫ f),
    HodgeAtoms.Stack.dmStackProperComposition hX hX hY σ f hσp hf, ?_, ?_⟩
  · intro U z
    have eapp :=
      (Pseudofunctor.StrongTrans.isoApp eστ (.mk (op U))).hom.toNatTrans.app z
    have hptF : (F.app ⟨op U⟩).toFunctor.obj z =
        (F.app ⟨op U⟩).toFunctor.obj
          ((τ.left.app ⟨op U⟩).toFunctor.obj
            ((σ.left.app ⟨op U⟩).toFunctor.obj z)) := by
      have h := hom_eq (yoneda.obj P) ((F.app ⟨op U⟩).toFunctor.map eapp)
      exact ((Equiv.apply_eq_iff_eq _).mp h).symm
    rw [hptF]
    exact hpt U _ _ HEq.rfl
  · intro t
    have hcomp :=
      (HodgeAtoms.Stack.chowProperPushforward_comp ℂ t hX hX hY σ f hσp hf).2
    rw [hcomp]
    apply LinearMap.ext
    intro z
    simp only [LinearMap.comp_apply]
    have hσz : chowProperPushforward ℂ t hX hX σ hσp z = z := by
      have h1 : chowProperPushforward ℂ t hX hX (𝟙 M.toOver)
            (HodgeAtoms.Stack.dmStackProperIdentity M hX) =
          (chowProperPushforward ℂ t hX hX τ hτp).comp
            (chowProperPushforward ℂ t hX hX σ hσp) :=
        HodgeAtoms.Stack.chowProperPushforward_comp_eq_of_iso hX hX hX σ τ (𝟙 M.toOver)
          hσp hτp (HodgeAtoms.Stack.dmStackProperIdentity M hX) ⟨eστ⟩ t
      calc chowProperPushforward ℂ t hX hX σ hσp z
          = chowProperPushforward ℂ t hX hX τ hτp
              (chowProperPushforward ℂ t hX hX σ hσp z) := by
            rw [HodgeAtoms.Stack.verticalTwistPush 1 (Or.inl rfl) q c hX τ hb hq heq hτp t
              (chowProperPushforward ℂ t hX hX σ hσp z)]
        _ = ((chowProperPushforward ℂ t hX hX τ hτp).comp
              (chowProperPushforward ℂ t hX hX σ hσp)) z := rfl
        _ = chowProperPushforward ℂ t hX hX (𝟙 M.toOver)
              (HodgeAtoms.Stack.dmStackProperIdentity M hX) z := by rw [h1]
        _ = z := by
            simp [(HodgeAtoms.Stack.chowProperPushforward_id ℂ t hX).2]
    rw [hσz]

end HodgeAtoms
