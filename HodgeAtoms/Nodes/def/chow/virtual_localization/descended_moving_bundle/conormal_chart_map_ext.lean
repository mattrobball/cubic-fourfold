module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.closed_chart_induction
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.dm_conormal_base_change_iso.affine_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.relative_ambient_difference_add_compose_chartwise.hom_ext

public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack

open CategoryTheory.Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false
set_option autoImplicit false

/-- Natural maps to the conormal sheaves on smooth charts are detected by affine étale charts. -/
theorem conormal_chart_map_ext {P Z : StackInGroupoids.{u}} {j : StackInGroupoids.Hom P Z}
    (hZ : IsDeligneMumford Z) (hj : Stack.IsClosedImmersion j)
    (M : StackFiniteLocallyFreeModule P) (Q₁ : StackConormalSurjection j M)
    (rhs : ∀ (A : ClosedBaseChangeChart j), IsRepresentableWith (HoldsViaSome @Smooth) A.t →
      ((M.pullback A.u).dual.obj ⟶ A.immersion.conormal.obj))
    (nat : ∀ (B A : ClosedBaseChangeChart j)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t)
      (a : B.u ⟶ A.u) (b : schemePointObject B.t ⟶ schemePointObject A.t),
      (CoGrothendieck.map j).map a ≫ A.arrow = B.arrow ≫ b →
      ∀ s : IsPullback B.immersion a.base b.base A.immersion,
      (Scheme.Modules.pullback a.base).map (rhs A hA) ≫ conormalCartesianMap s =
        (dualPullbackIsoOfIso a.base (M.pullback A.u) (M.pullback B.u)
          (stackFiniteLocallyFree_trans M a)).hom ≫ rhs B hB)
    (test : ∀ (A : ClosedBaseChangeChart j), IsAffine A.T →
      IsRepresentableWith (HoldsViaSome @Etale) A.t → ∀ hA, Q₁.map A hA = rhs A hA)
    (D : ClosedBaseChangeChart j) (hD : IsRepresentableWith (HoldsViaSome @Smooth) D.t) :
    Q₁.map D hD = rhs D hD := by
  refine closedChart_induction hZ hj (fun A hA => Q₁.map A hA = rhs A hA)
    test ?_ ?_ D hD
  · intro B A hB hA a b h s he
    apply (cancel_epi (dualPullbackIsoOfIso a.base (M.pullback A.u) (M.pullback B.u)
      (stackFiniteLocallyFree_trans M a)).hom).mp
    exact (Q₁.naturality B A hB hA a b h s).symm.trans
      ((congrArg (fun f => (Scheme.Modules.pullback a.base).map f ≫ conormalCartesianMap s) he).trans
        (nat B A hB hA a b h s))
  · intro A hA cover
    choose B hB a b h s hf hg hx he using cover
    letI : ∀ x, Flat (a x).base := hf
    refine hom_ext_of_flat_family_addCompose (I := ↥A.u.base) (X := fun x => (B x).u.base)
      (fun x => (a x).base) (fun x => ⟨x, hx x⟩) _ _ ?_
    intro x
    letI := hg x
    letI := conormalCartesianMap_isIso_of_flat (s x)
    apply (cancel_mono (conormalCartesianMap (s x))).mp
    exact (Q₁.naturality (B x) A (hB x) hA (a x) (b x) (h x) (s x)).trans
      ((congrArg (fun f => (dualPullbackIsoOfIso (a x).base (M.pullback A.u)
        (M.pullback (B x).u) (stackFiniteLocallyFree_trans M (a x))).hom ≫ f) (he x)).trans
        (nat (B x) A (hB x) hA (a x) (b x) (h x) (s x)).symm)

end HodgeAtoms
