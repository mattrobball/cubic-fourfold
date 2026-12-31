module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_open_restriction_datum.etale_postcomp_pullback_iso.api
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.geometric_morphism.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.chart_normalizations
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism.api
public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
attribute [local instance] CategoryTheory.uliftCategory

set_option backward.isDefEq.respectTransparency false in
@[blueprint "HodgeAtoms.Stack.markedGlobalEtaleTranspose"]
theorem markedGlobalEtaleTranspose {X Y : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (e : Bicategory.Equivalence Y.toSchPseudofunctor X.toSchPseudofunctor)
    (hg : IsRepresentableWith (HoldsViaSome @Etale) e.hom) :
    let F := etalePostcompFunctor (X := X) (Y := Y) e.hom hg
    let K := sectionPairFunctor e.hom hX hY
    let J := etaleTopology X.toSchPseudofunctor
    let I := etaleTopology Y.toSchPseudofunctor
    let φ := inducedEtaleRingedToposMorphism e.hom hX hY
    ∀ [F.IsContinuous I J] (p₀ : ∀ A, (K.obj (F.obj A)).obj.obj (op A)),
    (∀ A, etalePostcompSectionPairToHom hX hY e.hom hg (p₀ A) = 𝟙 (F.obj A)) →
    ∀ (ε : φ.geometric.L ≅ F.sheafPushforwardContinuous (Type (u+1)) I J),
      (∀ (M : Sheaf J (Type (u+1))) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
        (x : M.obj.obj (op (F.obj A))),
        (ε.inv.app M).hom.app (op A) x =
          ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x).hom.app (op A) (p₀ A)) →
    ∀ (M : Sheaf J (Type (u+1))) (N : Sheaf I (Type (u+1)))
      (l : φ.geometric.L.obj M ⟶ N) (A : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor)
      (x : M.obj.obj (op (F.obj A))),
      l.hom.app (op A) ((ε.inv.app M).hom.app (op A) x) =
      (((φ.geometric.adj.homEquiv M N l).hom.app (op (F.obj A))) x).hom.app (op A) (p₀ A) := by
  intro F K J I φ hF p₀ hp₀
  obtain ⟨d,p,hp,hd⟩ := markedEtaleDirect hX hY e hg
  have heq (A) : p A = p₀ A := by
    obtain ⟨j,hj⟩ := markedEtalePairs hX hY e.hom hg
    apply ((j.app (F.obj A)).app (op A)).toEquiv.injective
    exact (hj _ _ _).trans ((hp A).trans ((hp₀ A).symm.trans (hj _ _ _).symm))
  intro ε hε M N l A x
  rw [hε, ← heq A]
  refine (congrArg (l.hom.app (op A)) (hd _ A
    ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x)).symm).trans ?_
  refine Eq.trans ?_ (hd _ A ((φ.geometric.adj.homEquiv M N l).hom.app (op (F.obj A)) x))
  rw [Adjunction.homEquiv_unit]
  have h := congrArg (fun k => k.app (op A)) (d.hom.naturality l)
  exact (ConcreteCategory.congr_hom h ((φ.geometric.adj.unit.app M).hom.app (op (F.obj A)) x)).symm

end HodgeAtoms.Stack
