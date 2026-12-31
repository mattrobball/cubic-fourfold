module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.first_order_thickening
import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mon
import TauCeti.AlgebraicGeometry.GroupScheme.BaseChange
import TauCeti.AlgebraicGeometry.GroupScheme.CentralIsogeny.Basic

public section

open CategoryTheory Limits AlgebraicGeometry
open scoped MonObj

universe u

namespace HodgeAtoms.HomotopyFixedFiber

variable {k : Type u} [Field k]
local notation "S" => Spec (CommRingCat.of k)
local notation "T" => TauCeti.SplitTorus.groupScheme k (ULift (Fin 1))

/-- Points of the rank-one split torus over `K` valued in a test scheme over `Spec K` are
canonically identified, multiplicatively and naturally in the test scheme, with points of the
rank-one split torus over `k` valued in the same test scheme viewed over `Spec k` along
`b : Spec K ⟶ Spec k`. -/
theorem exists_split_torus_points {K : Type u} [Field K] (b : Spec (.of K) ⟶ S) :
    ∃ e : ∀ W : Over (Spec (.of K)),
      (W ⟶ (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))).X) ≃*
        ((Over.map b).obj W ⟶ (T).X),
      ∀ {W V : Over (Spec (.of K))} (f : V ⟶ W) x, e V (f ≫ x) = (Over.map b).map f ≫ e W x := by
  let Ψ : TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1)) ≅
      (Over.pullback b).mapGrp.obj T :=
    (splitTorusBaseChangeIso b (ULift.{u} (Fin 1))).symm ≪≫
      (Over.pullback b).mapGrp.mapIso (splitTorusOverSpecIso k (ULift.{u} (Fin 1)))
  have hleft : ∀ (W : Over (Spec (.of K))) (x : W ⟶ (TauCeti.SplitTorus.groupScheme K (ULift.{u} (Fin 1))).X),
      TauCeti.GroupScheme.pointMap Ψ.inv W (TauCeti.GroupScheme.pointMap Ψ.hom W x) = x := by
    intro W x
    rw [← MonoidHom.comp_apply, ← TauCeti.GroupScheme.pointMap_comp, Iso.hom_inv_id,
      TauCeti.GroupScheme.pointMap_id, MonoidHom.id_apply]
  have hright : ∀ (W : Over (Spec (.of K))) (y : W ⟶ ((Over.pullback b).mapGrp.obj T).X),
      TauCeti.GroupScheme.pointMap Ψ.hom W (TauCeti.GroupScheme.pointMap Ψ.inv W y) = y := by
    intro W y
    rw [← MonoidHom.comp_apply, ← TauCeti.GroupScheme.pointMap_comp, Iso.inv_hom_id,
      TauCeti.GroupScheme.pointMap_id, MonoidHom.id_apply]
  have hbij : ∀ W : Over (Spec (.of K)),
      Function.Bijective (TauCeti.GroupScheme.pointMap Ψ.hom W) := by
    intro W
    exact Function.bijective_iff_has_inverse.mpr
      ⟨TauCeti.GroupScheme.pointMap Ψ.inv W, hleft W, hright W⟩
  refine ⟨fun W => (MulEquiv.ofBijective (TauCeti.GroupScheme.pointMap Ψ.hom W) (hbij W)).trans
    (TauCeti.GroupScheme.baseChangePointMulEquiv b T W), ?_⟩
  intro W V f x
  simp only [MulEquiv.trans_apply, MulEquiv.ofBijective_apply,
    TauCeti.GroupScheme.pointMap_apply, Category.assoc]
  exact TauCeti.GroupScheme.baseChangePointMulEquiv_naturality_left b T f _

end HodgeAtoms.HomotopyFixedFiber
