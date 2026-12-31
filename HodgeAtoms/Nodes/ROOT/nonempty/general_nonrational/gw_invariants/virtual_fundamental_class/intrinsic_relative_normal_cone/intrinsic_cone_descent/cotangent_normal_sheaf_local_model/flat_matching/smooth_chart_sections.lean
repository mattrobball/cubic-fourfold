module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

public section
open CategoryTheory AlgebraicGeometry Limits
open scoped AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- In a Cartesian chart with ordinary conormal differential, the differential
on a pulled ideal class is the derivation of the pulled function. -/
theorem smoothChartConormal_section
    {R : CommRingCat.{u}} {P U Q Z : Scheme.{u}} [Q.Over (Spec R)]
    {i : U ⟶ P} [IsClosedImmersion i] {j : Z ⟶ Q} [IsClosedImmersion j]
    {r : Q ⟶ P} {g : Z ⟶ U} (sq : IsPullback j g r i)
    {G : U.Modules} (d : i.conormal.obj ⟶ G)
    (t : (Scheme.Modules.pullback g).obj G ⟶
      (Scheme.Modules.pullback j).obj (Q.relativeDifferentials R))
    (ht : (Scheme.Modules.pullback g).map d ≫ t = conormalCartesianMap sq ≫
      (existsOrdinaryConormalDifferential (R := R) j).exists.choose)
    (V : P.Opens) (x : Γ(i.ker.sheaf, V)) :
    let O := j ⁻¹ᵁ (r ⁻¹ᵁ V)
    ∀ hO : O ≤ g ⁻¹ᵁ (i ⁻¹ᵁ V),
      Scheme.Modules.Hom.app t O (g.pullbackSectionsLE G (i ⁻¹ᵁ V) O hO
        (Scheme.Modules.Hom.app d _ (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv _
          (i.pullbackSections i.ker.sheaf V x)))) =
      j.pullbackSections (Q.relativeDifferentials R) (r ⁻¹ᵁ V)
        ((Q.universalDerivation R).d (r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V x))) := by
  intro O hO
  obtain ⟨y, hy, h⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart sq V x
  have hc := h O hO le_rfl
  rw [Scheme.Hom.pullbackSectionsLE_self, Scheme.Hom.pullbackSectionsLE_self] at hc
  let s := g.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) O hO
    (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv _ (i.pullbackSections i.ker.sheaf V x))
  have e := congrArg (fun f => Scheme.Modules.Hom.app f O s) ht
  rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at e
  dsimp only [s] at e
  rw [Scheme.Hom.pullbackSectionsLE_naturality, hc] at e
  rw [← hy]
  exact e.trans (ordinaryConormalDifferential_app_pullbackSections (R := R) j _ y)

end HodgeAtoms.Stack
