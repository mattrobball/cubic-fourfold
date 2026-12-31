module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.affine_diagonal_local

public section

open CategoryTheory Bicategory Pseudofunctor AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The comparison on pulled-back ideals sends each generator to the generator
obtained by pulling its defining equation back along the ambient map. -/
theorem conormalPullbackKer_app_sections_cart
    {U P U' P' : Scheme.{u}} {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U}
    {r : P' ⟶ P} [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback i' h r i)
    (θ : (Scheme.Modules.pullback h).obj ((Scheme.Modules.pullback i).obj i.ker.sheaf) ≅
      (Scheme.Modules.pullback i').obj i'.ker.sheaf)
    (hθ : θ.hom = (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv ≫
      conormalCartesianMap sq ≫ i'.conormalObjIsoPullbackKer.hom)
    (V : P.Opens) (x : Γ(i.ker.sheaf, V)) :
    ∃ x' : Γ(i'.ker.sheaf, r ⁻¹ᵁ V),
      Scheme.Modules.Hom.app i'.ker.sheafι (r ⁻¹ᵁ V) x' =
        r.appLE V (r ⁻¹ᵁ V) le_rfl (Scheme.Modules.Hom.app i.ker.sheafι V x) ∧
      ∀ (O : U'.Opens) (hO : O ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V)) (hO' : O ≤ i' ⁻¹ᵁ (r ⁻¹ᵁ V)),
        θ.hom.app O
          (h.pullbackSectionsLE ((Scheme.Modules.pullback i).obj i.ker.sheaf) (i ⁻¹ᵁ V) O hO
            (i.pullbackSectionsLE i.ker.sheaf V (i ⁻¹ᵁ V) le_rfl x)) =
          i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) O hO' x' := by
  obtain ⟨x', hx', hcart⟩ := conormalCartesianMap_app_pullbackSectionsLE_cart sq V x
  refine ⟨x', hx', ?_⟩
  intro O hO hO'
  have hnat := h.pullbackSectionsLE_naturality ((Scheme.Modules.pullback i).obj i.ker.sheaf)
    (i ⁻¹ᵁ V) O hO (N := i.conormal.obj) i.conormalObjIsoPullbackKer.inv
    (i.pullbackSectionsLE i.ker.sheaf V (i ⁻¹ᵁ V) le_rfl x)
  have hmap := (congrArg (fun y => (conormalCartesianMap sq).app O y) hnat).trans
    (hcart O hO hO')
  have hcancel := congrArg (fun φ => Scheme.Modules.Hom.app φ O
    (i'.pullbackSectionsLE i'.ker.sheaf (r ⁻¹ᵁ V) O hO' x'))
    i'.conormalObjIsoPullbackKer.inv_hom_id
  rw [hθ]
  exact (congrArg (fun y => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.hom O y)
    hmap).trans hcancel

end HodgeAtoms.Stack
