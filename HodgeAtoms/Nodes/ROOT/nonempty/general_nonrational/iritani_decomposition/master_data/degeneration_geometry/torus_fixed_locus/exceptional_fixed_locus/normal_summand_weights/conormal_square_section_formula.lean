module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.pullback_obj_unit_iso_pullback_sections_le
import StacksFrontier.AlgebraicGeometry.Descent.PullbackSectionsSheaf.UnitComparison

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Section formula for the conormal map of a commuting square `i' ≫ q = h ≫ i` of closed
immersions: if an ideal section `g'` of `i'` on `V' ≤ q⁻¹ V` has underlying function the
restricted pullback of the underlying function of an ideal section `g` of `i` on `V`, then the
conormal map sends the `h`-pullback of the class of `g` to the class of `g'`, on any open of
`U'` contained in both inverse images. -/
@[blueprint "ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula"]
theorem conormalSquareMap_app_pullbackSectionsLE {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) (V : P.Opens) (V' : P'.Opens) (hV' : V' ≤ q ⁻¹ᵁ V)
    (g : Γ(i.ker.sheaf, V)) (g' : Γ(i'.ker.sheaf, V'))
    (hg : (i'.ker.sheafι.val.app (Opposite.op V')).hom g' =
      (q.appLE V V' hV').hom ((i.ker.sheafι.val.app (Opposite.op V)).hom g))
    (O : U'.Opens) (hO : O ≤ h ⁻¹ᵁ (i ⁻¹ᵁ V)) (hO' : O ≤ i' ⁻¹ᵁ V') :
    (HodgeAtoms.Stack.conormalSquareMap comm).app O
        (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) O hO
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
            (i.pullbackSections i.ker.sheaf V g))) =
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv O
        (i'.pullbackSectionsLE i'.ker.sheaf V' O hO' g') := by
  obtain ⟨Φ, hΦ, hdef⟩ := HodgeAtoms.Stack.conormalSquareMap_spec comm
  have hcancel : ∀ (W : U.Opens) (s : Γ((Scheme.Modules.pullback i).obj i.ker.sheaf, W)),
      Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.hom W
        (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv W s) = s := by
    intro W s
    exact (congrArg (fun ψ => Scheme.Modules.Hom.app ψ W s)
      i.conormalObjIsoPullbackKer.inv_hom_id :)
  -- The value of `Φ` on the pulled-back section is `g'`.
  have hΦg : Φ.app V' (q.pullbackSectionsLE i.ker.sheaf V V' hV' g) = g' := by
    apply i'.ker.sheafι_app_injective V'
    have key : i'.ker.sheafι.app V' (Φ.app V' (q.pullbackSectionsLE i.ker.sheaf V V' hV' g)) =
        (Scheme.Modules.pullbackObjUnitIso q).hom.app V'
          (((Scheme.Modules.pullback q).map i.ker.sheafι).app V'
            (q.pullbackSectionsLE i.ker.sheaf V V' hV' g)) :=
      congrArg (fun ψ => Scheme.Modules.Hom.app ψ V'
        (q.pullbackSectionsLE i.ker.sheaf V V' hV' g)) hΦ
    rw [key]
    erw [Scheme.Hom.pullbackSectionsLE_naturality]
    exact (pullbackObjUnitIso_pullbackSectionsLE q V V' hV' _).trans hg.symm
  rw [hdef]
  show Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv O
      (((Scheme.Modules.pullback i').map Φ).app O
        (((Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf).app O
          (((Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf).app O
            (((Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf).app O
              (((Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.hom).app O
                (h.pullbackSectionsLE i.conormal.obj (i ⁻¹ᵁ V) O hO
                  (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
                    (i.pullbackSections i.ker.sheaf V g)))))))) = _
  have s1 := Scheme.Hom.pullbackSectionsLE_naturality h i.conormal.obj (i ⁻¹ᵁ V) O hO
    i.conormalObjIsoPullbackKer.hom
    (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
      (i.pullbackSections i.ker.sheaf V g))
  rw [hcancel] at s1
  have s5 := Scheme.Hom.pullbackSectionsLE_naturality i' _ V' O hO' Φ
    (q.pullbackSectionsLE i.ker.sheaf V V' hV' g)
  rw [hΦg] at s5
  refine congrArg (fun x => Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv O x) ?_
  refine (congrArg (fun x => ((Scheme.Modules.pullback i').map Φ).app O x) ?_).trans s5
  refine (congrArg (fun x => ((Scheme.Modules.pullbackComp i' q).inv.app i.ker.sheaf).app O x)
    ?_).trans (Scheme.Hom.pullbackSectionsLE_comp q i.ker.sheaf V i' V' hV' hO' g)
  refine (congrArg
    (fun x => ((Scheme.Modules.pullbackCongr comm.symm).hom.app i.ker.sheaf).app O x)
    ?_).trans (Scheme.Hom.pullbackSectionsLE_congr (h ≫ i) i.ker.sheaf V O
      (show O ≤ (h ≫ i) ⁻¹ᵁ V from hO) comm.symm g)
  refine (congrArg (fun x => ((Scheme.Modules.pullbackComp h i).hom.app i.ker.sheaf).app O x)
    ?_).trans (Scheme.Hom.pullbackSectionsLE_comp_hom i i.ker.sheaf V h (i ⁻¹ᵁ V) le_rfl hO g)
  refine s1.trans ?_
  rw [Scheme.Hom.pullbackSectionsLE_self]

end HodgeAtoms
