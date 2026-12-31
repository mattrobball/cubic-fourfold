module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.torus_fixed_locus.exceptional_fixed_locus.normal_summand_weights.conormal_square_section_formula
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import TauCeti.AlgebraicGeometry.IdealSheaf.Module

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- Along a commuting square `i' ≫ q = h ≫ i`, the pullback along `q` of a section of the ideal
sheaf of `i` is a section of the ideal sheaf of `i'`. -/
theorem exists_idealSection_appLE {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) (V : P.Opens) (g : Γ(i.ker.sheaf, V)) :
    ∃ g' : Γ(i'.ker.sheaf, q ⁻¹ᵁ V),
      (i'.ker.sheafι.val.app (Opposite.op (q ⁻¹ᵁ V))).hom g' =
        (q.appLE V (q ⁻¹ᵁ V) le_rfl).hom ((i.ker.sheafι.val.app (Opposite.op V)).hom g) := by
  obtain ⟨Φ, hΦ, -⟩ := HodgeAtoms.Stack.conormalSquareMap_spec comm
  refine ⟨Φ.app (q ⁻¹ᵁ V) (q.pullbackSections i.ker.sheaf V g), ?_⟩
  have key : Scheme.Modules.Hom.app i'.ker.sheafι (q ⁻¹ᵁ V)
        (Φ.app (q ⁻¹ᵁ V) (q.pullbackSections i.ker.sheaf V g)) =
      (Scheme.Modules.pullbackObjUnitIso q).hom.app (q ⁻¹ᵁ V)
        (((Scheme.Modules.pullback q).map i.ker.sheafι).app (q ⁻¹ᵁ V)
          (q.pullbackSections i.ker.sheaf V g)) :=
    congrArg (fun ψ => Scheme.Modules.Hom.app ψ (q ⁻¹ᵁ V)
      (q.pullbackSections i.ker.sheaf V g)) hΦ
  refine key.trans ?_
  erw [Scheme.Hom.pullbackSections_naturality]
  have hε := Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε q V
    (Scheme.Modules.Hom.app i.ker.sheafι V g)
  simp only [Scheme.Modules.sectionsFunctor_ε] at hε
  rw [Scheme.Hom.appLE_eq_app]
  exact hε

/-- Two maps out of `h^* (I/I²)` agree when they agree on the `h`-pullbacks of the conormal
classes of the sections of `I`. -/
theorem conormalPullback_hom_ext {U U' P : Scheme.{u}} {i : U ⟶ P} [IsClosedImmersion i]
    {h : U' ⟶ U} {N : U'.Modules}
    (φ ψ : (Scheme.Modules.pullback h).obj i.conormal.obj ⟶ N)
    (H : ∀ (V : P.Opens) (g : Γ(i.ker.sheaf, V)),
      Scheme.Modules.Hom.app φ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
          (h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
              (i.pullbackSections i.ker.sheaf V g))) =
        Scheme.Modules.Hom.app ψ (h ⁻¹ᵁ (i ⁻¹ᵁ V))
          (h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
            (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
              (i.pullbackSections i.ker.sheaf V g)))) :
    φ = ψ := by
  let AE : (Scheme.Modules.pullback (h ≫ i)).obj i.ker.sheaf ≅
      (Scheme.Modules.pullback h).obj i.conormal.obj :=
    ((Scheme.Modules.pullbackComp h i).app i.ker.sheaf).symm ≪≫
      (Scheme.Modules.pullback h).mapIso i.conormalObjIsoPullbackKer.symm
  refine (cancel_epi AE.hom).1 ?_
  show ((Scheme.Modules.pullbackComp h i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv) ≫ φ =
    ((Scheme.Modules.pullbackComp h i).inv.app i.ker.sheaf ≫
      (Scheme.Modules.pullback h).map i.conormalObjIsoPullbackKer.inv) ≫ ψ
  rw [Category.assoc, Category.assoc]
  apply Scheme.Modules.pullback_hom_ext
  intro V g
  refine (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h i
    i.conormalObjIsoPullbackKer.inv φ V g).trans
      (Eq.trans ?_ (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h i
        i.conormalObjIsoPullbackKer.inv ψ V g).symm)
  exact H V g

/-- The conormal map of a commuting square on the pulled-back conormal class of a section. -/
theorem conormalSquareMap_app_class {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h : U' ⟶ U} {q : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (comm : i' ≫ q = h ≫ i) (V : P.Opens) (V' : P'.Opens) (hV' : V' ≤ q ⁻¹ᵁ V)
    (g : Γ(i.ker.sheaf, V)) (g' : Γ(i'.ker.sheaf, V'))
    (hg : (i'.ker.sheafι.val.app (Opposite.op V')).hom g' =
      (q.appLE V V' hV').hom ((i.ker.sheafι.val.app (Opposite.op V)).hom g))
    (hO' : h ⁻¹ᵁ (i ⁻¹ᵁ V) ≤ i' ⁻¹ᵁ V') :
    Scheme.Modules.Hom.app (HodgeAtoms.Stack.conormalSquareMap comm) (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (h.pullbackSections i.conormal.obj (i ⁻¹ᵁ V)
          (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
            (i.pullbackSections i.ker.sheaf V g))) =
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (i'.pullbackSectionsLE i'.ker.sheaf V' (h ⁻¹ᵁ (i ⁻¹ᵁ V)) hO' g') := by
  have hx := conormalSquareMap_app_pullbackSectionsLE comm V V' hV' g g' hg
    (h ⁻¹ᵁ (i ⁻¹ᵁ V)) le_rfl hO'
  exact (congrArg (fun z => Scheme.Modules.Hom.app (HodgeAtoms.Stack.conormalSquareMap comm)
    (h ⁻¹ᵁ (i ⁻¹ᵁ V)) z)
      (Scheme.Hom.pullbackSectionsLE_self h i.conormal.obj (i ⁻¹ᵁ V) _).symm).trans hx

/-- Conormal maps of stacked commuting squares compose: the conormal map of the outer square is
the pullback of the conormal map of the lower square followed by that of the upper square. -/
theorem conormalSquareMap_pasting {U U' U'' P P' P'' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {i'' : U'' ⟶ P''}
    {h : U' ⟶ U} {q : P' ⟶ P} {h' : U'' ⟶ U'} {q' : P'' ⟶ P'}
    [IsClosedImmersion i] [IsClosedImmersion i'] [IsClosedImmersion i'']
    (c : i' ≫ q = h ≫ i) (c' : i'' ≫ q' = h' ≫ i')
    (c'' : i'' ≫ (q' ≫ q) = (h' ≫ h) ≫ i) :
    (Scheme.Modules.pullback h').map (HodgeAtoms.Stack.conormalSquareMap c) ≫
        HodgeAtoms.Stack.conormalSquareMap c' =
      (Scheme.Modules.pullbackComp h' h).hom.app i.conormal.obj ≫
        HodgeAtoms.Stack.conormalSquareMap c'' := by
  have key : (Scheme.Modules.pullbackComp h' h).inv.app i.conormal.obj ≫
      (Scheme.Modules.pullback h').map (HodgeAtoms.Stack.conormalSquareMap c) ≫
        HodgeAtoms.Stack.conormalSquareMap c' =
      HodgeAtoms.Stack.conormalSquareMap c'' := by
    apply conormalPullback_hom_ext
    intro V g
    refine (Scheme.Modules.pullbackComp_inv_comp_app_pullbackSections h' h
      (HodgeAtoms.Stack.conormalSquareMap c) (HodgeAtoms.Stack.conormalSquareMap c') (i ⁻¹ᵁ V)
      (Scheme.Modules.Hom.app i.conormalObjIsoPullbackKer.inv (i ⁻¹ᵁ V)
        (i.pullbackSections i.ker.sheaf V g))).trans ?_
    obtain ⟨g', hg'⟩ := exists_idealSection_appLE c V g
    obtain ⟨g'', hg''⟩ := exists_idealSection_appLE c' (q ⁻¹ᵁ V) g'
    have hO : h ⁻¹ᵁ (i ⁻¹ᵁ V) = i' ⁻¹ᵁ (q ⁻¹ᵁ V) := by
      change (h ≫ i) ⁻¹ᵁ V = (i' ≫ q) ⁻¹ᵁ V
      rw [c]
    have hO' : h' ⁻¹ᵁ (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) = i'' ⁻¹ᵁ (q' ⁻¹ᵁ (q ⁻¹ᵁ V)) := by
      change (h' ≫ i') ⁻¹ᵁ (q ⁻¹ᵁ V) = (i'' ≫ q') ⁻¹ᵁ (q ⁻¹ᵁ V)
      rw [c']
    have h1 := conormalSquareMap_app_class c V (q ⁻¹ᵁ V) le_rfl g g' hg' hO.le
    let s : Γ(i'.conormal.obj, i' ⁻¹ᵁ (q ⁻¹ᵁ V)) :=
      Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (i' ⁻¹ᵁ (q ⁻¹ᵁ V))
        (i'.pullbackSections i'.ker.sheaf (q ⁻¹ᵁ V) g')
    have e1 : Scheme.Modules.Hom.app i'.conormalObjIsoPullbackKer.inv (h ⁻¹ᵁ (i ⁻¹ᵁ V))
        (i'.pullbackSectionsLE i'.ker.sheaf (q ⁻¹ᵁ V) (h ⁻¹ᵁ (i ⁻¹ᵁ V)) hO.le g') =
        (Scheme.Modules.presheaf i'.conormal.obj).map (homOfLE hO.le).op s := by
      erw [Scheme.Hom.pullbackSectionsLE_apply, Scheme.Modules.Hom.naturality_apply]
    have e2 := (Scheme.Hom.pullbackSections_restrict h' i'.conormal.obj (i' ⁻¹ᵁ (q ⁻¹ᵁ V)) (homOfLE hO.le) s).symm.trans
      (Scheme.Hom.pullbackSectionsLE_apply h' i'.conormal.obj (i' ⁻¹ᵁ (q ⁻¹ᵁ V))
        (h' ⁻¹ᵁ (h ⁻¹ᵁ (i ⁻¹ᵁ V))) ((TopologicalSpace.Opens.map h'.base).map (homOfLE hO.le)).le
        s).symm
    have h2 := conormalSquareMap_app_pullbackSectionsLE c' (q ⁻¹ᵁ V) (q' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl
      g' g'' hg'' (h' ⁻¹ᵁ (h ⁻¹ᵁ (i ⁻¹ᵁ V)))
      ((TopologicalSpace.Opens.map h'.base).map (homOfLE hO.le)).le
      (((TopologicalSpace.Opens.map h'.base).map (homOfLE hO.le)).le.trans hO'.le)
    have hg3 : (i''.ker.sheafι.val.app (Opposite.op ((q' ≫ q) ⁻¹ᵁ V))).hom g'' =
        ((q' ≫ q).appLE V ((q' ≫ q) ⁻¹ᵁ V) le_rfl).hom
          ((i.ker.sheafι.val.app (Opposite.op V)).hom g) := by
      refine hg''.trans ?_
      rw [hg']
      exact ConcreteCategory.congr_hom (Scheme.Hom.appLE_comp_appLE q' q V (q ⁻¹ᵁ V)
        (q' ⁻¹ᵁ (q ⁻¹ᵁ V)) le_rfl le_rfl) _
    have h3 := conormalSquareMap_app_class c'' V ((q' ≫ q) ⁻¹ᵁ V) le_rfl g g'' hg3
      (((TopologicalSpace.Opens.map h'.base).map (homOfLE hO.le)).le.trans hO'.le)
    refine Eq.trans ?_ h3.symm
    refine Eq.trans ?_ h2
    exact congrArg (fun z => Scheme.Modules.Hom.app (HodgeAtoms.Stack.conormalSquareMap c')
      (h' ⁻¹ᵁ (h ⁻¹ᵁ (i ⁻¹ᵁ V))) (h'.pullbackSections i'.conormal.obj (h ⁻¹ᵁ (i ⁻¹ᵁ V)) z))
        (h1.trans e1) |>.trans (congrArg (fun z => Scheme.Modules.Hom.app
          (HodgeAtoms.Stack.conormalSquareMap c') (h' ⁻¹ᵁ (h ⁻¹ᵁ (i ⁻¹ᵁ V))) z) e2)
  rw [← key]
  exact (Iso.hom_inv_id_app_assoc (Scheme.Modules.pullbackComp h' h) i.conormal.obj _).symm

/-- Equal squares have the same conormal map, up to the comparison of pullbacks. -/
theorem conormalSquareMap_congr {U U' P P' : Scheme.{u}}
    {i : U ⟶ P} {i' : U' ⟶ P'} {h h₂ : U' ⟶ U} {q q₂ : P' ⟶ P}
    [IsClosedImmersion i] [IsClosedImmersion i']
    (c : i' ≫ q = h ≫ i) (c₂ : i' ≫ q₂ = h₂ ≫ i) (hq : q = q₂) (hh : h = h₂) :
    HodgeAtoms.Stack.conormalSquareMap c =
      (Scheme.Modules.pullbackCongr hh).hom.app i.conormal.obj ≫
        HodgeAtoms.Stack.conormalSquareMap c₂ := by
  subst hq hh
  exact (Category.id_comp _).symm

end HodgeAtoms
