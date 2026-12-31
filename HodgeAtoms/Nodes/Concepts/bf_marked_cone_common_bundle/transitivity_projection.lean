module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.picard_roof_public.isConormalTransitivityComparison.api
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.double_projection
public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace HodgeAtoms.Stack

universe w


/-- The target identification after killing the ambient term can be
chosen independently of the chart and its transitivity comparison. -/
theorem markedTransitivityProjection {E : Type*} [Category* E] [Abelian E]
    [HasDerivedCategory.{w} E] {M N : E} (g : M ⟶ N) (hz : IsZero N) :
    let e := DerivedCategory.Q.mapIso (markedDoubleProjection g hz).choose ≪≫
    (DerivedCategory.singleFunctorIsoCompQ E (-1)).symm.app M ≪≫
    ((DerivedCategory.singleFunctors E).shiftIso 1 (-1) 0 (by simp)).symm.app M
    ∀ {G : E} {d : M ⟶ G} (s : Arrow.mk d ⟶ Arrow.mk g) (_ : s.left = 𝟙 M)
    {LU LPpull LUtoSource LUP : DerivedCategory.{w} E}
    {etaleIso : LU ≅ LUtoSource} {ambientMap : LPpull ⟶ LUtoSource}
    {immersionMap : LUtoSource ⟶ LUP}
    {smoothIso : LPpull ≅ (DerivedCategory.singleFunctor E 0).obj G}
    {conormalTruncIso : (DerivedCategory.TStructure.t.truncGE (-1)).obj LUP ≅
      ((DerivedCategory.singleFunctor E 0).obj M)⟦(1 : ℤ)⟧}
    {conormalMap : LU ⟶ DerivedCategory.Q.obj ((cochainDoubleFunctor E (-1)).obj (Arrow.mk d))}
    (_h : isConormalTransitivityComparison d etaleIso ambientMap immersionMap
      smoothIso conormalTruncIso conormalMap),
      conormalMap ≫ DerivedCategory.Q.map ((cochainDoubleFunctor E (-1)).map s) =
        (etaleIso.hom ≫ immersionMap ≫
          (DerivedCategory.TStructure.t.truncGEπ (-1)).app LUP ≫ conormalTruncIso.hom) ≫ e.inv := by
  intro e
  intro G d s hs LU LPpull LUtoSource LUP etaleIso ambientMap immersionMap smoothIso conormalTruncIso conormalMap h
  obtain ⟨π, hπ, he⟩ := h.comp_projection
  apply (Iso.eq_comp_inv e).mpr
  rw [Category.assoc, ← he, ← (markedDoubleProjection g hz).choose_spec s hs π hπ, CategoryTheory.Functor.map_comp, Category.assoc]
  rfl

end HodgeAtoms.Stack
